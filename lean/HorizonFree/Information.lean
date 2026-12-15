import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The per-arm testing problem

The label is fixed across the entire tape. The average over labels is therefore
*outside* the product over pulls. All expectations in this file are explicit
finite sums. The test can be randomized, encoded by its conditional probability
of acceptance given the first n observations.
-/

namespace HorizonFree.Information

noncomputable section
open Finset

variable {m n : ℕ} {X : Type*} [Fintype X]

abbrev Row (m : ℕ) := Fin m → Bool
abbrev Tape (m n : ℕ) := Fin n → Row m

/-- Uniform expectation, used for a row, a tape, or a hidden coordinate. -/
def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem avg_const [Nonempty X] (r : ℝ) : avg (fun _ : X => r) = r := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [avg, mul_div_cancel_left₀ _ hc]

theorem avg_add (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]; rfl

theorem avg_sub (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg, sum_sub_distrib, sub_div]; rfl

theorem avg_mul (c : ℝ) (f : X → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_mul_right (f : X → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← sum_mul, div_mul_eq_mul_div]

theorem avg_exchange {Y : Type*} [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]; ring

theorem avg_product (f : X → ℝ) (n : ℕ) :
    avg (fun y : Fin n → X => ∏ t, f (y t)) = avg f ^ n := by
  simp only [avg, ← Fintype.sum_pow, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_pow]

/-- A fair row has the uniform distribution on all bit vectors, with true as +1. -/
def sign (y : Row m) (j : Fin m) : ℝ := if y j then 1 else -1

private def flip (j : Fin m) : Row m ≃ Row m where
  toFun y k := if k = j then !(y k) else y k
  invFun y k := if k = j then !(y k) else y k
  left_inv y := by funext k; by_cases h : k = j <;> simp [h]
  right_inv y := by funext k; by_cases h : k = j <;> simp [h]

private theorem sign_flip (y : Row m) (j : Fin m) :
    sign (flip j y) j = -sign y j := by
  cases h : y j <;> simp [sign, flip, h]

private theorem sign_fixed (y : Row m) {j k : Fin m} (h : k ≠ j) :
    sign (flip j y) k = sign y k := by
  simp [sign, flip, h]

private theorem cancel_flip (j : Fin m) (f : Row m → ℝ)
    (h : ∀ y, f (flip j y) = -f y) : avg f = 0 := by
  have aux := (flip j).sum_comp f
  simp_rw [h, sum_neg_distrib] at aux
  have z : ∑ y, f y = 0 := by linarith
  simp [avg, z]

theorem sign_mean (j : Fin m) : avg (fun y => sign y j) = 0 :=
  cancel_flip j _ (fun y => sign_flip y j)

theorem sign_cross (j k : Fin m) :
    avg (fun y => sign y j * sign y k) = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k
    have hsq (y : Row m) : sign y j * sign y j = 1 := by
      cases hv : y j <;> simp [sign, hv]
    simp only [hsq, avg_const, if_true]
  · rw [if_neg h]
    apply cancel_flip j
    intro y
    rw [sign_flip, sign_fixed y h, neg_mul]

/-- The density of a row when j is the biased coordinate. -/
def tilt (γ : ℝ) (j : Fin m) (y : Row m) := 1 + γ * sign y j

theorem tilt_nonneg {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) (y : Row m) :
    0 ≤ tilt γ j y := by
  cases hy : y j <;> simp [tilt, sign, hy] <;> linarith [hγ.1, hγ.2]

theorem tilt_mean (γ : ℝ) (j : Fin m) : avg (tilt γ j) = 1 := by
  unfold tilt
  rw [avg_add, avg_const, avg_mul, sign_mean]; ring

/-- The arm-mean identity, including the off-label coordinates. -/
theorem arm_mean (γ : ℝ) (j k : Fin m) :
    avg (fun y => tilt γ j y * sign y k) = if k = j then γ else 0 := by
  simp only [tilt, add_mul, one_mul, mul_assoc]
  rw [avg_add, sign_mean, avg_mul, sign_cross]
  split <;> ring

theorem tilt_cross (γ : ℝ) (j k : Fin m) :
    avg (fun y => tilt γ j y * tilt γ k y) = if k = j then 1 + γ ^ 2 else 1 := by
  have e (y : Row m) :
      tilt γ j y * tilt γ k y = tilt γ j y + γ * (tilt γ j y * sign y k) := by
    change tilt γ j y * (1 + γ * sign y k) = _
    ring
  simp only [e]
  rw [avg_add, tilt_mean, avg_mul, arm_mean]
  split <;> ring

/-- Product density relative to the fair tape for one fixed label. -/
def likelihood (γ : ℝ) (j : Fin m) (y : Tape m n) := ∏ t, tilt γ j (y t)

/-- Density of the alternative obtained by drawing one uniform label. -/
def mixture (γ : ℝ) (y : Tape m n) := avg (fun j => likelihood γ j y)

/-- Probability of accepting f under the alternative. -/
def alt (γ : ℝ) (f : Tape m n → ℝ) : ℝ := avg (fun y => mixture γ y * f y)

theorem likelihood_mean (γ : ℝ) (j : Fin m) :
    avg (likelihood (n := n) γ j) = 1 := by
  unfold likelihood
  rw [avg_product (tilt γ j), tilt_mean, one_pow]

theorem likelihood_cross (γ : ℝ) (j k : Fin m) :
    avg (fun y : Tape m n => likelihood γ j y * likelihood γ k y) =
      if k = j then (1 + γ ^ 2) ^ n else 1 := by
  simp only [likelihood, ← prod_mul_distrib]
  rw [avg_product (fun y => tilt γ j y * tilt γ k y), tilt_cross]
  split <;> simp

theorem mixture_nonneg {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (y : Tape m n) :
    0 ≤ mixture γ y := by
  unfold mixture avg likelihood
  exact div_nonneg (sum_nonneg (fun j _ => prod_nonneg
    (fun t _ => tilt_nonneg hγ j (y t)))) (by positivity)

theorem mixture_mean (hm : 0 < m) (γ : ℝ) :
    avg (mixture (m := m) (n := n) γ) = 1 := by
  letI : NeZero m := ⟨hm.ne'⟩
  unfold mixture
  rw [avg_exchange (fun y j => likelihood γ j y)]
  simp only [likelihood_mean, avg_const]

private theorem avg_diag (j : Fin m) (a : ℝ) :
    avg (fun k => if k = j then a else 1) = 1 + (a - 1) / m := by
  letI : NeZero m := ⟨(Nat.zero_le j.val |>.trans_lt j.isLt).ne'⟩
  have e (k : Fin m) : (if k = j then a else 1) = 1 + (if k = j then a - 1 else 0) := by
    split <;> ring
  simp only [e, avg_add, avg_const]
  simp [avg]

private theorem avg_sq_eq (g : X → ℝ) :
    (avg g)^2 = avg (fun j => avg (fun k => g j * g k)) := by
  simp only [avg_mul, avg_mul_right, sq]

theorem mixture_second_moment (hm : 0 < m) (γ : ℝ) :
    avg (fun y : Tape m n => mixture γ y ^ 2) = 1 + ((1 + γ ^ 2) ^ n - 1) / m := by
  letI : NeZero m := ⟨hm.ne'⟩
  simp only [mixture, avg_sq_eq]
  rw [avg_exchange (fun y j => avg (fun k => likelihood γ j y * likelihood γ k y))]
  have aux (j : Fin m) :
      avg (fun y : Tape m n => avg (fun k => likelihood γ j y * likelihood γ k y)) =
        1 + ((1 + γ ^ 2) ^ n - 1) / m := by
    rw [avg_exchange (fun y k => likelihood γ j y * likelihood γ k y)]
    simp only [likelihood_cross, avg_diag]
  simp only [aux, avg_const]

/-- Exact chi-square divergence from the uniform product distribution. -/
theorem chi_square (hm : 0 < m) (γ : ℝ) :
    avg (fun y : Tape m n => (mixture γ y - 1) ^ 2) =
      ((1 + γ ^ 2) ^ n - 1) / m := by
  have e (a : ℝ) : (a - 1) ^ 2 = a ^ 2 - 2 * a + 1 := by ring
  simp only [e, avg_add, avg_sub, avg_mul, avg_const, mixture_second_moment hm, mixture_mean hm]
  ring

/-- Total variation on a finite alphabet. -/
def tv (p q : X → ℝ) := (∑ x, |p x - q x|) / 2

/-- Pearson divergence on a finite alphabet. -/
def chi (p q : X → ℝ) := ∑ x, (p x - q x) ^ 2 / q x

/-- Appendix, TV part (a). Center the test at 1/2. -/
theorem test_le_tv (p q f : X → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ x, p x * f x) - ∑ x, q x * f x| ≤ tv p q := by
  have e : (∑ x, p x * f x) - ∑ x, q x * f x =
      ∑ x, (p x - q x) * (f x - 1 / 2) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hp, hq]
    ring
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold tv
  rw [div_eq_mul_inv (∑ x, |p x - q x|), sum_mul]
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩

/-- Appendix, TV part (b). -/
theorem tv_le_chi (p q : X → ℝ) (hq : ∑ x, q x = 1) (hpos : ∀ x, 0 < q x) :
    tv p q ≤ Real.sqrt (chi p q) / 2 := by
  have hc : 0 ≤ chi p q := sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (hpos x).le)
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.le_sqrt (sum_nonneg (fun x _ => abs_nonneg _)) hc]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
    (fun x => Real.sqrt (q x)) (fun x => |p x - q x| / Real.sqrt (q x))
  have e (x : X) := Real.sqrt_pos.mpr (hpos x)
  simp only [mul_div_cancel₀ _ (e _).ne', div_pow, sq_abs,
    Real.sq_sqrt (hpos _).le, hq, one_mul] at cs
  exact cs

/-- The equivalent second moment expression from the appendix. -/
theorem chi_eq (p q : X → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hpos : ∀ x, 0 < q x) :
    chi p q = (∑ x, p x ^ 2 / q x) - 1 := by
  have e (x : X) : (p x - q x) ^ 2 / q x = p x ^ 2 / q x - 2 * p x + q x := by
    have hx := hpos x
    field_simp
    ring
  simp only [chi, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hq]
  ring

/-- TV comparison specialized to densities against a uniform law. -/
theorem test_vs_uniform [Nonempty X] (w f : X → ℝ) (hw : avg w = 1)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |avg (fun x => w x * f x) - avg f| ≤ Real.sqrt (avg (fun x => (w x - 1)^2)) / 2 := by
  let C := (Fintype.card X : ℝ)
  have hc : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let p := fun x => w x / C
  let q := fun _ : X => 1 / C
  have hp : ∑ x, p x = 1 := by
    simpa only [p, C, avg, div_eq_mul_inv, ← sum_mul] using hw
  have hq : ∑ x, q x = 1 := by
    simpa only [q, C, avg, div_eq_mul_inv, ← sum_mul] using (avg_const (X := X) 1)
  have hpos (x : X) : 0 < q x := by unfold q; positivity
  have e (x : X) : (p x - q x)^2 / q x = (w x - 1)^2 / C := by
    unfold p q
    field_simp
  have h := (test_le_tv p q f hp hq hf).trans (tv_le_chi p q hq hpos)
  simp only [chi, e] at h
  simp only [p, q, div_mul_eq_mul_div, one_mul] at h
  simp only [div_eq_mul_inv, ← sum_mul] at h
  simpa only [avg, C, div_eq_mul_inv] using h

theorem test_chi_bound (hm : 0 < m) (γ : ℝ)
    (f : Tape m n → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :
    |alt γ f - avg f| ≤ Real.sqrt (((1 + γ ^ 2) ^ n - 1) / m) / 2 := by
  rw [← chi_square hm]
  exact test_vs_uniform _ _ (mixture_mean hm γ) hf

/-- The paper's `m^(-0.45) / 2` testing error, without rounding. -/
theorem test_power_bound (hm : 0 < m) {γ : ℝ} (hn : (n : ℝ) * γ ^ 2 ≤ Real.log m / 10)
    (f : Tape m n → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :
    |alt γ f - avg f| ≤ (m : ℝ) ^ (-(9 : ℝ) / 20) / 2 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : (1 + γ ^ 2) ^ n ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hm']
    calc
      _ ≤ (Real.exp (γ ^ 2)) ^ n := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (γ ^ 2)]) n
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
  apply (test_chi_bound hm γ f hf).trans
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc
    _ ≤ Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 10) / m) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hm'.le)
    _ = _ := by
      rw [← Real.rpow_sub_one hm'.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hm'.le]
      norm_num

/-- Numerically explicit evidence for the error budget in the one-episode proposition. -/
theorem test_bound {γ : ℝ} (hm : 2 ^ 20 ≤ m) (hn : (n : ℝ) * γ ^ 2 ≤ Real.log m / 10)
    (f : Tape m n → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :
    |alt γ f - avg f| ≤ (1 : ℝ) / 1024 := by
  have hm' : (2 : ℝ) ^ 20 ≤ m := by exact_mod_cast hm
  apply (test_power_bound (by omega) hn f hf).trans
  calc
    _ ≤ ((2 : ℝ) ^ 20) ^ (-(9 : ℝ) / 20) / 2 := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hm' (by norm_num)) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num

end
end HorizonFree.Information
