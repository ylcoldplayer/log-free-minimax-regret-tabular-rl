import HorizonFree.Potential
import HorizonFree.Main

/-! A common upper bound on the advantage under arbitrary nonnegative
weights on label tables. The policy is held fixed across the tables.
Conditioning the weights on a new row increases each coordinate by at
most its fair mass times 1+γ. -/
noncomputable section
namespace HorizonFree.Envelope
open Flow States Kernel Size Finset

variable {m A ℓ : ℕ} {γ : ℝ}

def unit (m : ℕ) (γ : ℝ) := γ / (32 * (m:ℝ))
def inflation (m ℓ : ℕ) (γ : ℝ) := (1+γ)^(m^2-ℓ)
def mass (w : Labels m A → ℝ) := ∑ i, w i

def Covers (w : Labels m A → ℝ) (v : Weights m) :=
  ∀ x : Query.Pair (D m) m, ∀ a : Fin (A*N m),
    (∑ i, w i * (if i x.1 a = some x.2 then 1 else 0)) ≤ v x

theorem trivial_cover {w : Labels m A → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Covers w (fun _ => mass w) := by
  intro x a
  apply sum_le_sum
  intro i _
  split <;> simp [hw]

theorem inf_bound (hm : 2^20 ≤ m) (hγ : 0 ≤ γ) (hg : γ ≤ 1/(m:ℝ)^4) (ℓ : ℕ) :
    1 ≤ inflation m ℓ γ ∧ inflation m ℓ γ ≤ Real.exp (1/(m:ℝ)^2) ∧
      γ * inflation m ℓ γ * ((m^2-ℓ:ℕ):ℝ) ≤ 1 := by
  have hp : (10:ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
  have h : 0 < (m:ℝ) := by linarith
  have hc : ((m^2-ℓ:ℕ):ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.sub_le (m^2) ℓ
  have hb : ((m^2-ℓ:ℕ):ℝ) * γ ≤ 1/(m:ℝ)^2 := by
    apply (mul_le_mul hc hg hγ (by positivity)).trans
    field_simp
    exact le_rfl
  have he : inflation m ℓ γ ≤ Real.exp (1/(m:ℝ)^2) := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ 1+γ)
      (show 1+γ ≤ Real.exp γ by linarith [Real.add_one_le_exp γ]) (m^2-ℓ)).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hb
  have h₀ : 1 ≤ inflation m ℓ γ := one_le_pow₀ (by linarith)
  refine ⟨h₀,he,?_⟩
  have hq : 1/(m:ℝ)^2 ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hu : inflation m ℓ γ ≤ 2 := by
    apply (he.trans (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith))).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith only [mul_le_mul (hb.trans hq) hu (by linarith) (by norm_num)]

theorem underpay (k : Fin (scores m)) (j r : Fin m) (y : Bits m) (hr : r < j) :
    payAt (nextK k y r) r + 1 / (32 * (m:ℝ)) ≤ payAt (nextK k y j) j := by
  have hj : (r.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show r.val+1 ≤ j.val from hr)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold payAt Policy.pay Policy.scale Policy.base
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity), nextK_score, nextK_score]
  unfold Policy.step
  split_ifs <;> push_cast <;> linarith

theorem pay_mono (k : Fin (scores m)) {r j : Fin m} (hr : r.val ≤ j.val) :
    payAt k r ≤ payAt k j := by
  unfold payAt Policy.pay Policy.base Policy.scale
  gcongr

variable (hg : γ ∈ Set.Icc (0:ℝ) 1)
def update (w : Labels m A → ℝ) (g : Fin (D m)) (a : Fin (A*N m)) (y : Bits m) :=
  fun i => w i * (signs hg (i g a)).p y

def factor (γ : ℝ) (y : Bits m) := (1+γ) * (uniform (Bits m)).p y

theorem cover_update {w : Labels m A → ℝ} (hw : ∀ i, 0 ≤ w i)
    {v : Weights m} (hv : Covers w v) (g : Fin (D m)) (a : Fin (A*N m)) (y : Bits m) :
    Covers (update hg w g a y) (fun x => factor γ y * v x) := by
  intro x b
  have hf : 0 ≤ factor γ y := mul_nonneg (by linarith [hg.1]) ((uniform _).nn _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hv x b) hf)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold update
  split
  · rw [mul_one, mul_one, mul_comm (factor γ y)]
    exact mul_le_mul_of_nonneg_left (sign_compare hg _ y).2 (hw i)
  · simp

theorem combined (h : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m)
    {w : Labels m A → ℝ} {v : Weights m} (hv : Covers w v) (hp : ∀ x, 0 ≤ v x)
    (a : Fin (A*N m)) :
    (∑ y : Bits m, (mass (update hg w (group h k i) a y) * payAt (nextK k y j) j +
      unit m γ * inflation m (ℓ+1) γ * (factor γ y *
        pot v (ℓ+1) h (nextK k y j) (nextI h i j) j))) ≤
      mass w * payAt k j + unit m γ * inflation m ℓ γ * pot v ℓ h.le k i j := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := j.isLt; omega)
  have hg₀ := hg.1
  have hunit : 0 ≤ unit m γ := by unfold unit; positivity
  have h₀ : 1 ≤ inflation m ℓ γ := one_le_pow₀ (by linarith)
  have h₁ : inflation m ℓ γ = inflation m (ℓ+1) γ * (1+γ) := by
    unfold inflation
    rw [show m^2-ℓ = (m^2-(ℓ+1))+1 by omega, pow_succ]
  rw [sum_add_distrib, pot_step _ h, mul_add, ← add_assoc]
  apply add_le_add
  · unfold mass update
    simp only [sum_mul]
    rw [sum_comm]
    let b (l : Labels m A) := if l (group h k i) a = some j then (1:ℝ) else 0
    have hpay (l : Labels m A) :
        (∑ y, w l * (signs hg (l (group h k i) a)).p y * payAt (nextK k y j) j) =
          w l * payAt k j + unit m γ * (if Policy.live m (score m k) then w l * b l else 0) := by
      simp only [mul_assoc, ← mul_sum]
      change w l * (signs hg _).mean (fun y => payAt (nextK k y j) j) = _
      rw [payment_mean]
      unfold unit b
      split <;> ring
    simp_rw [hpay]
    rw [sum_add_distrib, ← mul_sum]
    apply add_le_add le_rfl
    by_cases hl : Policy.live m (score m k)
    · simp only [if_pos hl]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hv (group h k i,j) a).trans
        (le_mul_of_one_le_left (hp _) h₀)) hunit
    · simp [hl]
  · apply le_of_eq
    rw [h₁]
    simp only [factor, Law.mean, mul_sum, mul_assoc]

end HorizonFree.Envelope
