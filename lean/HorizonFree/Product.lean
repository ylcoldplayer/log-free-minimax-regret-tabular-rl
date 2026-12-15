import HorizonFree.Query
import HorizonFree.CVaR

/-!
# The finite independent label and tape experiment

Each arm has one label, n samples used in its own test, and an additional
s samples that can be used by other arms' tests. The procedure is a fixed
decision tree. Its seed can be mixed independently of this product law.
-/

namespace HorizonFree.Query
noncomputable section
open Finset Information

section Independent

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

def iid (I : Type*) [Fintype I] [DecidableEq I] (q : Law X) : Law (I → X) where
  p x := ∏ i, q.p (x i)
  nn x := prod_nonneg (fun i _ => q.nn (x i))
  norm := by
    rw [← Fintype.prod_sum (fun (_ : I) v => q.p v)]
    simp [q.norm]

private def swapAt (a : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun z := (Function.update z.1 a z.2, z.1 a)
  invFun z := (Function.update z.1 a z.2, z.1 a)
  left_inv z := by simp
  right_inv z := by simp

private theorem swapAt_weight (a : I) (q : Law X) (x : I → X) (v : X) :
    (iid I q).p x * q.p v = (iid I q).p (Function.update x a v) * q.p (x a) := by
  have e : ∏ i ∈ univ.erase a, q.p (Function.update x a v i) =
      ∏ i ∈ univ.erase a, q.p (x i) := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  unfold iid
  dsimp only
  rw [← mul_prod_erase univ (fun i => q.p (x i)) (mem_univ a),
      ← mul_prod_erase univ (fun i => q.p (Function.update x a v i)) (mem_univ a),
      Function.update_self, e]
  ring

/-- Resampling one coordinate of the product law preserves the joint law. -/
theorem resample (a : I) (q : Law X) (f : (I → X) → ℝ) :
    (iid I q).mean (fun x => q.mean (fun v => f (Function.update x a v))) =
      (iid I q).mean f := by
  have e : (∑ z : (I → X) × X, (iid I q).p z.1 * (q.p z.2 * f (Function.update z.1 a z.2))) =
      ∑ z : (I → X) × X, (iid I q).p z.1 * (q.p z.2 * f z.1) := by
    refine Fintype.sum_equiv (swapAt a) _ _ ?_
    rintro ⟨x, v⟩
    dsimp only [swapAt, Equiv.coe_fn_mk]
    rw [← mul_assoc, ← mul_assoc, swapAt_weight]
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, q.norm, one_mul] at e
  exact e

end Independent

variable {D N m n s : ℕ} {γ : ℝ}

abbrev Sample (m n s : ℕ) := Option (Fin m) × Tape m n × Tape m s
abbrev Data (D N m n s : ℕ) := Arm D N → Sample m n s

/-- Prior mass 1/N for each nonzero label. -/
def prior (N : ℕ) : Option (Fin m) → ℝ
  | none => 1 - (m : ℝ) / N
  | some _ => 1 / (N : ℝ)

/-- Null tape or the product law with one fixed biased coordinate. -/
def weight (γ : ℝ) : Option (Fin m) → Tape m n → ℝ
  | none, _ => 1 / (Fintype.card (Tape m n) : ℝ)
  | some j, y => likelihood γ j y / Fintype.card (Tape m n)

theorem weight_nonneg (hg : γ ∈ Set.Icc (0 : ℝ) 1) (j : Option (Fin m))
    (y : Tape m n) : 0 ≤ weight γ j y := by
  cases j with
  | none => simp only [weight]; positivity
  | some j =>
    exact div_nonneg (prod_nonneg fun t _ => tilt_nonneg hg j (y t)) (by positivity)

theorem weight_norm (γ : ℝ) (j : Option (Fin m)) :
    ∑ y : Tape m n, weight γ j y = 1 := by
  cases j with
  | none =>
    simpa only [weight, div_eq_mul_inv, ← sum_mul, avg] using (avg_const (X := Tape m n) 1)
  | some j =>
    simpa only [weight, div_eq_mul_inv, ← sum_mul, avg] using (likelihood_mean (n := n) γ j)

def sampleLaw (n s : ℕ) (hm : 2 ^ 20 ≤ m) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1) : Law (Sample m n s) where
  p z := prior N z.1 * weight γ z.1 z.2.1 * weight γ z.1 z.2.2
  nn z := by
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hp (j : Option (Fin m)) : 0 ≤ prior N j := by
      cases j with
      | none => exact sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hN))
      | some j => simp only [prior]; positivity
    exact mul_nonneg (mul_nonneg (hp _) (weight_nonneg hg _ _)) (weight_nonneg hg _ _)
  norm := by
    simp only [Fintype.sum_prod_type, ← mul_sum, weight_norm, mul_one]
    rw [Fintype.sum_option]
    simp [prior, div_eq_mul_inv]

def productLaw (D n s : ℕ) (hm : 2 ^ 20 ≤ m) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1) : Law (Data D N m n s) :=
  iid (Arm D N) (sampleLaw n s hm hN hg)

def labels (x : Data D N m n s) : Label D N m := fun a => (x a).1

/-- An arbitrary deterministic padding is immaterial for trees using at most
n+s queries on each arm. -/
def tapes (x : Data D N m n s) : Tapes D N m :=
  fun a i => if h : i < n then (x a).2.1 ⟨i, h⟩
    else if h' : i - n < s then (x a).2.2 ⟨i - n, h'⟩ else fun _ => false

def result (P : Tree D N m) (x : Data D N m n s) := run (tapes x) P 0

private theorem prefix_mean (n s : ℕ) (hm : 2 ^ 20 ≤ m) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1) (f : Option (Fin m) → Tape m n → ℝ) :
    (sampleLaw n s hm hN hg).mean (fun z => f z.1 z.2.1) =
      ∑ j : Option (Fin m), prior N j * ∑ y : Tape m n, weight γ j y * f j y := by
  unfold Law.mean
  simp only [Fintype.sum_prod_type, sampleLaw]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [← sum_mul, ← mul_sum, weight_norm, mul_one, mul_assoc]

private theorem null_prefix_mean (γ : ℝ) (f : Tape m n → ℝ) :
    ∑ y, weight γ none y * f y = avg f := by
  simp only [weight, div_mul_eq_mul_div, one_mul]
  simp only [avg, div_eq_mul_inv, ← sum_mul]

private theorem alt_prefix_mean (hm : 2 ^ 20 ≤ m) (N : ℕ) (γ : ℝ) (f : Tape m n → ℝ) :
    (∑ j : Fin m, prior N (some j) * ∑ y, weight γ (some j) y * f y) =
      (m : ℝ) / N * alt γ f := by
  have hmean : alt γ f = avg (fun j : Fin m => avg (fun y => likelihood γ j y * f y)) := by
    rw [avg_exchange (fun j y => likelihood γ j y * f y)]
    simp only [avg_mul_right, alt, mixture]
  have hw (j : Fin m) : ∑ y, weight γ (some j) y * f y =
      avg (fun y => likelihood γ j y * f y) := by
    simp only [weight, div_mul_eq_mul_div]
    simp only [avg, div_eq_mul_inv, ← sum_mul]
  simp only [hw, prior, ← mul_sum, hmean]
  simp only [avg, Fintype.card_fin]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp

private theorem single_arm (n s : ℕ) (hm : 2 ^ 20 ≤ m) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1) (hn : (n : ℝ) * γ ^ 2 ≤ Real.log m / 10)
    (f : Tape m n → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :
    (sampleLaw n s hm hN hg).mean (fun z => if z.1 ≠ none then f z.2.1 else 0) ≤
      (m : ℝ) / N * ((sampleLaw n s hm hN hg).mean (fun z => f z.2.1) + 1 / 1024) := by
  rw [prefix_mean n s hm hN hg (fun j y => if j ≠ none then f y else 0),
    prefix_mean n s hm hN hg (fun _ y => f y)]
  simp only [Fintype.sum_option, ne_eq, not_true_eq_false, if_false,
    mul_zero, sum_const_zero, zero_add, reduceCtorEq, not_false_eq_true, if_true,
    null_prefix_mean, alt_prefix_mean hm]
  simp only [prior]
  have hp : (0 : ℝ) ≤ (m : ℝ) / N := by positivity
  have hu : (m : ℝ) / N ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (show 0 < N by omega))).mpr (by exact_mod_cast hN)
  have h := (abs_le.mp (test_bound hm hn f hf)).2
  apply mul_le_mul_of_nonneg_left _ hp
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu), hp]


private theorem arm_test_update (a : Arm D N) (P : Tree D N m) (x : Data D N m n s)
    (v : Sample m n s) :
    (if a ∈ events n (result P (Function.update x a v)) then (1 : ℝ) else 0) =
      tapeTest a P (tapes x) v.2.1 := by
  have hother (b : Arm D N) (h : b ≠ a) :
      tapes x b = tapes (Function.update x a v) b := by
    funext i
    simp only [tapes, Function.update_of_ne h]
  have he : (fun i : Fin n => tapes (Function.update x a v) a i.val) = v.2.1 := by
    funext i
    simp [tapes, i.isLt]
  have h := tapeTest_eq (n := n) a P _ _ hother
  rw [he] at h
  exact h.symm

private theorem average_bound {Ω : Type*} [Fintype Ω] (L : Law Ω) (p : ℝ) (f g : Ω → ℝ)
    (h : ∀ x, f x ≤ p * (g x + 1 / 1024)) : L.mean f ≤ p * (L.mean g + 1 / 1024) := by
  apply (L.mono h).trans
  have e (x : Ω) : L.p x * (p * (g x + 1 / 1024)) =
      p * (L.p x * g x + L.p x * (1 / 1024)) := by ring
  simp only [Law.mean, e, ← mul_sum, sum_add_distrib, ← sum_mul, L.norm, one_mul]
  exact le_rfl

/-- The adaptive probability comparison of the search lemma. Independence is
derived here from the actual product mass function. -/
theorem per_arm (n s : ℕ) (hm : 2 ^ 20 ≤ m) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1) (hn : (n : ℝ) * γ ^ 2 ≤ Real.log m / 10)
    (P : Tree D N m) (a : Arm D N) :
    (productLaw D n s hm hN hg).mean
        (fun x => if a ∈ events n (result P x) ∧ labels x a ≠ none then 1 else 0) ≤
      (m : ℝ) / N * ((productLaw D n s hm hN hg).mean
        (fun x => if a ∈ events n (result P x) then 1 else 0) + 1 / 1024) := by
  unfold productLaw
  rw [← resample a, ← resample a (sampleLaw n s hm hN hg)
    (fun x => if a ∈ events n (result P x) then 1 else 0)]
  apply average_bound
  intro x
  have hl (v : Sample m n s) :
      (if a ∈ events n (result P (Function.update x a v)) ∧
        labels (Function.update x a v) a ≠ none then (1 : ℝ) else 0) =
        (if v.1 ≠ none then tapeTest a P (tapes x) v.2.1 else 0) := by
    rw [← arm_test_update a P x v]
    by_cases h : v.1 = none <;> simp [labels, h]
  simp only [hl, arm_test_update]
  exact single_arm n s hm hN hg hn _ (tapeTest_mem _ _ _)

end
end HorizonFree.Query
