import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# On-schedule decision trees and truthful reporting

This file studies the reward and stopped good-pull count of finite trees at
fixed labels, after collapsing the deterministic delays. The clock enters
through the transition rules: a report above the context loses all reward,
and every affordable report becomes the next context. No assumption on the
learner's reports is used for the upper bound.
-/

namespace HorizonFree.Policy
noncomputable section

/-- One unit of reward in the score units of the paper. -/
def scale (m : ℕ) : ℝ := 32 * (m : ℝ)

/-- The terminal payment, in score units. -/
def base (m p : ℕ) (k : ℤ) : ℝ := 16 * (m : ℝ) + 8 * (p : ℝ) + k

def pay (m p : ℕ) (k : ℤ) : ℝ := base m p k / scale m

theorem pay_formula (m p : ℕ) (k : ℤ) (hm : 1 ≤ m) :
    pay m p k = 1 / 2 + (p : ℝ) / (4 * m) + (k : ℝ) / (32 * m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold pay base scale
  field_simp
  ring

def Valid (m : ℕ) (k : ℤ) : Prop := -(4 * (m : ℤ)) ≤ k ∧ k ≤ 4 * (m : ℤ)

abbrev live (m : ℕ) (k : ℤ) := -(4 * (m : ℤ)) < k ∧ k < 4 * (m : ℤ)

def step (m : ℕ) (k y : ℤ) := k + if live m k then y else 0

def hit (m : ℕ) (k : ℤ) (good : Bool) : ℝ :=
  if live m k then (if good then 1 else 0) else 0

theorem step_valid {m : ℕ} {k y : ℤ} (hk : Valid m k) (hy : -1 ≤ y ∧ y ≤ 1) :
    Valid m (step m k y) := by
  unfold Valid step live at *
  split <;> omega

theorem pay_bounds {m p : ℕ} {k : ℤ} (hm : 1 ≤ m) (hp : p ≤ m) (hk : Valid m k) :
    3 / 8 ≤ pay m p k ∧ pay m p k ≤ 7 / 8 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp' : (p : ℝ) ≤ m := by exact_mod_cast hp
  have hk₁ : -(4 * (m : ℝ)) ≤ k := by exact_mod_cast hk.1
  have hk₂ : (k : ℝ) ≤ 4 * m := by exact_mod_cast hk.2
  have hs : 0 < scale m := by unfold scale; positivity
  unfold pay
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  unfold base scale
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]

/-- Expectation over a finite list of outcomes, also used for the reset. -/
def avg {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

variable {ι : Type*} [Fintype ι] {w f g : ι → ℝ}

private theorem avg_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

private theorem avg_const (hw : ∑ i, w i = 1) (a : ℝ) : avg w (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, hw, one_mul]

private theorem avg_add (w f g : ι → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

private theorem avg_mul (w f : ι → ℝ) (a : ℝ) :
    avg w (fun i => a * f i) = a * avg w f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]

/--
`Outcome m γ n p k honest V Z` certifies a finite decision tree with
`n` active layers left, current context `p`, score `k`, expected return
`V` and expected stopped count `Z`. When `honest = true`, all reports
must equal the current context. The flag `false` allows arbitrary play.

* `mix` permits randomization, including the selection of the arm.
* `draw` describes one fixed arm at one history. Its atoms can include
  any random coins used to choose a report after seeing the sign vector.
  The mean constraint concerns the sign *before* selecting the report.
* After the first false report the current arm still counts, while future
  counts are discarded. A lower report can still receive a reward, so its
  continuation is evaluated at the lowered context. After an overreport
  neither statistic depends on further observations.
-/
inductive Outcome (m : ℕ) (γ : ℝ) : ℕ → ℕ → ℤ → Bool → ℝ → ℝ → Prop
  | terminal {p r : ℕ} {k : ℤ} {honest : Bool}
      (hr : 1 ≤ r ∧ r ≤ m) (ht : honest = true → r = p) :
      Outcome m γ 0 p k honest (if r ≤ p then pay m r k else 0) 0
  | mix {n p d : ℕ} {k : ℤ} {honest : Bool}
      {w V Z : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
      (child : ∀ i, Outcome m γ n p k honest (V i) (Z i)) :
      Outcome m γ n p k honest (avg w V) (avg w Z)
  | draw {n p d : ℕ} {k : ℤ} {honest : Bool}
      {w V Z : Fin d → ℝ} {y : Fin d → ℕ → ℤ} {r : Fin d → ℕ}
      (good : Bool) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
      (hy : ∀ i q, -1 ≤ y i q ∧ y i q ≤ 1)
      (mean : avg w (fun i => (y i p : ℝ)) = if good then γ else 0)
      (hr : ∀ i, 1 ≤ r i ∧ r i ≤ m) (ht : honest = true → ∀ i, r i = p)
      (child : ∀ i, r i ≤ p →
        Outcome m γ n (r i) (step m k (y i (r i))) honest (V i) (Z i)) :
      Outcome m γ (n + 1) p k honest
        (avg w fun i => if r i ≤ p then V i else 0)
        (hit m k good + avg w fun i => if r i = p then Z i else 0)


variable {m n p r : ℕ} {k yp yr : ℤ} {γ V Z : ℝ} {honest : Bool}

/-- Invariant for the induction, in score units.
The baseline `b` may depend on the random sign at a given node. -/
structure Estimate (m : ℕ) (γ : ℝ) (n : ℕ) (b : ℝ) (honest : Bool) (V Z : ℝ) : Prop where
  nonneg : 0 ≤ Z
  count : Z ≤ n
  upper : scale m * V ≤ b + γ * Z
  exactValue : honest = true → scale m * V = b + γ * Z

private theorem scale_pos (hm : 1 ≤ m) : 0 < scale m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold scale
  positivity

private theorem base_floor (p : ℕ) (hm : 1 ≤ m) (hk : Valid m k) :
    5 ≤ base m p k := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk' : -(4 * (m : ℝ)) ≤ k := by exact_mod_cast hk.1
  unfold base
  linarith [Nat.cast_nonneg (α := ℝ) p]

private theorem Estimate.average {b v z : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h : ∀ i, Estimate m γ n (b i) honest (v i) (z i)) :
    Estimate m γ n (avg w b) honest (avg w v) (avg w z) := by
  constructor
  · simpa only [avg_const hw1] using
      (avg_mono (f := fun _ => 0) hw fun i => (h i).nonneg)
  · simpa only [avg_const hw1] using
      (avg_mono (g := fun _ => (n : ℝ)) hw fun i => (h i).count)
  · rw [← avg_mul, ← avg_mul, ← avg_add]
    exact avg_mono hw fun i => (h i).upper
  · intro ht
    rw [← avg_mul, ← avg_mul, ← avg_add]
    exact congrArg (avg w) (funext fun i => (h i).exactValue ht)

private theorem step_baseline {y : ι → ℤ} {good : Bool} (m p : ℕ) (k : ℤ)
    (hw1 : ∑ i, w i = 1)
    (mean : avg w (fun i => (y i : ℝ)) = if good then γ else 0) :
    avg w (fun i => base m p (step m k (y i))) = base m p k + γ * hit m k good := by
  by_cases hl : live m k
  · have e : ∀ i, base m p (step m k (y i)) = base m p k + (y i : ℝ) := by
      intro i
      simp only [base, step, if_pos hl, Int.cast_add, add_assoc]
    simp_rw [e]
    rw [avg_add, avg_const hw1, mean]
    cases good <;> simp [hit, hl]
  · simp [step, hl, hit, avg_const hw1]

/-- A wrong report costs at least five score units even if the continuation
achieves the inductive upper bound. This compares two *different* coordinates
of the observed vector. -/
private theorem margin_units (hm : 1 ≤ m) (hk : Valid m k)
    (hp : -1 ≤ yp ∧ yp ≤ 1) (hr : -1 ≤ yr ∧ yr ≤ 1)
    (hne : r ≠ p) (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1)
    (h : r ≤ p → Estimate m γ n (base m r (step m k yr)) honest V Z) :
    scale m * (if r ≤ p then V else 0) ≤ base m p (step m k yp) - 5 := by
  by_cases hle : r ≤ p
  · rw [if_pos hle]
    have hrp : (r : ℝ) + 1 ≤ p := by exact_mod_cast (show r + 1 ≤ p by omega)
    have hy : (step m k yr : ℝ) ≤ (step m k yp : ℝ) + 2 := by
      have hy' : step m k yr ≤ step m k yp + 2 := by
        unfold step
        split <;> omega
      exact_mod_cast hy'
    have hu := (h hle).upper
    unfold base at hu ⊢
    linarith [mul_le_mul_of_nonneg_left (h hle).count hγ]
  · rw [if_neg hle, mul_zero]
    exact sub_nonneg.mpr (base_floor p hm (step_valid hk hp))

private theorem report_estimate (hm : 1 ≤ m) (hk : Valid m k)
    (hp : -1 ≤ yp ∧ yp ≤ 1) (hr : -1 ≤ yr ∧ yr ≤ 1)
    (heq : r = p → yr = yp) (ht : honest = true → r = p)
    (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1)
    (h : r ≤ p → Estimate m γ n (base m r (step m k yr)) honest V Z) :
    Estimate m γ n (base m p (step m k yp)) honest
      (if r ≤ p then V else 0) (if r = p then Z else 0) := by
  by_cases he : r = p
  · rw [if_pos he.le, if_pos he, ← heq he, ← he]
    exact h he.le
  · rw [if_neg he]
    refine ⟨le_rfl, Nat.cast_nonneg _, ?_, fun ht' => (he (ht ht')).elim⟩
    linarith [margin_units hm hk hp hr he hγ hn h]

/-- Simultaneous induction on arbitrary policy trees. The extra unit in the
count bound is charged before testing the report for equality. -/
theorem Outcome.estimate (tree : Outcome m γ n p k honest V Z)
    (hm : 1 ≤ m) (hk : Valid m k) (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1) :
    Estimate m γ n (base m p k) honest V Z := by
  induction tree with
  | @terminal p r k honest hr ht =>
    refine ⟨le_rfl, by simp, ?_, ?_⟩
    · by_cases h : r ≤ p
      · rw [if_pos h, pay, mul_div_cancel₀ _ (scale_pos hm).ne', mul_zero, add_zero]
        have h' : (r : ℝ) ≤ p := by exact_mod_cast h
        unfold base
        linarith
      · rw [if_neg h, mul_zero, mul_zero, add_zero]
        linarith [base_floor p hm hk]
    · intro ht'
      rw [ht ht', if_pos le_rfl, pay, mul_div_cancel₀ _ (scale_pos hm).ne', mul_zero, add_zero]
  | @mix n p d k honest w V Z hw hw1 child ih =>
    simpa only [avg_const hw1] using
      Estimate.average (b := fun _ => base m p k) hw hw1 (fun i => ih i hk hn)
  | @draw n p d k honest w V Z y r good hw hw1 hy mean hr ht child ih =>
    have hn' : (n : ℝ) * γ ≤ 1 := by
      rw [Nat.cast_add, Nat.cast_one] at hn
      linarith
    have ha := Estimate.average
      (b := fun i => base m p (step m k (y i p)))
      (v := fun i => if r i ≤ p then V i else 0)
      (z := fun i => if r i = p then Z i else 0)
      hw hw1 (fun i => report_estimate hm hk (hy i p) (hy i (r i))
        (fun h => congrArg (y i) h) (fun h => ht h i) hγ hn'
        (fun h => ih i h (step_valid hk (hy i (r i))) hn'))
    rw [step_baseline (y := fun i => y i p) m p k hw1 mean] at ha
    have hh : 0 ≤ hit m k good ∧ hit m k good ≤ 1 := by
      unfold hit
      split_ifs <;> simp
    refine ⟨add_nonneg hh.1 ha.nonneg, ?_, ?_, ?_⟩
    · rw [Nat.cast_succ, add_comm (hit m k good)]
      exact add_le_add ha.count hh.2
    · rw [mul_add, ← add_assoc]
      exact ha.upper
    · intro h
      rw [mul_add, ← add_assoc]
      exact ha.exactValue h

/-- Post-observation comparison from the value lemma. No moment assumption
on the two displayed signs is needed here. Their means enter one step
earlier in the tree, before the draw. -/
theorem wrong_report (hm : 1 ≤ m) (hk : Valid m k)
    (hp : -1 ≤ yp ∧ yp ≤ 1) (hr : -1 ≤ yr ∧ yr ≤ 1)
    (hne : r ≠ p) (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1)
    (child : r ≤ p → Outcome m γ n r (step m k yr) honest V Z) :
    (if r ≤ p then V else 0) ≤ pay m p (step m k yp) - 5 / (32 * (m : ℝ)) := by
  change _ ≤ base m p (step m k yp) / scale m - 5 / scale m
  rw [← sub_div, le_div_iff₀ (scale_pos hm), mul_comm]
  exact margin_units hm hk hp hr hne hγ hn
    (fun h => (child h).estimate hm (step_valid hk hr) hγ hn)

/-- Both the per-policy upper bound and its equality case. -/
theorem Outcome.decomposition (tree : Outcome m γ n p k honest V Z)
    (hm : 1 ≤ m) (hk : Valid m k) (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1) :
    V ≤ pay m p k + γ / (32 * (m : ℝ)) * Z ∧
    (honest = true → V = pay m p k + γ / (32 * (m : ℝ)) * Z) := by
  have a := tree.estimate hm hk hγ hn
  change V ≤ base m p k / scale m + γ / scale m * Z ∧
    (honest = true → V = base m p k / scale m + γ / scale m * Z)
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (scale_pos hm),
    eq_div_iff (scale_pos hm).ne', mul_comm]
  exact ⟨a.upper, a.exactValue⟩

/-- The attainable values may be restricted to a particular MDP's menus of
arms. It suffices that all values come from valid trees and at least one
truthful policy is feasible. -/
theorem entry_value {feasible : Set ℝ}
    (hm : 1 ≤ m) (hk : Valid m k) (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1)
    (models : ∀ v ∈ feasible, ∃ z, Outcome m γ n p k false v z)
    (truthful : ∃ v ∈ feasible, ∃ z, Outcome m γ n p k true v z) :
    pay m p k ≤ sSup feasible ∧
    sSup feasible ≤ pay m p k + (n : ℝ) * γ / (32 * (m : ℝ)) := by
  obtain ⟨v, hv, z, hz⟩ := truthful
  have hu : ∀ x ∈ feasible, x ≤ pay m p k + (n : ℝ) * γ / (32 * (m : ℝ)) := by
    intro x hx
    obtain ⟨y, hy⟩ := models x hx
    refine (hy.decomposition hm hk hγ hn).1.trans (add_le_add le_rfl ?_)
    rw [div_mul_eq_mul_div, mul_comm (n : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy.estimate hm hk hγ hn).count hγ)
      (scale_pos hm).le
  refine ⟨le_trans ?_ (le_csSup ⟨_, fun _ hx => hu _ hx⟩ hv), csSup_le ⟨v, hv⟩ hu⟩
  rw [(hz.decomposition hm hk hγ hn).2 rfl]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hγ (scale_pos hm).le)
    (hz.estimate hm hk hγ hn).nonneg)

/-- Average over the reset triple. The same result covers any finite
distribution of initial conditions, with no uniformity requirement. -/
theorem reset_decomposition {p : ι → ℕ} {k : ι → ℤ} {v z : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : 1 ≤ m) (hk : ∀ i, Valid m (k i))
    (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1)
    (trees : ∀ i, Outcome m γ n (p i) (k i) honest (v i) (z i)) :
    avg w v ≤ avg w (fun i => pay m (p i) (k i)) + γ / (32 * (m : ℝ)) * avg w z ∧
    (honest = true →
      avg w v = avg w (fun i => pay m (p i) (k i)) + γ / (32 * (m : ℝ)) * avg w z) := by
  rw [← avg_mul, ← avg_add]
  constructor
  · exact avg_mono hw fun i => ((trees i).decomposition hm (hk i) hγ hn).1
  · intro ht
    exact congrArg (avg w) (funext fun i => ((trees i).decomposition hm (hk i) hγ hn).2 ht)

/-- The paper's regret decomposition, comparing the learner with *any*
feasible truthful policy. The informed first-good-arm policy is one such
choice. The comparator need not be an optimizer. -/
theorem regret_decomposition {p : ι → ℕ} {k : ι → ℤ}
    {informedV informedZ learnerV learnerZ : ι → ℝ} {best : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : 1 ≤ m) (hk : ∀ i, Valid m (k i))
    (hγ : 0 ≤ γ) (hn : (n : ℝ) * γ ≤ 1)
    (informed : ∀ i, Outcome m γ n (p i) (k i) true (informedV i) (informedZ i))
    (learner : ∀ i, Outcome m γ n (p i) (k i) false (learnerV i) (learnerZ i))
    (optimal : avg w informedV ≤ best) :
    γ / (32 * (m : ℝ)) * (avg w informedZ - avg w learnerZ) ≤ best - avg w learnerV := by
  have hi := (reset_decomposition hw hm hk hγ hn informed).2 rfl
  have hl := (reset_decomposition hw hm hk hγ hn learner).1
  rw [mul_sub]
  linarith

end
end HorizonFree.Policy
