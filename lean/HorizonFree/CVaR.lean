import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The variational formula from (eq:cvar), for an arbitrary finite law.
The hard family has finitely many trajectories even for randomized policies. -/
noncomputable section
namespace HorizonFree

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nn : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1

namespace Law
variable {Ω : Type*} [Fintype Ω] (P : Law Ω) (G : Ω → ℝ)

def mean (X : Ω → ℝ) := ∑ i, P.p i * X i

theorem mono {X Y : Ω → ℝ} (h : ∀ i, X i ≤ Y i) : P.mean X ≤ P.mean Y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)

@[simp] theorem const (x : ℝ) : P.mean (fun _ => x) = x := by
  simp [mean, ← Finset.sum_mul, P.norm]

theorem sum_mean {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) :
    P.mean (fun w => ∑ i ∈ s, X i w) = ∑ i ∈ s, P.mean (X i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

def objective (τ z : ℝ) := z - P.mean (fun i => max (z - G i) 0) / τ

def cvar (τ : ℝ) := sSup (P.objective G τ '' Set.Icc 0 1)

variable {τ : ℝ}

/-- The extra outcome is the payment of one on the inactive branch. -/
def branch (hτ : 0 < τ) (h₁ : τ ≤ 1) : Law (Option Ω) where
  p := fun o => match o with
    | none => 1 - τ
    | some i => τ * P.p i
  nn := by
    rintro (_ | i)
    · exact sub_nonneg.mpr h₁
    · exact mul_nonneg hτ.le (P.nn i)
  norm := by
    rw [Fintype.sum_option]
    change 1 - τ + (∑ i, τ * P.p i) = 1
    rw [← Finset.mul_sum, P.norm]
    ring

def payoff : Option Ω → ℝ
  | none => 1
  | some i => G i

theorem branch_formula (hτ : 0 < τ) (h₁ : τ ≤ 1) {z : ℝ} (hz : z ≤ 1) :
    (P.branch hτ h₁).objective (payoff G) τ z = P.mean (fun i => min z (G i)) := by
  unfold objective mean
  rw [Fintype.sum_option]
  simp only [branch, payoff, max_eq_right (sub_nonpos.mpr hz), mul_zero, zero_add,
    mul_assoc, ← Finset.mul_sum, mul_div_cancel_left₀ _ hτ.ne']
  have hz' : z = ∑ i, P.p i * z := (P.const z).symm
  calc
    _ = ∑ i, P.p i * z - ∑ i, P.p i * max (z - G i) 0 := congrArg (· - _) hz'
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total z (G i) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
        ring

/-- Lemma (lem:gadget), with no continuity or non-atomicity assumption. -/
theorem cvar_branch (hτ : 0 < τ) (h₁ : τ ≤ 1) (hG : ∀ i, G i ≤ 1) :
    (P.branch hτ h₁).cvar (payoff G) τ = P.mean G := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [P.branch_formula G hτ h₁ le_rfl]
    simp only [min_eq_right (hG _)]
  · rintro _ ⟨z, hz, rfl⟩
    rw [P.branch_formula G hτ h₁ hz.2]
    exact P.mono fun _ => min_le_right _ _

/-- Optimal values agree once restriction to active histories is surjective. -/
theorem optimal_branch {Pol Pol' : Type*} (r : Pol' → Pol) (hr : Function.Surjective r)
    (p : Pol → Law Ω) (g : Pol → Ω → ℝ) (hg : ∀ π i, g π i ≤ 1)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) :
    (⨆ π, ((p (r π)).branch hτ h₁).cvar (payoff (g (r π))) τ) =
      ⨆ π, (p π).mean (g π) := by
  simp_rw [cvar_branch _ _ hτ h₁ (hg _)]
  exact hr.iSup_comp (fun π => (p π).mean (g π))

end Law
end HorizonFree
