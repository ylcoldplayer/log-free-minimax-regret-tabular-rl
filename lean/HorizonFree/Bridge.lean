import HorizonFree.Arbitrary
import HorizonFree.Conclude

/-! Joint regret estimates for the actual law of the interaction. -/
noncomputable section
namespace HorizonFree
open MeasureTheory
open scoped Classical

variable {m u A K : ℕ} {τ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {U Y : Type} [Fintype Y]

namespace Run
def Joint (ν : Measure Ω) (p : U → Law Y) (L : Ω → Learner Y U) (K : ℕ)
    (r g : U → Y → ℝ) (b : ℝ) : Prop :=
  b ≤ avg ν p L K (fun ω => total (L ω) r K []) ∧
  b ≤ avg ν p L K (fun ω => total (L ω) g K []) ∧
  0.9 ≤ chance ν p L K (fun ω y =>
    b ≤ total (L ω) r K [] y ∧ b ≤ total (L ω) g K [] y)

theorem Joint.one {ν : Measure Ω} {p : U → Law Y} {L : Ω → Learner Y U}
    {r : U → Y → ℝ} {b : ℝ} (h : Joint ν p L K r r b) :
    b ≤ avg ν p L K (fun ω => total (L ω) r K []) ∧
    0.9 ≤ chance ν p L K (fun ω y => b ≤ total (L ω) r K [] y) := by
  exact ⟨h.1, by simpa only [and_self] using h.2.2⟩
end Run

namespace Paper
open Kernel Size States
local instance stateFiniteBridge (m u : ℕ) : Fintype (State m u) := inferInstance

/-- The two applications differ in the episode law and the statistic R.
For mean regret R is the actual return. For static CVaR we evaluate both
statistics at the policy value. -/
theorem bridge (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (L : Ω → Run.Learner Y U)
    (p : Labels m A → U → Law Y) (σ : U → Base m u A) (R : Labels m A → U → Y → ℝ)
    (hp : ∀ i h y, Measurable fun ω => (p i (L ω h)).p y)
    (hσ : ∀ h, PlanMeas fun ω => σ (L ω h))
    (hR : ∀ i h y, Measurable fun ω => R i (L ω h) y)
    (hunit : ∀ i π y, R i π y ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i π, (p i π).mean (R i π) = (values (family hm hu ha hτ hk)).value i (σ π))
    (step : ∀ {fee b : ℝ}, 0 ≤ fee → ∀ (π : U) (v : Labels m A → Y → ℝ),
      (∀ y, Can (bias_ok hm hu ha hτ hk) fee (fun i => v i y - b)) →
        Can (bias_ok hm hu ha hτ hk) fee
          (fun i => (p i π).mean (v i) - (b + fee * (τ*(m:ℝ)^2))))
    (b : ℝ) (hs : b ≤ riskBound m u A K τ) (hroom : 10 * Real.sqrt K ≤ b / 50) :
    let v := values (family hm hu ha hτ hk)
    ∃ i, Run.Joint ν (p i) L K (fun π _ => v.best i - v.value i (σ π))
      (fun π y => v.best i - R i π y) b := by
  intro v
  let c := family hm hu ha hτ hk
  obtain ⟨i,hi⟩ := difficult hm hu ha hτ hk ν L p σ hp hσ step
  let x (π : U) (_ : Y) := excess c σ i π
  let r (π : U) (_ : Y) := v.best i - v.value i (σ π)
  let g (π : U) (y : Y) := v.best i - R i π y
  have he (π : U) (y : Y) : g π y - r π y = v.value i (σ π) - R i π y := by
    unfold g r
    ring
  have hc (π) : (p i π).mean (fun y => g π y - r π y) = 0 := by
    simp_rw [he]
    rw [Law.minus, Law.const, hmean]
    exact sub_self _
  have hrx (π) (y) : v.best i - baseline m - x π y ≤ r π y := by
    unfold r
    have hl : v.value i (σ π) - baseline m ≤ x π y := le_max_left _ _
    linarith only [hl]
  refine ⟨i,Run.conclude ν (p i) L K x r g (v.best i - baseline m) b (hp i)
    (fun h _ => (((hσ h).value c i).sub measurable_const).max measurable_const)
    (fun h _ => measurable_const.sub ((hσ h).value c i))
    (fun h y => measurable_const.sub (hR i h y)) (fun π _ => excess_bound c σ i π)
    (fun π _ => distance (best_unit c i (σ π)) (v.bounded i (σ π)))
    (fun π y => distance (best_unit c i (σ π)) (hunit i π y)) (fun _ _ => le_max_right _ _)
    hrx hc (fun π y => (he π y).symm ▸ distance (v.bounded i (σ π)) (hunit i π y))
    (large_K hm ha hτ hk).1 hroom ?_⟩
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) le_rfl) hi

end Paper
end HorizonFree
