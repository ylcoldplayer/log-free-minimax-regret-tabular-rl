import HorizonFree.Adaptive
import HorizonFree.Upper
import HorizonFree.Seed
import HorizonFree.Selection
import HorizonFree.PlanMeas

/-! # A single difficult instance for the entire randomized strategy

The experiment is the actual history recursion. The learner depends on
a private seed and observable paths. Neither the prior nor the unknown
label table is an input to its strategy. -/
noncomputable section
namespace HorizonFree.Paper
open Kernel States Size MeasureTheory
local instance stateFiniteArbitrary (m u : ℕ) : Fintype (State m u) := inferInstance

variable {m u A K : ℕ} {τ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {U Y : Type} [Fintype Y]

theorem baseline_nn (m : ℕ) : 0 ≤ baseline m := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun x _ =>
    le_trans (by norm_num : (0:ℝ) ≤ 3/8) (payment_bounds (Flow.resetK x) x.2.1).1

theorem best_unit (c : Labels m A → Setup m u A) (i : Labels m A) (π : Base m u A) :
    (values c).best i ∈ Set.Icc (0:ℝ) 1 := by
  letI : Nonempty (Base m u A) := ⟨π⟩
  have hh : ∀ a, (values c).value i a ≤ 1 := fun a => ((values c).bounded i a).2
  have hb : BddAbove (Set.range ((values c).value i)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hh q
  exact ⟨((values c).bounded i π).1.trans (le_ciSup hb π), ciSup_le hh⟩

theorem distance {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a-b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

def excess (c : Labels m A → Setup m u A) (σ : U → Base m u A)
    (i : Labels m A) (π : U) := max ((values c).value i (σ π) - baseline m) 0

theorem excess_bound (c : Labels m A → Setup m u A) (σ : U → Base m u A)
    (i : Labels m A) (π : U) : |excess c σ i π| ≤ 1 := by
  unfold excess
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ (baseline_nn m)).trans ((values c).bounded _ _).2) zero_le_one

theorem bias_ok (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) :
    gamma m A K τ ∈ Set.Icc (0:ℝ) 1 :=
  (family hm hu ha hτ hk (fun _ _ => none)).hg

/-- The fixed table beats the integrated positive excess by a factor of
twelve. All fresh policies are evaluated under the same table. -/
theorem difficult (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (L : Ω → Run.Learner Y U)
    (p : Labels m A → U → Law Y) (σ : U → Base m u A)
    (hp : ∀ i h y, Measurable fun ω => (p i (L ω h)).p y)
    (hσ : ∀ h, PlanMeas fun ω => σ (L ω h))
    (step : ∀ {fee b : ℝ}, 0 ≤ fee → ∀ (π : U) (v : Labels m A → Y → ℝ),
      (∀ y, Can (bias_ok hm hu ha hτ hk) fee (fun i => v i y - b)) →
        Can (bias_ok hm hu ha hτ hk) fee
          (fun i => (p i π).mean (v i) - (b + fee * (τ*(m:ℝ)^2)))) :
    let c := family hm hu ha hτ hk
    ∃ i, 1.02 * riskBound m u A K τ + 12 * Run.avg ν (p i) L K
      (fun ω => Run.total (L ω) (fun π _ => excess c σ i π) K []) <
        K * ((values c).best i - baseline m) := by
  intro c
  have hn := Size.arms hm ha
  have hpos : 0 < A*N m := by omega
  have hN : m ≤ A*N m := by omega
  let x (i : Labels m A) (π : U) (_ : Y) := excess c σ i π
  have hx (i h) (_ : Y) : Measurable fun ω => excess c σ i (L ω h) :=
    (((hσ h).value c i).sub measurable_const).max measurable_const
  have hs {fee : ℝ} (π : U) : Can (bias_ok hm hu ha hτ hk) fee
      (fun i => excess c σ i π / Envelope.price m (gamma m A K τ)) :=
    Envelope.policy_guess hm hu ha hτ hk (bias_ok hm hu ha hτ hk) (σ π)
  apply select_table hm hu ha hτ hk hpos hN
    (fun i => Run.avg ν (p i) L K (fun ω => Run.total (L ω) (x i) K []))
  exact Run.prior_avg ν (Availability.tableLaw (D m) hpos hN) p L K x hp hx
    (fun i π _ => excess_bound c σ i π) (fun ω =>
      adaptive hm ha hτ hk hpos hN (bias_ok hm hu ha hτ hk) p (excess c σ) hs step (L ω))

end HorizonFree.Paper
