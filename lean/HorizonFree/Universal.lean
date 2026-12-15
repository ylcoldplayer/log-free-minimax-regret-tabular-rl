import HorizonFree.Bridge
import HorizonFree.Observed

/-!
# Lower bounds for every history-dependent learner

The learner is a measurable function of a private random seed and full
observed trajectories, including rewards. Its output at a fixed seed
and past is a policy, with its own action probabilities at every history.
The existentially chosen table is outside all expectations and events.
-/
noncomputable section
namespace HorizonFree.Paper
open Kernel Size States MeasureTheory

local instance stateFiniteUniversal (m u : ℕ) : Fintype (State m u) := inferInstance
variable {m u A K : ℕ} {τ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

abbrev BaseLearner (m u A : ℕ) := ObsLearner (State m u) A (H m)
abbrev RiskLearner (m u A : ℕ) := ObsLearner (Option (State m u)) A (H m)

/-- Policy regret and realized regret evaluated on exactly the same run. -/
def MeanGuarantee (ν : Measure Ω) (L : Ω → BaseLearner m u A)
    (c : Labels m A → Setup m u A) (i : Labels m A) (K : ℕ) (b : ℝ) : Prop :=
  let v := values c
  let p := baseLaw (c i)
  let ℒ := fun ω => Observed.base (c i) (L ω)
  let r := fun ω => Run.total (ℒ ω) (fun π _ => v.best i - v.value i π) K []
  let g := fun ω => Run.total (ℒ ω) (fun _ y => v.best i - baseReward (c i) y) K []
  b ≤ Run.avg ν p ℒ K r ∧ b ≤ Run.avg ν p ℒ K g ∧
    0.9 ≤ Run.chance ν p ℒ K (fun ω y => b ≤ r ω y ∧ b ≤ g ω y)

/-- The value is the static lower-tail CVaR of the complete episode.
The policy is evaluated on a fresh episode of this same instance. -/
def RiskGuarantee (ν : Measure Ω) (L : Ω → RiskLearner m u A)
    (c : Labels m A → Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1) (i : Labels m A)
    (K : ℕ) (b : ℝ) : Prop :=
  let p := extraLaw (c i) hτ h₁
  let ℒ := fun ω => Observed.extra (c i) hτ h₁ (L ω)
  let r := fun ω => Run.total (ℒ ω)
    (fun π _ => (⨆ a, riskValue c hτ h₁ i a) - riskValue c hτ h₁ i π) K []
  b ≤ Run.avg ν p ℒ K r ∧ 0.9 ≤ Run.chance ν p ℒ K (fun ω y => b ≤ r ω y)

/-- Theorem 1.2, including simultaneous realized regret. The family has
S m u states and horizon H m, see dimensions. -/
theorem mean_every_learner (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hk : burnIn m A ≤ K) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (L : Ω → BaseLearner m u A) (hL : ObsMeas L) :
    ∃ i, MeanGuarantee ν L (family hm hu ha zero_lt_one (K := K) (by simpa))
      i K (meanBound m u A K) := by
  have hk' : burnIn m A / 1 ≤ K := by simpa
  let c := family hm hu ha zero_lt_one hk'
  let e := c (fun _ _ => none)
  let ℒ := fun ω => Observed.base e (L ω)
  have hmeas (h) : PlanMeas (fun ω => ℒ ω h) := Observed.base_meas e hL h
  have hroom : 10 * Real.sqrt K ≤ meanBound m u A K / 50 :=
    fluctuation_room (by exact_mod_cast hm) (enough_states hm) (by exact_mod_cast ha)
      (Nat.cast_pos.mpr (large_K hm ha zero_lt_one hk').1)
  obtain ⟨i,hi⟩ := bridge hm hu ha zero_lt_one hk' ν ℒ
    (fun i => baseLaw (c i)) id (fun i _ => baseReward (c i))
    (fun i h y => (hmeas h).base c i y) hmeas (fun _ _ _ => measurable_const)
    (fun i _ y => base_unit c i y) (base_mean c)
    (fun hf π v h => by
      rw [one_mul]
      exact physical_base hm hu ha zero_lt_one hk' (bias_ok hm hu ha zero_lt_one hk') hf π v h)
    (meanBound m u A K) (base_le_risk hm) hroom
  refine ⟨i,?_⟩
  have he : ℒ = fun ω => Observed.base (c i) (L ω) :=
    funext fun ω => Observed.base_known e (c i) (L ω)
  rw [he] at hi
  exact hi

/-- Corollary 1.4. The family has S m u + 1 states and the same horizon.
Only the unknown transitions are hidden from the learner. -/
theorem cvar_every_learner (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (hk : burnIn m A / τ ≤ K)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (L : Ω → RiskLearner m u A) (hL : ObsMeas L) :
    ∃ i, RiskGuarantee ν L (family hm hu ha hτ hk) hτ h₁ i K (riskBound m u A K τ) := by
  let c := family hm hu ha hτ hk
  let e := c (fun _ _ => none)
  let ℒ := fun ω => Observed.extra e hτ h₁ (L ω)
  have hmeas (h) : PlanMeas (fun ω => ℒ ω h) := Observed.extra_meas e hτ h₁ hL h
  obtain ⟨i,hi⟩ := bridge hm hu ha hτ hk ν ℒ
    (fun i => extraLaw (c i) hτ h₁) restrict (fun i π _ => (values c).value i (restrict π))
    (fun i h y => (hmeas h).extra c hτ h₁ i y) (fun h => (hmeas h).restrict)
    (fun i h _ => (hmeas h).restrict.value c i) (fun i π _ => (values c).bounded i (restrict π))
    (fun _ _ => Law.const _ _)
    (fun hf π v h => physical_extra hm hu ha hτ h₁ hk (bias_ok hm hu ha hτ hk) hf π v h)
    (riskBound m u A K τ) le_rfl (risk_room hm hu ha hτ h₁ hk)
  refine ⟨i,?_⟩
  have he : ℒ = fun ω => Observed.extra (c i) hτ h₁ (L ω) :=
    funext fun ω => Observed.extra_known e (c i) hτ h₁ (L ω)
  rw [he] at hi
  simp only [RiskGuarantee, optimal_value]
  simp only [active_value]
  exact hi.one

end HorizonFree.Paper
