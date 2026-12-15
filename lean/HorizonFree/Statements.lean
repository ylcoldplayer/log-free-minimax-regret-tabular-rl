import HorizonFree.Universal

/-! Manuscript statements with the quantifiers in their printed order.
The finite state types, horizon and reward rules are fixed before the
learner is chosen. Only the hidden table is selected after the learner. -/
namespace HorizonFree.Paper
open Kernel States MeasureTheory
local instance stateFiniteStatements (m u : ℕ) : Fintype (State m u) := inferInstance

theorem burnIn_linear (m A : ℕ) : burnIn m A = (A / (2:ℝ)) * burnIn m 2 := by
  unfold burnIn
  push_cast
  exact threshold_linear _ _ _ _

universe v

/-- Theorem 1.2. The state count and horizon do not depend on A, K,
the learner or its private probability space. -/
theorem theorem_1_2 {m u : ℕ} (hm : 2^20 ≤ m) (hu : m = 2^u) :
    ∃ S H : ℕ, Fintype.card (State m u) = S ∧ H = Size.H m ∧ H^8 ≤ S ∧
    ∀ (A : ℕ) (ha : 2 ≤ A), burnIn m A = (A / (2:ℝ)) * burnIn m 2 ∧
    ∀ (K : ℕ) (hk : burnIn m A ≤ K),
    let c := family hm hu ha zero_lt_one (K := K) (by simpa)
    (∀ i rs, Trace sink (step (c i)) start rs →
      0 ≤ rs.sum ∧ rs.sum ≤ 1 ∧ payments rs ≤ 1) ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (L : Ω → BaseLearner m u A), ObsMeas L →
    ∃ i, MeanGuarantee ν L c i K (κ * Real.sqrt ((S:ℝ) * A * K * Real.log m)) := by
  obtain ⟨hs,_,hh,_⟩ := dimensions hm hu
  refine ⟨Size.S m u, Size.H m, hs, rfl, hh, fun A ha => ⟨burnIn_linear m A,?_⟩⟩
  intro K hk c
  refine ⟨fun i _ => return_bound (c i), ?_⟩
  intro Ω _ ν _ L hL
  simpa only [meanBound, target, div_one] using mean_every_learner hm hu ha hk ν L hL

/-- Corollary 1.4. Here S already includes the extra state. -/
theorem corollary_1_4 {m u : ℕ} (hm : 2^20 ≤ m) (hu : m = 2^u) :
    ∃ S H : ℕ, Fintype.card (Option (State m u)) = S ∧ H = Size.H m ∧ H^8 ≤ S ∧
    ∀ (A : ℕ) (ha : 2 ≤ A) (τ : ℝ) (hτ : 0 < τ) (h₁ : τ ≤ 1)
      (K : ℕ) (hk : burnIn m A / τ ≤ K),
    let c := family hm hu ha hτ hk
    (∀ i rs, Trace (some sink) (extraStep (c i) hτ h₁) (some start) rs →
      0 ≤ rs.sum ∧ rs.sum ≤ 1 ∧ payments rs ≤ 1) ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (L : Ω → RiskLearner m u A), ObsMeas L →
    ∃ i, RiskGuarantee ν L c hτ h₁ i K (κ * Real.sqrt ((S:ℝ) * A * K * Real.log m / τ)) := by
  obtain ⟨_,hs,_,hh⟩ := dimensions hm hu
  refine ⟨Size.S m u + 1, Size.H m, hs, rfl, hh, ?_⟩
  intro A ha τ hτ h₁ K hk c
  refine ⟨fun i _ => extra_return_bound (c i) hτ h₁, ?_⟩
  intro Ω _ ν _ L hL
  simpa only [riskBound, target, Nat.cast_add, Nat.cast_one] using
    cvar_every_learner hm hu ha hτ h₁ hk ν L hL

end HorizonFree.Paper
