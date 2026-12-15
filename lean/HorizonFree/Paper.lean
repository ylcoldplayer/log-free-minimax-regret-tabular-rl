import HorizonFree.Coupling
import HorizonFree.Growth
import HorizonFree.Separation

/-! # The manuscript's family and the conditional comparison argument

The results below specialize the count-based comparison to these stationary
kernels. The unconditional results for every learner are in Universal.lean.
They use the same family, with a direct value and query argument. -/
noncomputable section
namespace HorizonFree.Paper
open Kernel Size States MeasureTheory
variable {m u A K : ℕ} {τ : ℝ}

local instance stateFinite (m u : ℕ) : Fintype (State m u) := inferInstance

/-- Instantiate the known part of the construction independently of the
label table. -/
def family (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (i : Labels m A) : Setup m u A where
  hu := hu
  hu' := by by_contra! h; have hz : u = 0 := by omega
            rw [hz, pow_zero] at hu
            omega
  bias := gamma m A K τ
  hg := by
    obtain ⟨_, h₁, h₂⟩ := large_K hm ha hτ hk
    have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact ⟨h₁.le, h₂.trans (div_le_self zero_le_one (one_le_pow₀ h))⟩
  labels a := i a.1 a.2

theorem dimensions (hm : 2^20 ≤ m) (hu : m = 2^u) :
    Fintype.card (State m u) = S m u ∧ Fintype.card (Option (State m u)) = S m u + 1 ∧
    (H m)^8 ≤ S m u ∧ (H m)^8 ≤ S m u + 1 :=
  ⟨state_card hu, cvar_state_card hu, horizon_pow (by omega),
    (horizon_pow (by omega)).trans (Nat.le_succ _)⟩

abbrev Base (m u A : ℕ) := Plan (State m u) A
abbrev Extra (m u A : ℕ) := Plan (Option (State m u)) A

def values (c : Labels m A → Setup m u A) :
    Values (Labels m A) (Base m u A) (Path (State m u) A (H m)) where
  law i π := baseLaw (c i) π
  reward i _ := baseReward (c i)
  unit _ _ y := clipped_unit _ _ y

def riskValue (c : Labels m A → Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    (i : Labels m A) (π : Extra m u A) :=
  (extraLaw (c i) hτ h₁ π).cvar (extraReward (c i) hτ h₁) τ

theorem active_value (c : Labels m A → Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    (i : Labels m A) (π : Extra m u A) :
    riskValue c hτ h₁ i π = (values c).value i (restrict π) :=
  cvar_kernel (c i) hτ h₁ π

theorem optimal_value (c : Labels m A → Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    (i : Labels m A) :
    (⨆ π, riskValue c hτ h₁ i π) = (values c).best i := by
  simp_rw [active_value]
  exact (restrict_onto (A := A) (start : State m u)).iSup_comp ((values c).value i)

variable {Ω Seed : Type} [Fintype Seed] [mΩ : MeasurableSpace Ω]
    {μ : Labels m A → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {X : Labels m A → ℕ → Ω → ℝ}

/-- Theorem 1.2 under the episode, replay and return-law representation. -/
theorem mean_lower_bound (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hk : burnIn m A ≤ K)
    {e : InformedModel m A K 1 Seed} {π : Labels m A → ℕ → Ω → Base m u A}
    {G : Labels m A → ℕ → Ω → ℝ} {F : Labels m A → Filtration ℕ mΩ} :
    let v := values (family hm hu ha zero_lt_one (K := K) (by simpa))
    Represented K 1 μ v π e X → Returns K μ v π G F →
    let r := fun i => total (v.gap π i) K
    let g := fun i => total (fun t w => v.best i - G i t w) K
    let b := meanBound m u A K
    ∃ i, b ≤ (∫ w, r i w ∂μ i) ∧ b ≤ (∫ w, g i w ∂μ i) ∧
      0.9 ≤ (μ i).real {w | b ≤ r i w ∧ b ≤ g i w} := by
  intro v rep ret
  exact main_bound hm hu ha hk rep ret

/-- Corollary 1.4 with the actual extra-state trajectory law in the CVaR. -/
theorem cvar_lower_bound (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (hk : burnIn m A / τ ≤ K)
    {e : InformedModel m A K τ Seed} {π : Labels m A → ℕ → Ω → Extra m u A} :
    let c := family hm hu ha hτ hk
    Represented K τ μ (values c) (fun i t w => restrict (π i t w)) e X →
    let b := riskBound m u A K τ
    let reg := fun i => total (fun t w =>
      (⨆ a, riskValue c hτ h₁ i a) - riskValue c hτ h₁ i (π i t w)) K
    ∃ i, b ≤ (∫ w, reg i w ∂μ i) ∧ 0.9 ≤ (μ i).real {w | b ≤ reg i w} := by
  intro c rep b reg
  have he : reg = fun i => total ((values c).gap (fun i t w => restrict (π i t w)) i) K := by
    funext i
    unfold reg
    simp_rw [optimal_value, active_value]
    rfl
  rw [he]
  exact risk_conclusion hm hu ha hτ hk (rep.comparison hm ha hτ hk)

end HorizonFree.Paper
