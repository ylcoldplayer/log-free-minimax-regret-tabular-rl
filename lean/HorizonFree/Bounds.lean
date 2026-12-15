import HorizonFree.Reduction
import HorizonFree.Azuma

/-! Consequences of the comparison for the paper's state counts. -/
noncomputable section
namespace HorizonFree
open MeasureTheory

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Law I}
  {μ : I → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {Z : I → ℝ} {X R : I → ℕ → Ω → ℝ}
  {m A K u : ℕ} {τ : ℝ}

theorem large_K (hm : 2^20 ≤ m) (ha : 2 ≤ A) (hτ : 0 < τ)
    (hk : burnIn m A / τ ≤ K) :
    0 < K ∧ 0 < gamma m A K τ ∧ gamma m A K τ ≤ 1 / (m : ℝ)^4 := by
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (Size.B_pos (m := m) (by omega))
  have hn : 0 < ((A * Size.N m : ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Size.N_pos (by omega)))
  have hk' : burnIn m A ≤ τ * K := by rw [mul_comm]; exact (div_le_iff₀ hτ).mp hk
  obtain ⟨h₀, hg, hγ, _⟩ := bias_bounds (by exact_mod_cast hm) hb hn hk'
  exact ⟨Nat.cast_pos.mp (pos_of_mul_pos_right h₀ hτ.le), hg, hγ⟩

theorem enough_states (hm : 2^20 ≤ m) : (2:ℝ)^192 ≤ (Size.S m u : ℝ) := by
  have hm' : 1 ≤ m := by omega
  have hd : 0 < Size.D m := (Size.B_pos hm').trans (Size.B_le_D hm')
  have h := (Size.N_huge hm).trans ((Nat.le_mul_of_pos_left _ hd).trans
    (Size.state_bounds (u := u) hm').1)
  exact_mod_cast h

def meanBound (m u A K : ℕ) := target m (Size.S m u) A K 1
def riskBound (m u A K : ℕ) (τ : ℝ) := target m ((Size.S m u : ℝ) + 1) A K τ

theorem bound_pos (hm : 2^20 ≤ m) (ha : 2 ≤ A) (hK : 0 < K) (hτ : 0 < τ) :
    0 < riskBound m u A K τ := by
  have h : 0 < Real.log m := by linarith [log_large (m := m) (by exact_mod_cast hm)]
  have hA : 0 < A := by omega
  unfold riskBound target κ
  positivity

theorem base_le_risk (hm : 2^20 ≤ m) : meanBound m u A K ≤ riskBound m u A K 1 := by
  have h : 0 < Real.log m := by linarith [log_large (m := m) (by exact_mod_cast hm)]
  unfold meanBound riskBound target κ
  gcongr
  linarith

theorem risk_conclusion (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K)
    (counts : Comparison P μ m ((m:ℝ)^2) K (gamma m A K τ) Z
      (fun i => total (X i) K) (fun i => total (R i) K)) :
    ∃ i, riskBound m u A K τ ≤ (∫ w, total (R i) K w ∂μ i) ∧
      0.9 ≤ (μ i).real {w | riskBound m u A K τ ≤ total (R i) K w} := by
  obtain ⟨i, h₁, h₂⟩ := selected hm hu ha hτ hk counts
  have hb := bound_pos (u := u) hm ha (large_K hm ha hτ hk).1 hτ
  have h : riskBound m u A K τ ≤ 1.02 * riskBound m u A K τ := by linarith
  refine ⟨i, h.trans h₁, le_trans (by norm_num : (0.9:ℝ) ≤ 11/12) (h₂.trans
    (measureReal_mono ?_))⟩
  exact fun _ hw => h.trans hw

/-- One fixed table simultaneously works for the two kinds of regret. -/
theorem mean_conclusion (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hk : burnIn m A ≤ K)
    (counts : Comparison P μ m ((m:ℝ)^2) K (gamma m A K 1) Z
      (fun i => total (X i) K) (fun i => total (R i) K))
    {η : I → ℕ → Ω → ℝ} (noise : ∀ i, Centered (μ i) (η i) K)
    (bounded : ∀ i t, t < K → ∀ᵐ w ∂μ i, |η i t w| ≤ 1) :
    ∃ i, meanBound m u A K ≤ (∫ w, total (R i) K w ∂μ i) ∧
      meanBound m u A K ≤ (∫ w, total (R i) K w + total (η i) K w ∂μ i) ∧
      0.9 ≤ (μ i).real {w | meanBound m u A K ≤ total (R i) K w ∧
        meanBound m u A K ≤ total (R i) K w + total (η i) K w} := by
  have hk' : burnIn m A / 1 ≤ K := by simpa
  obtain ⟨i, hi, hp⟩ := selected hm hu ha zero_lt_one hk' counts
  have hK := (large_K hm ha zero_lt_one hk').1
  have h : 1.02 * meanBound m u A K ≤ 1.02 * riskBound m u A K 1 :=
    mul_le_mul_of_nonneg_left (base_le_risk hm) (by norm_num)
  have room : 10 * Real.sqrt K ≤ meanBound m u A K / 50 :=
    fluctuation_room (by exact_mod_cast hm) (enough_states hm) (by exact_mod_cast ha)
      (Nat.cast_pos.mpr hK)
  have hroom : 3 * Real.sqrt K ≤ meanBound m u A K / 50 := by
    linarith [Real.sqrt_nonneg K]
  refine ⟨i, realized_azuma hK (noise i) (bounded i) (counts.regretInt i) hroom (h.trans hi)
    (hp.trans (measureReal_mono ?_))⟩
  exact fun _ hw => h.trans hw

/-- Gap equality under the CVaR gadget, for every chosen policy, with a
common policy domain on the active branch. -/
theorem cvar_gap {J U V : Type*} [Fintype J] (p : U → Law J) (g : U → J → ℝ)
    (hg : ∀ u i, g u i ≤ 1) (restrict : V → U) (hs : Function.Surjective restrict)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (π : V) :
    (⨆ v, ((p (restrict v)).branch hτ h₁).cvar (Law.payoff (g (restrict v))) τ) -
        ((p (restrict π)).branch hτ h₁).cvar (Law.payoff (g (restrict π))) τ =
      (⨆ u, (p u).mean (g u)) - (p (restrict π)).mean (g (restrict π)) := by
  rw [Law.optimal_branch restrict hs p g hg, Law.cvar_branch _ _ hτ h₁ (hg _)]

end HorizonFree
