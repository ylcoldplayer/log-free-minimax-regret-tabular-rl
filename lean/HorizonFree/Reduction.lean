import HorizonFree.Replay
import HorizonFree.Fixed
import HorizonFree.Size

/-! Interfaces joining the policy and replay calculations to the regret
inequality. The representations are proof obligations for an MDP semantics. -/
noncomputable section
namespace HorizonFree
open MeasureTheory Finset

/-- A single policy comparison at one fixed labeling and learner history,
expressed in the collapsed finite decision trees of Policy.Outcome. -/
inductive Matchup (m : ℕ) (γ : ℝ) : ℝ → ℝ → ℝ → Prop where
  | trees {J : Type} [Fintype J] (p : Law J) (ctx : J → ℕ) (k : J → ℤ)
      (vk zk v z : J → ℝ) (best : ℝ)
      (score : ∀ j, Policy.Valid m (k j))
      (informed : ∀ j, Policy.Outcome m γ (m^2) (ctx j) (k j) true (vk j) (zk j))
      (learner : ∀ j, Policy.Outcome m γ (m^2) (ctx j) (k j) false (v j) (z j))
      (optimal : p.mean vk ≤ best) :
      Matchup m γ (p.mean zk) (p.mean z) (best - p.mean v)

theorem Matchup.gap {m : ℕ} {γ Z X r : ℝ} (h : Matchup m γ Z X r) (hm : 1 ≤ m)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1 / (m:ℝ)^4) : 0 ≤ X ∧ γ / (32 * m) * (Z - X) ≤ r := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hn : ((m^2:ℕ) : ℝ) * γ ≤ 1 := by
    rw [Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans
    field_simp
    nlinarith
  cases h with
  | trees p ctx k vk zk v z best score informed learner optimal =>
    refine ⟨?_, Policy.regret_decomposition p.nn hm score hγ hn informed learner optimal⟩
    exact sum_nonneg fun j _ => mul_nonneg (p.nn j)
      ((learner j).estimate hm (score j) hγ hn).nonneg

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Law I}
  {μ : I → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {Z : I → ℝ} {X R : I → ℕ → Ω → ℝ}
  {m B N D K : ℕ} {τ γ : ℝ}

/-- A fresh count is evaluated before the actual branch coin is tossed. -/
def averageCount (P : Law I) (μ : I → Measure Ω) (X : I → ℕ → Ω → ℝ) (t : ℕ) :=
  P.mean fun i => ∫ w, X i t w ∂μ i

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem assemble (hm : 2^20 ≤ m) (hK : 0 < K) (hτ : 0 < τ)
    (hB : 0 < B) (hN : 1000000 * m < N)
    (hd : 8 * m^2 * B * m ≤ D) (hd' : D ≤ 11 * m^2 * B * m)
    (hk : threshold m B N ≤ τ * K) (he : γ = bias m B N (τ * K))
    (xi : ∀ i t, t < K → Integrable (X i t) (μ i))
    (ri : ∀ i t, t < K → Integrable (R i t) (μ i))
    (policies : ∀ i t, t < K → ∀ w, Matchup m γ (Z i) (X i t w) (R i t w))
    (replay : ∀ t < K, Replay B D N m K τ γ (averageCount P μ X t))
    (informed : 59 / 100 * (m:ℝ)^2 < P.mean Z) :
    Comparison P μ m ((m:ℝ)^2) K γ Z (fun i => total (X i) K) (fun i => total (R i) K) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hγ, hg, _⟩ := bias_bounds (by exact_mod_cast hm) (Nat.cast_pos.mpr hB) hn hk
  rw [← he] at hγ hg
  have hpol := fun i t ht w => (policies i t ht w).gap (by omega) hγ.le hg
  refine ⟨fun i w => sum_nonneg fun t ht => (hpol i t (mem_range.mp ht) w).1,
    fun i => integrable_finsetSum _ (fun t ht => xi i t (mem_range.mp ht)),
    fun i => integrable_finsetSum _ (fun t ht => ri i t (mem_range.mp ht)), ?_, informed, ?_⟩
  · intro i w
    have h := sum_le_sum (s := range K) (fun t ht => (hpol i t (mem_range.mp ht) w).2)
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
    exact h
  · have hex : (P.mean fun i => ∫ w, total (X i) K w ∂μ i) =
        ∑ t ∈ range K, averageCount P μ X t := by
      unfold averageCount
      rw [← Law.sum_mean]
      exact congrArg P.mean (funext fun i => integral_finsetSum _
        (fun t ht => xi i t (mem_range.mp ht)))
    rw [hex]
    have h := sum_lt_sum_of_nonempty (s := range K) (nonempty_range_iff.mpr hK.ne')
      (fun t ht => (replay t (mem_range.mp ht)).bound hB hτ hN hd hd' hk he)
    rw [sum_const, card_range, nsmul_eq_mul] at h
    linarith

/-- The paper's exact choices of the bias and episode threshold. -/
def gamma (m A K : ℕ) (τ : ℝ) := bias m (Size.B m) (A * Size.N m : ℕ) (τ * K)
def burnIn (m A : ℕ) := threshold m (Size.B m) (A * Size.N m : ℕ)

theorem selected {A u : ℕ} (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K)
    (counts : Comparison P μ m ((m:ℝ)^2) K (gamma m A K τ) Z
      (fun i => total (X i) K) (fun i => total (R i) K)) :
    let bound := target m ((Size.S m u : ℝ) + 1) A K τ
    ∃ i, 1.02 * bound ≤ (∫ w, total (R i) K w ∂μ i) ∧
       11/12 ≤ (μ i).real {w | 1.02 * bound ≤ total (R i) K w} := by
  intro bound
  have hm' : (2:ℝ)^20 ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (Size.B_pos (m := m) (by omega))
  have hn : 0 < ((A * Size.N m : ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Size.N_pos (by omega)))
  have hk' : burnIn m A ≤ τ * K := by rw [mul_comm]; exact (div_le_iff₀ hτ).mp hk
  obtain ⟨h₀, hg, _, _⟩ := bias_bounds hm' hb hn hk'
  have hK : 0 < (K:ℝ) := pos_of_mul_pos_right h₀ hτ.le
  have hs : ((Size.S m u : ℝ) + 1) * A ≤
      100 * (m:ℝ)^2 * Size.B m * m * (↑(A * Size.N m : ℕ) : ℝ) := by
    exact_mod_cast Size.count_actions (m := m) (u := u) (A := A) (by omega)
  have hscale : bound ≤ K * (m:ℝ)^2 * gamma m A K τ / (64 * m) :=
    scale hm' hb hn (by positivity) (by positivity) hτ hK hs
  obtain ⟨i, hi, hpi⟩ := counts.fixed hm₀ (by positivity) hK hg
  refine ⟨i, by linarith, hpi.trans (measureReal_mono ?_)⟩
  intro w hw
  exact le_trans (mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 1.02)) hw

end HorizonFree
