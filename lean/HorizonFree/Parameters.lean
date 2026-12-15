import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real arithmetic used in the lower bound. The counts in the manuscript are
coerced to ℝ. Nₐ is the total number of arms in one group, i.e. A * N. -/
noncomputable section
namespace HorizonFree

def threshold (m B Nₐ : ℝ) := B * m^9 * Nₐ * Real.log m / 200000
def bias (m B Nₐ K₀ : ℝ) := Real.sqrt (B * m * Nₐ * Real.log m / (200000 * K₀))
def κ : ℝ := Real.sqrt (1 / 100000) / (64 * Real.sqrt 200)
def target (m S A K τ : ℝ) := κ * Real.sqrt (S * A * K * Real.log m / τ)

variable {m B Nₐ K₀ S A K τ D : ℝ}

theorem log_large (hm : 2^20 ≤ m) : 1 ≤ Real.log m := by
  have h : Real.exp 1 ≤ m := by linarith [Real.exp_one_lt_three]
  simpa using Real.log_le_log (Real.exp_pos 1) h

theorem bias_bounds (hm : 2^20 ≤ m) (hB : 0 < B) (hN : 0 < Nₐ)
    (hk : threshold m B Nₐ ≤ K₀) :
    0 < K₀ ∧ 0 < bias m B Nₐ K₀ ∧ bias m B Nₐ K₀ ≤ 1 / m^4 ∧
    (bias m B Nₐ K₀)^2 * (200000 * K₀) = B * m * Nₐ * Real.log m := by
  have h : 0 < m := by linarith
  have hl : 0 < Real.log m := by linarith [log_large hm]
  unfold threshold at hk
  have hK : 0 < K₀ := lt_of_lt_of_le (by positivity) hk
  unfold bias
  refine ⟨hK, by positivity, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, ?_⟩
  · field_simp
    linarith
  · rw [Real.sq_sqrt (by positivity)]
    field_simp

theorem threshold_linear (m B N A : ℝ) :
    threshold m B (A * N) = (A / 2) * threshold m B (2 * N) := by
  unfold threshold
  ring

theorem cap_inactive (hm : 2^20 ≤ m) (hB : 0 < B) (hN : 0 < Nₐ)
    (hs : S * A ≤ 100 * m^2 * B * m * Nₐ) :
    S * A ≤ threshold m B Nₐ := by
  have h : 0 < m := by linarith
  have h₁ : (2^20 : ℝ)^6 ≤ m^6 := pow_le_pow_left₀ (by norm_num) hm 6
  have h₂ : 20000000 ≤ m^6 * Real.log m := by
    nlinarith only [mul_le_mul_of_nonneg_left (log_large hm) (show 0 ≤ m^6 by positivity), h₁]
  unfold threshold
  apply hs.trans
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ B * m^3 * Nₐ by positivity)]

theorem kappa_sq : κ ^ 2 = 1 / 81920000000 := by
  unfold κ
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

theorem scale (hm : 2^20 ≤ m) (hB : 0 < B) (hN : 0 < Nₐ)
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hτ : 0 < τ) (hK : 0 < K)
    (hs : S * A ≤ 100 * m^2 * B * m * Nₐ) :
    target m S A K τ ≤ K * m^2 * bias m B Nₐ (τ * K) / (64 * m) := by
  have h : 0 < m := by linarith
  have hl : 0 < Real.log m := by linarith [log_large hm]
  unfold target bias
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, kappa_sq, Real.sq_sqrt (by positivity), div_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [hs]

/-- There is even room for a 10√K Chebyshev deviation in place of 3√K. -/
theorem fluctuation_room (hm : 2^20 ≤ m) (hS : 2^192 ≤ S) (hA : 2 ≤ A)
    (hK : 0 < K) : 10 * Real.sqrt K ≤ target m S A K 1 / 50 := by
  have hs : 0 < S := by linarith
  have ha : 0 < A := by linarith
  have hl := log_large hm
  have hp : 0 < Real.log m := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  unfold target
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow, mul_pow, kappa_sq, Real.sq_sqrt hK.le,
      Real.sq_sqrt (by positivity)]
  have hprod : (2:ℝ)^192 * 2 * K * 1 ≤ S * A * K * Real.log m := by gcongr
  linarith

theorem query_fraction (hm : 2^20 ≤ m) (hB : 0 < B) (hN : 0 < Nₐ)
    (hk : threshold m B Nₐ ≤ K₀) (hd : 8 * m^2 * B * m ≤ D)
    {q : ℝ} (hq : q ≤ m^2 * K₀)
    {n : ℕ} (hn : Real.log m / 10 / bias m B Nₐ K₀ ^ 2 < (n : ℝ) + 1) :
    q / (D * Nₐ * (n + 1 : ℝ)) < 1 / 160000 := by
  obtain ⟨hK, hg, _, he⟩ := bias_bounds hm hB hN hk
  have h : 0 < m := by linarith
  have hl : 0 < Real.log m := by linarith [log_large hm]
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hb := (div_lt_iff₀ (by positivity : 0 < bias m B Nₐ K₀ ^ 2)).mp hn
  have hcmp : 160000 * m^2 * K₀ < 8 * m^2 * B * m * Nₐ * (n + 1 : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ Real.log m by positivity)
    linarith only [mul_lt_mul_of_pos_right hb (show 0 < 1600000 * m^2 * K₀ by positivity),
      congrArg (fun z => 8 * m^2 * (n + 1 : ℝ) * z) he]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [hcmp, hq, mul_le_mul_of_nonneg_right hd
    (show 0 ≤ Nₐ * (n + 1 : ℝ) by positivity)]

end HorizonFree
