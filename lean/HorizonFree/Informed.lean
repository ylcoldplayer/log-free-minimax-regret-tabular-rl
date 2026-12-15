import HorizonFree.Moments
import HorizonFree.Parameters

noncomputable section
namespace HorizonFree
open MeasureTheory Finset

theorem availability {N : ℕ} (hN : 0 < N) :
    (63 : ℝ) / 100 ≤ 1 - (1 - 1 / (N : ℝ)) ^ N := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by linarith
  have ha : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hn']
    linarith
  have hb : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / N)) := by
    linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
  have hc := pow_le_pow_left₀ ha hb N
  rw [← Real.exp_nat_mul, show (N : ℝ) * -(1 / N) = -1 by field_simp, Real.exp_neg] at hc
  have hd : (Real.exp 1)⁻¹ ≤ 37 / 100 := by
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {η k : ℕ → Ω → ℝ} {m γ : ℝ} {L N : ℕ}

/-- The event of hitting either absorbing boundary before a pull.
The entire experiment, including the labels, may be part of Ω. -/
def frozen (m : ℝ) (k : ℕ → Ω → ℝ) (i : ℕ) : Set Ω := {w | 4 * m ≤ |k i w|}

structure Walk (μ : Measure Ω) (m γ : ℝ) (L : ℕ) (η k : ℕ → Ω → ℝ) : Prop where
  noise : Centered μ η L
  start : ∀ w, |k 0 w| ≤ m
  drift : ∀ i < L, ∀ w, |k i w - k 0 w - total η i w| ≤ L * γ

theorem Walk.freeze_bound (h : Walk μ m γ L η k) (hm : 2^20 ≤ m)
    (hL : (L : ℝ) = m^2) (hg : γ ≤ 1 / m^4) {i : ℕ} (hi : i < L) :
    μ.real (frozen m k i) ≤ (i : ℝ) / (8 * L) := by
  have h₀ : 0 < m := by linarith
  have hl : 0 < (L : ℝ) := by rw [hL]; positivity
  have hd : (L : ℝ) * γ ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hg hl.le).trans
    rw [hL]
    field_simp
    nlinarith
  have hr : 8 * (L : ℝ) ≤ (3 * m - 1)^2 := by rw [hL]; nlinarith
  refine (h.noise.tail hi.le (show 0 < 3 * m - 1 by linarith) ?_).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hr)
  intro w hw
  change 4 * m ≤ |k i w| at hw
  have ha := h.start w
  have hb := (h.drift i hi w).trans hd
  rcases le_abs.mp hw with hki | hki
  · exact le_trans (by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]) (le_abs_self _)
  · exact le_trans (by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1]) (neg_le_abs _)

/-- The prior makes a good arm available with the indicated probability on
every visit to a live group. This is the independence input to the proof. -/
theorem informed (h : Walk μ m γ L η k) (hm : 2^20 ≤ m)
    (hL : (L : ℝ) = m^2) (hg : γ ≤ 1 / m^4) (hN : 0 < N)
    {z : ℝ} (fresh : (∑ i ∈ range L, (1 - μ.real (frozen m k i)) *
       (1 - (1 - 1 / (N : ℝ))^N)) ≤ z) :
    59 / 100 * (L : ℝ) < z := by
  have h₀ : 0 < m := by linarith
  have hl : 0 < (L : ℝ) := by rw [hL]; positivity
  have ht : (∑ i ∈ range L, (i : ℝ)) * 2 = (L : ℝ) * (L - 1) := by
    have hp : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by rw [hL]; nlinarith)
    have hz := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two L)
    push_cast [Nat.cast_sub hp] at hz
    exact hz
  have hs := sum_le_sum (s := range L) fun i hi =>
    h.freeze_bound hm hL hg (mem_range.mp hi)
  rw [← sum_div] at hs
  have hs' := (le_div_iff₀ (by positivity)).mp hs
  have hc : (∑ i ∈ range L, μ.real (frozen m k i)) ≤ L / 16 := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  rw [← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at fresh
  have ht' := mul_le_mul (show (15 : ℝ)/16 * L ≤
    (L : ℝ) - ∑ i ∈ range L, μ.real (frozen m k i) by linarith) (availability hN)
      (by norm_num) (by linarith)
  linarith

end HorizonFree
