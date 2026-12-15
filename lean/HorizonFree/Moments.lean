import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! A second-moment proof for both the live score and realized regret.
At each step the past need only contain the preceding partial sum. -/
noncomputable section
namespace HorizonFree
open MeasureTheory Finset
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {η : ℕ → Ω → ℝ} {n T : ℕ}

def total (η : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) := ∑ i ∈ range n, η i w

structure Centered (μ : Measure Ω) (η : ℕ → Ω → ℝ) (T : ℕ) : Prop where
  sqInt : ∀ i < T, MemLp (η i) 2 μ
  moment : ∀ i < T, (∫ w, η i w ^ 2 ∂μ) ≤ 1
  past : ∀ i < T, ∃ F : MeasurableSpace Ω, F ≤ mΩ ∧
    StronglyMeasurable[F] (total η i) ∧ μ[η i | F] =ᵐ[μ] 0

namespace Centered

theorem int (h : Centered μ η T) (hn : n ≤ T) : Integrable (total η n) μ :=
  integrable_finsetSum _ fun i hi => (h.sqInt i ((mem_range.mp hi).trans_le hn)).integrable
    (by norm_num)

theorem zero_mean (h : Centered μ η T) (hn : n ≤ T) : (∫ w, total η n w ∂μ) = 0 := by
  unfold total
  rw [integral_finsetSum _ fun i hi =>
    (h.sqInt i ((mem_range.mp hi).trans_le hn)).integrable (by norm_num)]
  apply sum_eq_zero
  intro i hi
  obtain ⟨F, hF, _, hzero⟩ := h.past i ((mem_range.mp hi).trans_le hn)
  rw [← integral_condExp hF, integral_congr_ae hzero]
  simp

theorem second (h : Centered μ η T) (hn : n ≤ T) :
    Integrable (fun w => total η n w ^ 2) μ ∧
    (∫ w, total η n w ^ 2 ∂μ) = ∑ i ∈ range n, ∫ w, η i w ^ 2 ∂μ := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨his, hes⟩ := ih (by omega)
    obtain ⟨F, hF, hpast, hzero⟩ := h.past n hn
    letI : MeasurableSpace Ω := mΩ
    have hη := h.sqInt n hn
    have hη₂ := (memLp_two_iff_integrable_sq hη.aestronglyMeasurable).mp hη
    have hm := (memLp_two_iff_integrable_sq
      (h.int (by omega : n ≤ T)).aestronglyMeasurable).mpr his
    have hc := hm.integrable_mul hη
    have hz : (∫ w, (total η n * η n) w ∂μ) = 0 := by
      rw [← integral_condExp hF, integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left hpast hc (hη.integrable (by norm_num))),
        integral_congr_ae (Filter.EventuallyEq.rfl.mul hzero)]
      simp
    have he : (fun w => total η (n+1) w ^ 2) = fun w =>
        total η n w ^ 2 + 2 * (total η n * η n) w + η n w ^ 2 := by
      funext w
      simp only [total, sum_range_succ, Pi.mul_apply]
      ring
    rw [he]
    refine ⟨(his.add (hc.const_mul 2)).add hη₂, ?_⟩
    have hi : Integrable (fun w => total η n w ^ 2 + 2 * (total η n * η n) w) μ := his.add (hc.const_mul 2)
    rw [integral_add hi hη₂, integral_add his (hc.const_mul 2),
        integral_const_mul, hz, hes, sum_range_succ]
    ring

theorem tail (h : Centered μ η T) (hn : n ≤ T) {a : ℝ} (ha : 0 < a)
    {E : Set Ω} (he : ∀ w ∈ E, a ≤ |total η n w|) :
    μ.real E ≤ n / a ^ 2 := by
  obtain ⟨hi, hs⟩ := h.second hn
  have hmono : μ.real E ≤ μ.real {w | a ^ 2 ≤ total η n w ^ 2} := by
    refine measureReal_mono ?_
    intro w hw
    show a ^ 2 ≤ total η n w ^ 2
    rw [← sq_abs (total η n w)]
    exact pow_le_pow_left₀ ha.le (he w hw) 2
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    (fun w => sq_nonneg (total η n w))) hi _).trans ?_
  rw [hs]
  simpa using sum_le_sum (s := range n) (fun i hi =>
    h.moment i ((mem_range.mp hi).trans_le hn))

end Centered
end HorizonFree
