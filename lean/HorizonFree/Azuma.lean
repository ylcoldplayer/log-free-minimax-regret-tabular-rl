import HorizonFree.Moments
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The appendix Azuma–Hoeffding bound

The one-step estimate combines the exponential chord inequality with
conditional centering. Only the previous partial sum has to be measurable
in the conditioning σ-field. Mathlib supplies the final sub-Gaussian
Chernoff inequality. This proof does not require a standard Borel space.
-/

namespace HorizonFree
noncomputable section

open MeasureTheory Real ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {η : ℕ → Ω → ℝ} {T : ℕ}

private theorem mgf_step {X Y : Ω → ℝ} {c : ℝ≥0} {F : MeasurableSpace Ω}
    (hF : F ≤ mΩ) (past : StronglyMeasurable[F] X)
    (hX : HasSubgaussianMGF X c μ) (hY : MemLp Y 2 μ)
    (bound : ∀ᵐ w ∂μ, |Y w| ≤ 1) (center : μ[Y | F] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun w => X w + Y w) (c + 1) μ := by
  have mean : (∫ w, Y w ∂μ) = 0 := by
    rw [← integral_condExp hF, integral_congr_ae center]
    simp
  have hy := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hY.aemeasurable
    (a := -1) (b := 1) (bound.mono fun w hw => abs_le.mp hw) mean
  have hi := (hX.add hy).integrable_exp_mul
  refine ⟨hi, fun t => ?_⟩
  let A := fun w => exp (t * X w)
  have ha : Integrable A μ := hX.integrable_exp_mul t
  have ham : StronglyMeasurable[F] A := (past.const_mul t).measurable.exp.stronglyMeasurable
  have ha2 : MemLp A 2 μ := by simpa only [ENNReal.coe_ofNat] using hX.memLp_exp_mul t 2
  have hc := ha2.integrable_mul hY
  have hz : (∫ w, (A * Y) w ∂μ) = 0 := by
    rw [← integral_condExp hF, integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left ham hc (hY.integrable (by norm_num))),
      integral_congr_ae (Filter.EventuallyEq.rfl.mul center)]
    simp
  calc
    _ ≤ ∫ w, (A w * exp (t^2 / 2) + (A * Y) w * sinh t) ∂μ := by
      refine integral_mono_ae (hi t) ((ha.mul_const _).add (hc.mul_const _)) ?_
      filter_upwards [bound] with w hw
      change exp (t * (X w + Y w)) ≤ A w * exp (t ^ 2 / 2) + A w * Y w * sinh t
      rw [mul_add, exp_add, mul_assoc (A w), ← mul_add, mul_comm t (Y w)]
      exact mul_le_mul_of_nonneg_left
        ((exp_mul_le_cosh_add_mul_sinh hw t).trans
          (add_le_add_left (cosh_le_exp_half_sq t) _)) (exp_pos _).le
    _ = mgf X μ t * exp (t^2 / 2) := by
      rw [integral_add (ha.mul_const _) (hc.mul_const _), integral_mul_const,
        integral_mul_const, hz, zero_mul, add_zero]
      rfl
    _ ≤ exp (c * t^2 / 2) * exp (t^2 / 2) :=
      mul_le_mul_of_nonneg_right (hX.mgf_le t) (exp_pos _).le
    _ = _ := by rw [← exp_add, NNReal.coe_add, NNReal.coe_one]; congr 1; ring

/-- Sub-Gaussian parameter T for a sum of T bounded martingale differences. -/
theorem Centered.subgaussian (h : Centered μ η T)
    (hb : ∀ i < T, ∀ᵐ w ∂μ, |η i w| ≤ 1) {n : ℕ} (hn : n ≤ T) :
    HasSubgaussianMGF (total η n) n μ := by
  induction n with
  | zero => unfold total; simp
  | succ n ih =>
    obtain ⟨F, hF, past, center⟩ := h.past n hn
    letI : MeasurableSpace Ω := mΩ
    have e : total η (n+1) = fun w => total η n w + η n w := by
      funext w; simp [total, sum_range_succ]
    rw [e, Nat.cast_succ]
    exact mgf_step hF past (ih (by omega)) (h.sqInt n hn) (hb n hn) center

/-- Lower-tail version of the appendix inequality. -/
theorem Centered.azuma (h : Centered μ η T)
    (hb : ∀ i < T, ∀ᵐ w ∂μ, |η i w| ≤ 1) {ε : ℝ} (he : 0 ≤ ε) :
    μ.real {w | total η T w ≤ -ε} ≤ exp (-ε^2 / (2 * T)) := by
  have htail := (h.subgaussian hb le_rfl).neg.measure_ge_le he
  simpa only [Pi.neg_apply, le_neg, NNReal.coe_natCast] using htail


theorem Centered.of_adapted {F : Filtration ℕ mΩ}
    (adapted : ∀ i < T, StronglyMeasurable[F (i+1)] (η i))
    (center : ∀ i < T, μ[η i | F i] =ᵐ[μ] 0)
    (hb : ∀ i < T, ∀ᵐ w ∂μ, |η i w| ≤ 1) :
    Centered μ η T := by
  have hs (i : ℕ) (hi : i < T) : MemLp (η i) 2 μ := by
    apply MemLp.of_bound ((adapted i hi).mono (F.le _)).aestronglyMeasurable 1
    simpa only [Real.norm_eq_abs] using hb i hi
  have h : Centered μ η T := by
    refine ⟨hs, ?_, ?_⟩
    · intro i hi
      have hsq := (memLp_two_iff_integrable_sq (hs i hi).aestronglyMeasurable).mp (hs i hi)
      apply (integral_mono_ae hsq (integrable_const (1 : ℝ)) ?_).trans
      · simp
      filter_upwards [hb i hi] with w hw
      change η i w ^ 2 ≤ 1
      rw [← sq_abs]
      nlinarith [abs_nonneg (η i w)]
    · intro i hi
      refine ⟨F i, F.le i, ?_, center i hi⟩
      unfold total
      refine (Finset.measurable_fun_sum (range i) fun j hj => ?_).stronglyMeasurable
      exact ((adapted j ((mem_range.mp hj).trans hi)).mono (F.mono (mem_range.mp hj))).measurable
  exact h

/-- The usual filtration hypotheses imply the partial-sum hypotheses above.
The paper's increment at step i+1 is indexed by i here. -/
theorem azuma {F : Filtration ℕ mΩ}
    (adapted : ∀ i < T, StronglyMeasurable[F (i+1)] (η i))
    (center : ∀ i < T, μ[η i | F i] =ᵐ[μ] 0)
    (hb : ∀ i < T, ∀ᵐ w ∂μ, |η i w| ≤ 1) {ε : ℝ} (he : 0 ≤ ε) :
    μ.real {w | total η T w ≤ -ε} ≤ exp (-ε^2 / (2 * T)) := by
  exact (Centered.of_adapted adapted center hb).azuma hb he

theorem Centered.three_sqrt (h : Centered μ η T)
    (hb : ∀ i < T, ∀ᵐ w ∂μ, |η i w| ≤ 1) (hT : 0 < T) :
    μ.real {w | total η T w ≤ -(3 * Real.sqrt T)} ≤ exp (-9 / 2) := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  apply (h.azuma hb (by positivity : 0 ≤ 3 * Real.sqrt T)).trans
  rw [mul_pow, Real.sq_sqrt ht.le, Real.exp_le_exp]
  field_simp
  norm_num

theorem azuma_budget : 0.9 < (11 : ℝ) / 12 - exp (-9 / 2) := by
  have h : 60 < exp (9 / 2) := by
    calc
      _ < ((27 : ℝ) / 10) ^ 4 * (1 / 2 + 1) := by norm_num
      _ ≤ exp 1 ^ 4 * exp (1 / 2) := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
        (add_one_le_exp _) (by norm_num) (by positivity)
      _ = _ := by rw [← exp_nat_mul, ← exp_add]; norm_num
  have he : exp (-9 / 2) < 1 / 60 := by
    rw [neg_div, exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  linarith

/-- Simultaneous probability bound using exactly the manuscript's 3√K margin. -/
theorem realized_azuma {r : Ω → ℝ} {t : ℝ} (hT : 0 < T) (h : Centered μ η T)
    (hb : ∀ i < T, ∀ᵐ w ∂μ, |η i w| ≤ 1)
    (hr : Integrable r μ) (room : 3 * Real.sqrt T ≤ t / 50)
    (e : 1.02 * t ≤ ∫ w, r w ∂μ)
    (p : 11 / 12 ≤ μ.real {w | 1.02 * t ≤ r w}) :
    t ≤ (∫ w, r w ∂μ) ∧ t ≤ (∫ w, r w + total η T w ∂μ) ∧
      0.9 ≤ μ.real {w | t ≤ r w ∧ t ≤ r w + total η T w} := by
  have hp : 0 < (T : ℝ) := by exact_mod_cast hT
  have ht : 0 < t := by linarith [Real.sqrt_pos_of_pos hp]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [integral_add hr (h.int le_rfl), h.zero_mean le_rfl]
    linarith
  · let bad := {w | total η T w ≤ -(3 * Real.sqrt T)}
    let both := {w | t ≤ r w ∧ t ≤ r w + total η T w}
    have hs : {w | 1.02 * t ≤ r w} ⊆ both ∪ bad := by
      intro w hw
      change 1.02 * t ≤ r w at hw
      by_cases hbad : w ∈ bad
      · exact Or.inr hbad
      have ha : -(3 * Real.sqrt T) < total η T w := lt_of_not_ge hbad
      exact Or.inl ⟨by linarith, by linarith⟩
    have hu := (p.trans (measureReal_mono hs)).trans (measureReal_union_le both bad)
    have hbad : μ.real bad ≤ exp (-9 / 2) := h.three_sqrt hb hT
    change 0.9 ≤ μ.real both
    linarith [azuma_budget]

end
end HorizonFree
