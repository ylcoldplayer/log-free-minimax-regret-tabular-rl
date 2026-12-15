import HorizonFree.CVaR
import HorizonFree.Moments
import HorizonFree.Parameters

/-! Selection of a *single* labeling, for arbitrary probability spaces of
learner histories. No independence between the chosen policies is assumed. -/
noncomputable section
namespace HorizonFree
open MeasureTheory Finset

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Law I}
  {μ : I → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {X R : I → Ω → ℝ} {Z : I → ℝ} {m L K γ : ℝ}

/-- Here Z is the comparator's expected count in one episode and X is
the sum of the K selected policies' *fresh* expected counts, before division
by K L. R is policy regret. -/
structure Comparison (P : Law I) (μ : I → Measure Ω) (m L K γ : ℝ)
    (Z : I → ℝ) (X R : I → Ω → ℝ) : Prop where
  nonneg : ∀ i w, 0 ≤ X i w
  integrable : ∀ i, Integrable (X i) (μ i)
  regretInt : ∀ i, Integrable (R i) (μ i)
  gap : ∀ i w, γ / (32 * m) * (K * Z i - X i w) ≤ R i w
  comparator : 59 / 100 * L < P.mean Z
  learner : P.mean (fun i => ∫ w, X i w ∂μ i) < 6 / 1000 * K * L

theorem Comparison.fixed (h : Comparison P μ m L K γ Z X R)
    (hm : 0 < m) (hL : 0 < L) (hK : 0 < K) (hg : 0 < γ) :
    ∃ i, 1.02 * (K * L * γ / (64 * m)) ≤ (∫ w, R i w ∂μ i) ∧
      11 / 12 ≤ (μ i).real {w | 1.02 * (K * L * γ / (64 * m)) ≤ R i w} := by
  let b (i : I) := ∫ w, X i w ∂μ i
  have hex : ∃ i, 0.51 * K * L < K * Z i - 12 * b i := by
    by_contra! hn
    have hc := P.mono hn
    rw [P.const] at hc
    have ht : P.mean (fun i => K * Z i - 12 * b i) =
        K * P.mean Z - 12 * P.mean b := by
      simp only [Law.mean, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [ht] at hc
    have hb : P.mean b < 6 / 1000 * K * L := h.learner
    linarith only [hc, hb, mul_lt_mul_of_pos_left h.comparator hK, mul_pos hK hL]
  obtain ⟨i, hi⟩ := hex
  have hb : 0 ≤ b i := integral_nonneg (h.nonneg i)
  let a := K * Z i - 0.51 * K * L
  have ha : 0 < a := by unfold a; linarith
  have hg' : 0 < γ / (32 * m) := by positivity
  have he : 1.02 * (K * L * γ / (64 * m)) = γ / (32 * m) * (0.51 * K * L) := by ring
  refine ⟨i, ?_, ?_⟩
  · have hind : Integrable (fun w => K * Z i - X i w) (μ i) :=
      (integrable_const _).sub (h.integrable i)
    have hmean := integral_mono (hind.const_mul (γ / (32 * m))) (h.regretInt i) (h.gap i)
    rw [integral_const_mul, integral_sub (integrable_const _) (h.integrable i),
      integral_const, probReal_univ, one_smul] at hmean
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_left (show 0.51 * K * L ≤ K * Z i - b i by
      linarith) hg'.le) hmean
  · let bad := {w | a ≤ X i w}
    have hmark : a * (μ i).real bad ≤ b i :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (h.nonneg i))
        (h.integrable i) a
    have hbad : (μ i).real bad ≤ 1 / 12 := by
      apply le_of_mul_le_mul_left _ ha
      unfold a at *
      linarith
    have hgood : 11 / 12 ≤ (μ i).real badᶜ := by
      have hmeas : NullMeasurableSet bad (μ i) :=
        (h.integrable i).aemeasurable.nullMeasurable (measurableSet_Ici (a := a))
      rw [measureReal_compl₀ hmeas, probReal_univ]
      linarith
    apply hgood.trans
    refine measureReal_mono ?_
    intro w hw
    have hw' : X i w < K * Z i - 0.51 * K * L := lt_of_not_ge hw
    show 1.02 * (K * L * γ / (64 * m)) ≤ R i w
    rw [he]
    exact (mul_le_mul_of_nonneg_left (by linarith) hg'.le).trans (h.gap i w)

/-- Chebyshev is enough here because the state space is so large. This
checks the simultaneous probability conclusion without assuming Azuma. -/
theorem realized {ν : Measure Ω} [IsProbabilityMeasure ν] {T : ℕ} {η : ℕ → Ω → ℝ}
    {r : Ω → ℝ} {t : ℝ} (hT : 0 < T) (h : Centered ν η T)
    (hr : Integrable r ν) (room : 10 * Real.sqrt T ≤ t / 50)
    (e : 1.02 * t ≤ ∫ w, r w ∂ν)
    (p : 11 / 12 ≤ ν.real {w | 1.02 * t ≤ r w}) :
    t ≤ (∫ w, r w ∂ν) ∧ t ≤ (∫ w, r w + total η T w ∂ν) ∧
      0.9 ≤ ν.real {w | t ≤ r w ∧ t ≤ r w + total η T w} := by
  have hp : 0 < (T : ℝ) := by exact_mod_cast hT
  have ht : 0 < t := by linarith [Real.sqrt_pos_of_pos hp]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [integral_add hr (h.int le_rfl), h.zero_mean le_rfl]
    linarith
  · let bad := {w | 10 * Real.sqrt T ≤ |total η T w|}
    have hb : ν.real bad ≤ 1 / 100 := by
      apply (h.tail (n := T) le_rfl (a := 10 * Real.sqrt T) (by positivity)
        (E := bad) (fun _ hw => hw)).trans
      rw [mul_pow, Real.sq_sqrt hp.le]
      field_simp
      norm_num
    let both := {w | t ≤ r w ∧ t ≤ r w + total η T w}
    have hs : {w | 1.02 * t ≤ r w} ⊆ both ∪ bad := by
      intro w hw
      change 1.02 * t ≤ r w at hw
      by_cases hbad : w ∈ bad
      · exact Or.inr hbad
      have ha : |total η T w| < 10 * Real.sqrt T := lt_of_not_ge hbad
      exact Or.inl ⟨by linarith, by linarith [(abs_lt.mp ha).1]⟩
    have hu := (p.trans (measureReal_mono hs)).trans (measureReal_union_le both bad)
    change 0.9 ≤ ν.real both
    linarith

end HorizonFree
