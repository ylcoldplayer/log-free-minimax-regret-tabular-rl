import HorizonFree.Parameters
import HorizonFree.Moments

/-!
# Quantifiers in the log-free separation

One exponent suffices for every choice of the state count, action count and
risk level. After those are fixed, the threshold on the episode count can
absorb any finite additive term and any prescribed burn-in period.
-/

namespace HorizonFree.Separation

open MeasureTheory

/-- The context count can be chosen before the number of actions. -/
theorem coefficient (C : ℝ) :
    ∃ u : ℕ, 20 ≤ u ∧ C < κ * Real.sqrt (Real.log ((2 : ℝ)^u)) := by
  have hk : 0 < κ := by unfold κ; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨u, hu⟩ := exists_nat_gt (max 20 ((|C| / κ)^2 / Real.log 2))
  obtain ⟨hu₁, hu₂⟩ := max_lt_iff.mp hu
  refine ⟨u, by exact_mod_cast hu₁.le, (le_abs_self C).trans_lt ?_⟩
  rw [mul_comm, ← div_lt_iff₀ hk, Real.log_pow]
  have h := (div_lt_iff₀ hl).mp hu₂
  exact (Real.lt_sqrt (by positivity)).mpr h

/-- Once the coefficient beats C, an arbitrary additive term is eventually
dominated even when a separate burn-in threshold is imposed. -/
theorem absorbs {C m S A τ : ℝ} (hm : 2^20 ≤ m)
    (gap : C < κ * Real.sqrt (Real.log m)) (hS : 0 < S) (hA : 0 < A) (hτ : 0 < τ)
    (c burn : ℝ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      burn < (K : ℝ) ∧ C * Real.sqrt (S * A * K / τ) + c < target m S A K τ := by
  let d := κ * Real.sqrt (Real.log m) - C
  have hd : 0 < d := sub_pos.mpr gap
  have hl : 0 < Real.log m := by linarith [log_large hm]
  obtain ⟨K₀, h₀⟩ := exists_nat_gt (max burn ((|c| / d)^2 * τ / (S * A)))
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨hb, hk⟩ := max_lt_iff.mp (h₀.trans_le (Nat.cast_le.mpr hK))
  have h₁ : (|c| / d)^2 < S * A * K / τ := by
    rw [lt_div_iff₀ hτ, mul_comm (S * A)]
    exact (div_lt_iff₀ (by positivity)).mp hk
  have h₂ : |c| < Real.sqrt (S * A * K / τ) * d :=
    (div_lt_iff₀ hd).mp ((Real.lt_sqrt (by positivity)).mpr h₁)
  have he : target m S A K τ =
      κ * Real.sqrt (Real.log m) * Real.sqrt (S * A * K / τ) := by
    unfold target
    rw [mul_assoc κ, ← Real.sqrt_mul hl.le]
    congr 2
    ring
  refine ⟨hb, ?_⟩
  rw [he]
  unfold d at h₂
  linarith [le_abs_self c]

/-- m is uniform in the choices below. The mean setting takes τ = 1.
In the CVaR setting S denotes the state count including the extra state. -/
theorem separation (C : ℝ) :
    ∃ m u : ℕ, m = 2^u ∧ 2^20 ≤ m ∧ C < κ * Real.sqrt (Real.log m) ∧
      ∀ (S A : ℕ) (τ : ℝ), 0 < S → 2 ≤ A → 0 < τ →
        ∀ c burn : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          burn < (K : ℝ) ∧
          C * Real.sqrt ((S : ℝ) * A * K / τ) + c < target m S A K τ := by
  obtain ⟨u, hu, hgap⟩ := coefficient C
  have hm : 2^20 ≤ (2 : ℕ)^u := Nat.pow_le_pow_right (by decide) hu
  have h : C < κ * Real.sqrt (Real.log (((2 : ℕ)^u : ℕ) : ℝ)) := by simpa using hgap
  refine ⟨2^u, u, rfl, hm, h, ?_⟩
  intro S A τ hS hA hτ
  exact absorbs (by exact_mod_cast hm) h (Nat.cast_pos.mpr hS)
    (Nat.cast_pos.mpr (by omega)) hτ

/-- A single strict separation rules out the claimed confidence guarantee,
including equality at the lower-bound threshold. -/
theorem confidence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R : Ω → ℝ} {b t δ : ℝ}
    (hR : AEMeasurable R μ) (hbt : b < t) (hp : 0.9 ≤ μ.real {w | t ≤ R w})
    (hδ : δ < 0.9) :
    μ.real {w | R w ≤ b} ≤ 0.1 ∧ μ.real {w | R w ≤ b} < 1 - δ := by
  have hm : NullMeasurableSet {w | t ≤ R w} μ :=
    hR.nullMeasurable (measurableSet_Ici (a := t))
  have hsub : {w | R w ≤ b} ⊆ {w | t ≤ R w}ᶜ :=
    fun _ hw hbad => (not_lt.mpr hbad) (lt_of_le_of_lt hw hbt)
  have h := measureReal_mono (μ := μ) hsub
  rw [measureReal_compl₀ hm, probReal_univ] at h
  constructor <;> linarith

end HorizonFree.Separation
