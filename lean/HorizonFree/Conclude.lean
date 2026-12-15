import HorizonFree.Seed

/-!
# A simultaneous regret event for one selected instance

For each private seed the interaction law supplies the first two moments
of the difference between realized and policy regret. The instance is
selected using the seed average. Markov's inequality therefore applies
to the joint experiment without requiring a good instance for each seed.
-/

noncomputable section
namespace HorizonFree.Run
open MeasureTheory
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {U Y : Type} [Fintype Y]

omit [Fintype Y] in
private theorem total_nonneg (L : Learner Y U) (x : U → Y → ℝ)
    (hx : ∀ u y, 0 ≤ x u y) (K : ℕ) (h : List Y) (y : Plays Y K) :
    0 ≤ total L x K h y := by
  induction K generalizing h with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (hx _ _) (ih _ _)

omit [Fintype Y] in
private theorem total_lower (L : Learner Y U) (x r : U → Y → ℝ) (d : ℝ)
    (hr : ∀ u y, d - x u y ≤ r u y) (K : ℕ) (h : List Y) (y : Plays Y K) :
    (K : ℝ) * d - total L x K h y ≤ total L r K h y := by
  induction K generalizing h with
  | zero => simp [total]
  | succ k ih =>
    rw [total, total, Nat.cast_succ]
    linarith [hr (L h) (y 0), ih (y 0 :: h) (Fin.tail y)]

omit [Fintype Y] in
private theorem total_sub (L : Learner Y U) (g r : U → Y → ℝ) (K : ℕ)
    (h : List Y) (y : Plays Y K) :
    total L (fun u z => g u z - r u z) K h y = total L g K h y - total L r K h y := by
  induction K generalizing h with
  | zero => simp [total]
  | succ k ih => rw [total, total, total, ih]; ring

/-- A failed joint event is paid for either by the nonnegative count or
by a squared deviation of at least 100 K. -/
private theorem pointwise {X R G b a K : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hx : 0 ≤ X) (hr : a + 1.02*b - X ≤ R)
    (hroom : 10 * Real.sqrt K ≤ b / 50) :
    1 ≤ (if b ≤ R ∧ b ≤ G then (1:ℝ) else 0) +
      (1/a)*X + (1/(100*K)) * (G-R)^2 := by
  have hx' : 0 ≤ (1/a) * X := by positivity
  have hq : 0 ≤ (1/(100*K)) * (G-R)^2 := by positivity
  split
  next => linarith
  next hf =>
    by_cases h : a ≤ X
    · have h₁ : 1 ≤ (1/a) * X := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
        simpa using h
      linarith
    · have hR : b + 10 * Real.sqrt K ≤ R := by linarith
      have hG : G < b := lt_of_not_ge fun hG => hf ⟨by linarith [Real.sqrt_nonneg K],hG⟩
      have hd : 10 * Real.sqrt K ≤ R - G := by linarith
      have hs := pow_le_pow_left₀ (by positivity) hd 2
      rw [mul_pow, Real.sq_sqrt hK.le] at hs
      have h₁ : 1 ≤ (1/(100*K)) * (G-R)^2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      linarith

/-- Per-seed inequality. Centering holds for each chosen policy, so the
conditional seed law also has identical mean regrets. -/
private theorem seed_bounds (p : U → Law Y) (L : Learner Y U) (K : ℕ)
    (x r g : U → Y → ℝ) (d b : ℝ)
    (hx0 : ∀ u y, 0 ≤ x u y) (hrx : ∀ u y, d - x u y ≤ r u y)
    (hc : ∀ u, (p u).mean (fun y => g u y - r u y) = 0)
    (hb : ∀ u y, |g u y - r u y| ≤ 1) (hK : 0 < K)
    (hroom : 10 * Real.sqrt K ≤ b / 50) (ha : 0 < (K:ℝ) * d - 1.02*b) :
    let P := law p L K []
    let X := total L x K []
    let R := total L r K []
    let G := total L g K []
    (K:ℝ) * d - P.mean X ≤ P.mean R ∧ P.mean G = P.mean R ∧
    99 / 100 ≤ P.mean (fun y => if b ≤ R y ∧ b ≤ G y then 1 else 0) +
      (1 / ((K:ℝ)*d - 1.02*b)) * P.mean X := by
  intro P X R G
  have hn := noise p L (fun u y => g u y - r u y) hc hb K []
  have hd : total L (fun u y => g u y - r u y) K [] = fun y => G y - R y :=
    funext (total_sub L g r K [])
  rw [hd, Law.minus] at hn
  refine ⟨?_, sub_eq_zero.mp hn.1, ?_⟩
  · have h := P.mono (total_lower L x r d hrx K [])
    rw [Law.minus, Law.const] at h
    exact h
  · have hk' : 0 < (K:ℝ) := by exact_mod_cast hK
    have hj := P.mono (fun y => pointwise (G := G y) (R := R y) hk' ha
      (total_nonneg L x hx0 K [] y)
      (by change (K:ℝ)*d - 1.02*b + 1.02*b - X y ≤ R y
          rw [sub_add_cancel]
          exact total_lower L x r d hrx K [] y) hroom)
    rw [Law.const, Law.plus, Law.plus, Law.factor, Law.factor] at hj
    have hs : 1 / (100*(K:ℝ)) * P.mean (fun y => (G y - R y)^2) ≤ 1 / 100 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith only [show P.mean (fun y => (G y - R y)^2) ≤ K from hn.2]
    change 1 ≤ P.mean (fun y => if b ≤ R y ∧ b ≤ G y then 1 else 0) +
      (1 / ((K:ℝ)*d - 1.02*b)) * P.mean X +
      1 / (100*(K:ℝ)) * P.mean (fun y => (G y - R y)^2) at hj
    linarith only [hs,hj]

/-- The two expected regrets and the simultaneous success probability
on the very same selected instance, after mixing over the seed. -/
theorem conclude (ν : Measure Ω) [IsProbabilityMeasure ν] (p : U → Law Y)
    (L : Ω → Learner Y U) (K : ℕ) (x r g : U → Y → ℝ) (d b : ℝ)
    (hp : ∀ h y, Measurable fun ω => (p (L ω h)).p y)
    (hx : ∀ h y, Measurable fun ω => x (L ω h) y)
    (hr : ∀ h y, Measurable fun ω => r (L ω h) y)
    (hg : ∀ h y, Measurable fun ω => g (L ω h) y)
    (hxb : ∀ u y, |x u y| ≤ 1) (hrb : ∀ u y, |r u y| ≤ 1)
    (hgb : ∀ u y, |g u y| ≤ 1)
    (hx0 : ∀ u y, 0 ≤ x u y) (hrx : ∀ u y, d - x u y ≤ r u y)
    (hc : ∀ u, (p u).mean (fun y => g u y - r u y) = 0)
    (hb : ∀ u y, |g u y - r u y| ≤ 1) (hK : 0 < K)
    (hroom : 10 * Real.sqrt K ≤ b / 50)
    (hselect : 1.02 * b + 12 * avg ν p L K (fun ω => total (L ω) x K []) < K * d) :
    b ≤ avg ν p L K (fun ω => total (L ω) r K []) ∧
    b ≤ avg ν p L K (fun ω => total (L ω) g K []) ∧
    0.9 ≤ chance ν p L K (fun ω y =>
      b ≤ total (L ω) r K [] y ∧ b ≤ total (L ω) g K [] y) := by
  let P := fun ω => law p (L ω) K []
  let M (v : U → Y → ℝ) (ω : Ω) := (P ω).mean (total (L ω) v K [])
  let S (ω : Ω) := (P ω).mean (fun y =>
    if b ≤ total (L ω) r K [] y ∧ b ≤ total (L ω) g K [] y then 1 else 0)
  let a := (K:ℝ)*d - 1.02*b
  have hiX : Integrable (M x) ν := integrable_total ν p L K x hp hx hxb
  have hiR : Integrable (M r) ν := integrable_total ν p L K r hp hr hrb
  have hiG : Integrable (M g) ν := integrable_total ν p L K g hp hg hgb
  have hiS : Integrable S ν := integrable_success ν p L K r g b hp hr hg
  change 1.02 * b + 12 * (∫ ω, M x ω ∂ν) < K * d at hselect
  have hnx : 0 ≤ ∫ ω, M x ω ∂ν := by
    apply integral_nonneg
    intro ω
    exact ((P ω).const 0).symm.le.trans ((P ω).mono (total_nonneg (L ω) x hx0 K []))
  have ha : 0 < a := by unfold a; linarith
  have hs (ω : Ω) := seed_bounds p (L ω) K x r g d b hx0 hrx hc hb hK hroom ha
  have h₁ : b ≤ ∫ ω, M r ω ∂ν := by
    have he := integral_mono ((integrable_const ((K:ℝ)*d)).sub hiX) hiR (fun ω => (hs ω).1)
    simp only [Pi.sub_apply] at he
    rw [integral_sub (integrable_const _) hiX, integral_const, probReal_univ, one_smul] at he
    linarith only [he, hselect, hnx, hroom, Real.sqrt_nonneg (K:ℝ)]
  refine ⟨h₁, h₁.trans (integral_mono hiR hiG (fun ω => (hs ω).2.1.symm.le)), ?_⟩
  have h₂ := integral_mono (integrable_const ((99:ℝ)/100))
    (hiS.add (hiX.const_mul (1/a))) (fun ω => (hs ω).2.2)
  simp only [Pi.add_apply] at h₂
  rw [integral_const, probReal_univ, one_smul, integral_add hiS (hiX.const_mul _),
    integral_const_mul] at h₂
  have hx' : (1/a) * (∫ ω, M x ω ∂ν) ≤ 1/12 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ ha]
    unfold a
    linarith only [hselect]
  have heq : chance ν p L K (fun ω y =>
      b ≤ total (L ω) r K [] y ∧ b ≤ total (L ω) g K [] y) = ∫ ω, S ω ∂ν := by
    unfold chance avg
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ω
    apply congrArg (P ω).mean
    funext y
    dsimp only
    congr 1
  rw [heq]
  linarith only [h₂,hx']

end HorizonFree.Run
end
