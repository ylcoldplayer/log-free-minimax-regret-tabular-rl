import HorizonFree.Interaction
import HorizonFree.Moments

/-!
# Noise and measurability for the interactive trajectory law

The learner can condition each choice on all previous observations. Centering
is imposed separately for each selected policy, which suffices to cancel the
cross term when the first step is removed.
-/

namespace HorizonFree.Run
noncomputable section

variable {U Y : Type} [Fintype Y]

theorem noise (p : U → Law Y) (L : Learner Y U) (g : U → Y → ℝ)
    (hc : ∀ u, (p u).mean (g u) = 0) (hb : ∀ u y, |g u y| ≤ 1)
    (k : ℕ) (h : List Y) :
    (law p L k h).mean (total L g k h) = 0 ∧
      (law p L k h).mean (fun y => total L g k h y ^ 2) ≤ k := by
  induction k generalizing h with
  | zero =>
    have he : total L g 0 h = fun _ => 0 := by funext y; rfl
    simp [he]
  | succ k ih =>
    have he (a : Y) :
        (law p L k (a :: h)).mean (fun y => total L g (k+1) h (Fin.cons a y)) = g (L h) a := by
      simp only [total_step, Law.plus, Law.const, (ih (a::h)).1, add_zero]
    have hsq (a : Y) :
        (law p L k (a :: h)).mean (fun y => total L g (k+1) h (Fin.cons a y) ^ 2) ≤
          (k : ℝ) + 1 := by
      have e (y : Plays Y k) : total L g (k+1) h (Fin.cons a y) ^ 2 =
          g (L h) a ^ 2 + 2 * g (L h) a * total L g k (a::h) y +
            total L g k (a::h) y ^ 2 := by rw [total_step]; ring
      have ha : g (L h) a ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hb (L h) a, abs_nonneg (g (L h) a)]
      simp only [e, Law.plus, Law.const, Law.factor, (ih (a::h)).1, mul_zero, add_zero]
      linarith [(ih (a::h)).2]
    constructor
    · rw [mean_step]
      simp only [he, hc]
    · rw [mean_step, Nat.cast_succ]
      exact ((p (L h)).mono hsq).trans ((p (L h)).const _).le

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype Y] in
theorem meas_total (L : Ω → Learner Y U) (g : U → Y → ℝ)
    (hm : ∀ h y, Measurable fun ω => g (L ω h) y)
    (k : ℕ) (h : List Y) (y : Plays Y k) :
    Measurable fun ω => total (L ω) g k h y := by
  induction k generalizing h with
  | zero => exact measurable_const
  | succ k ih => exact (hm h (y 0)).add (ih (y 0 :: h) (Fin.tail y))

theorem meas_weight (p : U → Law Y) (L : Ω → Learner Y U)
    (hm : ∀ h y, Measurable fun ω => (p (L ω h)).p y)
    (k : ℕ) (h : List Y) (y : Plays Y k) :
    Measurable fun ω => weight p (L ω) k h y := by
  induction k generalizing h with
  | zero => exact measurable_const
  | succ k ih => exact (hm h (y 0)).mul (ih (y 0 :: h) (Fin.tail y))

end
end HorizonFree.Run
