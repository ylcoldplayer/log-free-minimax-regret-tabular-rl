import HorizonFree.Credit

/-! The learner sees all previous episodes, last first. Its private seed
will range over an arbitrary probability space. The action distributions
in the policy are sampled by the episode kernel, not by fixing the seed. -/
noncomputable section
namespace HorizonFree.Run
open Finset
variable {U Y : Type} [Fintype Y]

abbrev Learner (Y U : Type) := List Y → U
abbrev Plays (Y : Type) (k : ℕ) := Fin k → Y

def weight (p : U → Law Y) (L : Learner Y U) :
    (k : ℕ) → List Y → Plays Y k → ℝ
  | 0, _, _ => 1
  | k+1, h, y => (p (L h)).p (y 0) * weight p L k (y 0 :: h) (Fin.tail y)

def total (L : Learner Y U) (g : U → Y → ℝ) :
    (k : ℕ) → List Y → Plays Y k → ℝ
  | 0, _, _ => 0
  | k+1, h, y => g (L h) (y 0) + total L g k (y 0 :: h) (Fin.tail y)

variable (p : U → Law Y) (L : Learner Y U)

theorem sum_plays {k : ℕ} (g : Plays Y (k+1) → ℝ) :
    ∑ y, g y = ∑ a, ∑ y : Plays Y k, g (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ => Y)).sum_comp g, Fintype.sum_prod_type]
  rfl

def law (k : ℕ) (h : List Y) : Law (Plays Y k) where
  p := weight p L k h
  nn := by
    intro y
    induction k generalizing h with
    | zero => exact zero_le_one
    | succ k ih => rw [weight]; exact mul_nonneg (Law.nn _ _) (ih _ _)
  norm := by
    induction k generalizing h with
    | zero => simp [weight, Plays]
    | succ k ih =>
      rw [sum_plays]
      simp only [weight, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih, mul_one, Law.norm]

theorem mean_step {k : ℕ} (h : List Y) (f : Plays Y (k+1) → ℝ) :
    (law p L (k+1) h).mean f =
      (p (L h)).mean fun a => (law p L k (a::h)).mean fun y => f (Fin.cons a y) := by
  unfold Law.mean
  rw [sum_plays]
  simp only [law, weight, Fin.cons_zero, Fin.tail_cons, mul_assoc, mul_sum]

omit [Fintype Y] in
theorem total_step {k : ℕ} (g : U → Y → ℝ) (h : List Y) (a : Y) (y : Plays Y k) :
    total L g (k+1) h (Fin.cons a y) = g (L h) a + total L g k (a::h) y := by
  simp only [total, Fin.cons_zero, Fin.tail_cons]

end HorizonFree.Run
