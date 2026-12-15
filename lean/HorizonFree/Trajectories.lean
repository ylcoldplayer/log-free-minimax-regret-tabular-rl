import HorizonFree.NoReturn

/-! Finite trajectory laws under arbitrary randomized history-dependent
policies. Rewards are deterministic functions of state and action, so the
reverse list of past pairs contains the full observed history. The final
successor is integrated out when taking the return expectation. -/
noncomputable section
namespace HorizonFree.Kernel
open Finset

abbrev History (X : Type) (A : ℕ) := List (X × Fin A)
abbrev Plan (X : Type) (A : ℕ) := History X A → X → Law (Fin A)
abbrev Path (X : Type) (A n : ℕ) := Fin n → Fin A × X

variable {X : Type} [Fintype X] {A n : ℕ}
    (z : X) (f : X → Fin A → Move X) (π : Plan X A)

def weight : (n : ℕ) → History X A → X → Path X A n → ℝ
  | 0, _, _, _ => 1
  | n+1, h, s, y =>
    (π h s).p (y 0).1 * ((nextLaw z (f s (y 0).1)).p (y 0).2 *
      weight n ((s,(y 0).1)::h) (y 0).2 (Fin.tail y))

def rewards : (n : ℕ) → X → Path X A n → List ℝ
  | 0, _, _ => []
  | n+1, s, y => reward (f s (y 0).1) :: rewards n (y 0).2 (Fin.tail y)

theorem path_sum (g : Path X A (n+1) → ℝ) :
    ∑ x, g x = ∑ a, ∑ s, ∑ y : Path X A n, g (Fin.cons (a,s) y) := by
  rw [← (Fin.consEquiv (fun _ => Fin A × X)).sum_comp g, Fintype.sum_prod_type,
    Fintype.sum_prod_type_right]
  exact sum_comm

theorem weight_nn (h : History X A) (s : X) (y : Path X A n) :
    0 ≤ weight z f π n h s y := by
  induction n generalizing h s with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [weight]
    exact mul_nonneg ((π h s).nn _) (mul_nonneg ((nextLaw z _).nn _) (ih _ _ _))

theorem weight_norm (n : ℕ) (h : History X A) (s : X) :
    (∑ y, weight z f π n h s y) = 1 := by
  induction n generalizing h s with
  | zero => simp [weight, Path]
  | succ n ih =>
    rw [path_sum]
    simp only [weight, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih, Law.norm, mul_one]

def law (n : ℕ) (h : History X A) (s : X) : Law (Path X A n) where
  p := weight z f π n h s
  nn := weight_nn z f π h s
  norm := weight_norm z f π n h s

theorem supported {h : History X A} {s : X} {y : Path X A n}
    (hp : 0 < (law z f π n h s).p y) : Trace z f s (rewards f n s y) := by
  induction n generalizing h s with
  | zero => exact Trace.done _
  | succ n ih =>
    change 0 < weight _ _ _ _ _ _ _ at hp
    rw [weight] at hp
    have htail := pos_of_mul_pos_right hp ((π h s).nn _)
    rw [rewards]
    exact Trace.step _ (pos_of_mul_pos_left htail (weight_nn z f π _ _ _))
      (ih (pos_of_mul_pos_right htail ((nextLaw z _).nn _)))

def evaluate (n : ℕ) (h : History X A) (s : X) (test : ℝ → ℝ) :=
  (law z f π n h s).mean fun y => test (rewards f n s y).sum

theorem evaluate_step (h : History X A) (s : X) (test : ℝ → ℝ) :
    evaluate z f π (n+1) h s test =
      (π h s).mean (fun a => (nextLaw z (f s a)).mean (fun t =>
        evaluate z f π n ((s,a)::h) t (fun x => test (reward (f s a) + x)))) := by
  unfold evaluate Law.mean
  rw [path_sum]
  simp only [law, weight, rewards, Fin.cons_zero, Fin.tail_cons, List.sum_cons,
    mul_assoc, mul_sum]

theorem mean_support {Y : Type} [Fintype Y] (p : Law Y) {u v : Y → ℝ}
    (h : ∀ x, 0 < p.p x → u x = v x) : p.mean u = p.mean v := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul, zero_mul]
  · rw [h x h₀]

/-- A bounded representative on all paths. It changes nothing on the support
of either kernel when started at the initial state. -/
def clipped (n : ℕ) (s : X) (y : Path X A n) := max 0 (min 1 (rewards f n s y).sum)

theorem clipped_unit (s : X) (y : Path X A n) : clipped f n s y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem eval_clipped {s : X} {h : History X A} (test : ℝ → ℝ)
    (bound : ∀ rs, Trace z f s rs → 0 ≤ rs.sum ∧ rs.sum ≤ 1) :
    (law z f π n h s).mean (fun y => test (clipped f n s y)) = evaluate z f π n h s test := by
  apply mean_support
  intro y hy
  obtain ⟨hl, hu⟩ := bound _ (supported z f π hy)
  rw [clipped, min_eq_right hu, max_eq_right hl]

end HorizonFree.Kernel
