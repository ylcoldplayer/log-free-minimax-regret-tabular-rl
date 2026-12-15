import HorizonFree.Blocks

/-! Bellman equations for finite histories and optimal action choices. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

theorem mean_point {X : Type} [Fintype X] (x : X) (f : X → ℝ) :
    (point x).mean f = f x := by simp [Law.mean, point]

theorem mean_push {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (f : X → Y) (g : Y → ℝ) :
    (push p f).mean g = p.mean (fun x => g (f x)) := by
  simp only [Law.mean, push, sum_mul, mul_assoc]
  rw [sum_comm]
  simp [point]

theorem mean_uniform {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (uniform X).mean f = Information.avg f := by
  simp only [Law.mean, uniform, Information.avg, ← mul_sum]
  ring

theorem mean_exchange {X : Type} [Fintype X] (p : Law X) (w : J → ℝ) (g : J → X → ℝ) :
    (∑ j, w j * p.mean (g j)) = p.mean fun x => ∑ j, w j * g j x := by
  simp only [Law.mean, mul_sum, mul_left_comm (p.p _)]
  rw [sum_comm]

theorem mean_choice {X : Type} [Fintype X] (p : Law X) (f : X → ℝ) :
    ∃ x, p.mean f ≤ f x := by
  haveI : Nonempty X := by
    by_contra! h
    have hn := p.norm
    simp at hn
  obtain ⟨x, _, hx⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x, (p.mono (Y := fun _ => f x) (fun i => hx i (mem_univ _))).trans_eq (p.const _)⟩

theorem V_zero (e : Setup m u A) (π : Agent m u A) (h : Hist m u A) (s : State m u) :
    V e π 0 h s = 0 := by simp [V,evaluate,rewards]

def QV (e : Setup m u A) (π : Agent m u A) (T : ℕ) (h : Hist m u A) (s : State m u) (a : Fin A) :=
  (if 0 < T then reward (step e s a) else 0) +
    (nextLaw sink (step e s a)).mean (V e π (T-1) ((s,a)::h))

theorem V_step (e : Setup m u A) (π : Agent m u A) (T : ℕ)
    (h : Hist m u A) (s : State m u) :
    V e π T h s = (π h s).mean (QV e π T h s) := by
  cases T with
  | zero =>
    rw [V_zero]
    have hz (h : Hist m u A) : V e π 0 h = (fun _ => 0) := funext (V_zero e π h)
    have he : QV e π 0 h s = (fun _ => 0) := by funext a; simp [QV,hz]
    rw [he,Law.const]
  | succ T =>
    unfold V
    rw [evaluate_step]
    refine congrArg _ (funext fun a => ?_)
    simp only [QV, Nat.zero_lt_succ, if_true, Nat.succ_sub_one, V, evaluate, id_eq,
      Law.mean, mul_add, sum_add_distrib, ← sum_mul, Law.norm, one_mul]

theorem WVal_choice (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A) (T : ℕ)
    (h : Hist m u A) (s : State m u) :
    ∃ a : Fin A, WVal c w π T h s ≤ ∑ j, w j * QV (c j) π T h s a := by
  unfold WVal
  simp_rw [V_step]
  rw [mean_exchange]
  exact mean_choice _ _

theorem WVal_quiet (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A) (T : ℕ)
    (h : Hist m u A) (s : State m u) (t : Fin A → State m u)
    (hs : ∀ e : Setup m u A, ∀ a, step e s a = .quiet (point (t a))) :
    ∃ a : Fin A, WVal c w π T h s ≤ WVal c w π (T-1) ((s,a)::h) (t a) := by
  obtain ⟨a,ha⟩ := WVal_choice c w π T h s
  exact ⟨a, by simpa only [WVal,QV,hs,reward,nextLaw,ite_self,zero_add,mean_point] using ha⟩

theorem best_step (e : Setup m u A) (T : ℕ) (s : State m u) (a : Fin A) :
    (if 0 < T then reward (step e s a) else 0) +
      (nextLaw sink (step e s a)).mean (best e (T-1)) ≤ best e T s := by
  cases T with
  | zero =>
    have hz : best e 0 = (fun _ => 0) := funext fun _ => by rw [best]
    simp [hz]
  | succ T =>
    have ha : 0 < A := by have := a.isLt; omega
    rw [best, dif_pos ha, if_pos (Nat.zero_lt_succ _), Nat.succ_sub_one]
    exact le_sup' (Q e (best e T) s) (mem_univ a)

theorem best_quiet (e : Setup m u A) (T : ℕ) (s : State m u) (a : Fin A)
    (t : State m u) (hs : step e s a = .quiet (point t)) :
    best e (T-1) t ≤ best e T s := by
  simpa only [hs,nextLaw,reward,ite_self,zero_add,mean_point] using best_step e T s a

theorem best_action (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ) (s : State m u) :
    ∃ a, Q e (best e T) s a = best e (T+1) s := by
  have ha' : 0 < A := by omega
  rw [best, dif_pos ha']
  obtain ⟨a,_,h⟩ := exists_mem_eq_sup' (show (univ : Finset (Fin A)).Nonempty from
    ⟨⟨0,ha'⟩,mem_univ _⟩) (Q e (best e T) s)
  exact ⟨a, h.symm⟩

theorem attain (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ) (s : State m u) :
    ∃ π, V e π T [] s = best e T s := by
  choose a hact using best_action e ha
  let π : Agent m u A := fun h t => point (a (T - h.length - 1) t)
  have eq (n : ℕ) (h : Hist m u A) (hn : n + h.length = T) (t : State m u) :
      V e π n h t = best e n t := by
    induction n generalizing h t with
    | zero => rw [V_zero,best]
    | succ n ih =>
      rw [V_step, show π h t = point (a n t) by unfold π; rw [show T-h.length-1=n by omega],
        mean_point, ← hact n t]
      have hf : V e π n ((t,a n t)::h) = best e n :=
        funext (ih _ (by simp only [List.length_cons]; omega))
      simp only [QV, Q, Nat.zero_lt_succ, if_true, Nat.succ_sub_one, hf]
  exact ⟨π,eq _ _ (by simp) _⟩
end HorizonFree.Blocks
