import HorizonFree.Trajectories
import HorizonFree.Main

/-! The CVaR identity for the actual stationary kernels, including all
randomized history-dependent policies and supported trajectories. -/
noncomputable section
namespace HorizonFree.Kernel
open States Size Finset
variable {m u A n K : ℕ} {τ : ℝ} {X : Type}

def embedHist (h : History X A) : History (Option X) A := h.map fun z => (some z.1,z.2)

def restrict (π : Plan (Option X) A) : Plan X A := fun h s => π (embedHist h) (some s)

theorem restrict_onto (x₀ : X) :
    Function.Surjective (restrict : Plan (Option X) A → Plan X A) := by
  intro π
  refine ⟨fun h s => π (h.map fun z => (z.1.getD x₀, z.2)) (s.getD x₀), ?_⟩
  funext h s
  simp [restrict, embedHist, List.map_map, Function.comp_def]

local instance stateFinite (m u : ℕ) : Fintype (State m u) := inferInstance

variable (e : Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
  (π : Plan (Option (State m u)) A)

theorem active_eval (n : ℕ) (h : History (State m u) A) (s : State m u)
    (hs : s ≠ start) (test : ℝ → ℝ) :
    evaluate (some sink) (extraStep e hτ h₁) π n (embedHist h) (some s) test =
      evaluate sink (step e) (restrict π) n h s test := by
  induction n generalizing s h test with
  | zero => simp [evaluate, rewards]
  | succ n ih =>
    rw [evaluate_step, evaluate_step]
    change (π (embedHist h) (some s)).mean _ = (π (embedHist h) (some s)).mean _
    apply mean_support
    intro a _
    have hae := active_branch e hτ h₁ s s hs a
    unfold Law.mean
    rw [Fintype.sum_option, hae.2.2, zero_mul, zero_add]
    refine sum_congr rfl fun t _ => ?_
    rw [(active_branch e hτ h₁ s t hs a).2.1, hae.1]
    by_cases ht : t = start
    · rw [ht, no_return e, zero_mul, zero_mul]
    · exact congrArg (_ * ·) (ih ((s,a)::h) t ht _)

theorem inactive_eval (h : History (Option (State m u)) A) (test : ℝ → ℝ) :
    evaluate (some sink) (extraStep e hτ h₁) π (n+1) h none test = test 1 := by
  unfold evaluate
  refine Eq.trans ?_ ((law (some sink) (extraStep e hτ h₁) π (n+1) h none).const (test 1))
  apply mean_support
  intro y hy
  rw [inactive_payment e hτ h₁ (supported _ _ _ hy) (by simp [rewards])]

theorem mixture_eval (test : ℝ → ℝ) :
    evaluate (some sink) (extraStep e hτ h₁) π (n+2) [] (some start) test =
      (1-τ) * test 1 + τ * evaluate sink (step e) (restrict π) (n+2) [] start test := by
  rw [evaluate_step, evaluate_step]
  let p := π [] (some start)
  have hu (a : Fin A) :
      (nextLaw (some sink) (extraStep e hτ h₁ (some start) a)).mean
        (fun t => evaluate (some sink) (extraStep e hτ h₁) π (n+1) [(some start,a)] t test) =
      (1-τ) * test 1 + τ * (nextLaw sink (step e start a)).mean
        (fun t => evaluate sink (step e) (restrict π) (n+1) [(start,a)] t test) := by
    rw [extra_reset]
    unfold Law.mean
    rw [Fintype.sum_option, mul_sum]
    simp only [inactive_eval, Law.branch]
    congr 1
    apply sum_congr rfl
    intro t _
    simp only [mul_assoc]
    by_cases ht : t = start
    · rw [ht, no_return e, zero_mul, zero_mul]
    · exact congrArg (τ * ·) (congrArg (_ * ·) (active_eval e hτ h₁ π (n+1) [(start,a)] t ht test))
  simp only [show ∀ a, reward (extraStep e hτ h₁ (some start) a) = 0 from fun _ => rfl,
    show ∀ a, reward (step e start a) = 0 from fun _ => rfl, zero_add, hu]
  change p.mean (fun a => (1-τ) * test 1 + τ * _) = (1-τ) * test 1 + τ * p.mean _
  simp only [Law.mean, mul_add, sum_add_distrib, mul_left_comm (p.p _) τ,
    ← mul_sum, ← sum_mul, p.norm, one_mul]

/-- Full base and extra-state episode laws. -/
def baseLaw (e : Setup m u A) (π : Plan (State m u) A) :=
  law sink (step e) π (H m) [] start

def extraLaw := law (some sink) (extraStep e hτ h₁) π (H m) [] (some start)

def baseReward (e : Setup m u A) := clipped (step e) (H m) start
def extraReward := clipped (extraStep e hτ h₁) (H m) (some start)

theorem mixture_law (test : ℝ → ℝ) :
    (extraLaw e hτ h₁ π).mean (fun y => test (extraReward e hτ h₁ y)) =
      ((baseLaw e (restrict π)).branch hτ h₁).mean
        (fun y => test (Law.payoff (baseReward e) y)) := by
  have hex : ∃ n, H m = n + 2 := ⟨H m - 2, by have := horizon_two e.positive; omega⟩
  have hr : ((baseLaw e (restrict π)).branch hτ h₁).mean
        (fun y => test (Law.payoff (baseReward e) y)) =
      (1-τ) * test 1 + τ * (baseLaw e (restrict π)).mean (fun y => test (baseReward e y)) := by
    unfold Law.mean
    rw [Fintype.sum_option, mul_sum]
    simp only [Law.branch, Law.payoff, mul_assoc]
  rw [hr]
  unfold extraLaw extraReward baseLaw baseReward
  rw [eval_clipped _ _ _ test (fun _ h => ⟨(extra_return_bound e hτ h₁ h).1,
      (extra_return_bound e hτ h₁ h).2.1⟩),
    eval_clipped _ _ _ test (fun _ h => ⟨(return_bound e h).1, (return_bound e h).2.1⟩)]
  obtain ⟨n, hn⟩ := hex
  rw [hn]
  exact mixture_eval e hτ h₁ π test

/-- Lemma 7.1 for the actual two kernels, at horizon H. -/
theorem cvar_kernel :
    (extraLaw e hτ h₁ π).cvar (extraReward e hτ h₁) τ =
      (baseLaw e (restrict π)).mean (baseReward e) := by
  have hobj : (extraLaw e hτ h₁ π).objective (extraReward e hτ h₁) τ =
      ((baseLaw e (restrict π)).branch hτ h₁).objective (Law.payoff (baseReward e)) τ := by
    funext z
    unfold Law.objective
    rw [mixture_law e hτ h₁ π (fun g => max (z - g) 0)]
  unfold Law.cvar
  rw [hobj]
  exact Law.cvar_branch _ _ hτ h₁ fun y => (clipped_unit _ _ y).2

end HorizonFree.Kernel
