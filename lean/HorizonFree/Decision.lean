import HorizonFree.Product

/-!
# From transcript-dependent randomized guesses to a query tree

After a procedure stops, its transcript determines a distribution over the arm
to guess for each group and context. The objective is linear in each such
distribution. A single deterministic table, chosen before running the tree,
therefore does at least as well in expectation.
-/

namespace HorizonFree.Query
open Finset Information

variable {D N m : ℕ} {α Ω : Type*}

/-- A procedure whose terminal information has type α. -/
inductive Decision (D N m : ℕ) (α : Type*) where
  | stop (give : α)
  | ask (a : Arm D N) (next : Row m → Decision D N m α)

def decideRun (t : Tapes D N m) :
    Decision D N m α → Counts D N → Counts D N × α
  | .stop v, c => (c, v)
  | .ask a next, c => decideRun t (next (t a (c a))) (incr c a)

/-- Replace the terminal output by a deterministic table of guesses. -/
def compile (k : α → Guess D N m) : Decision D N m α → Tree D N m
  | .stop v => .stop (k v)
  | .ask a next => .ask a (fun y => compile k (next y))

theorem compile_run (k : α → Guess D N m) (P : Decision D N m α)
    (t : Tapes D N m) (c : Counts D N) :
    run t (compile k P) c = ⟨(decideRun t P c).1, k (decideRun t P c).2⟩ := by
  induction P generalizing c with
  | stop v => rfl
  | ask a next ih => rw [compile, run, decideRun, ih]

theorem compile_pulls (k : α → Guess D N m) (P : Decision D N m α)
    (t : Tapes D N m) (c : Counts D N) :
    (run t (compile k P) c).pulls = (decideRun t P c).1 := by
  rw [compile_run]

private theorem choose_max (dist score : Fin N → ℝ) (hg : ∀ a, 0 ≤ dist a)
    (hs : ∑ a, dist a = 1) : ∃ a, (∑ i, dist i * score i) ≤ score a := by
  have hn := nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨a, _, ha⟩ := exists_max_image univ score hn
  refine ⟨a, (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hg i)).trans ?_⟩
  rw [← sum_mul, hs, one_mul]

variable [Fintype Ω] [Fintype α]

/-- Aggregating over the fiber lets us choose one arm for the whole fiber,
even if two different hidden label tables generate the same transcript. -/
private theorem pure_rule (p : Law Ω) (out : Ω → α) (gain : Ω → Fin N → ℝ)
    (g : α → Fin N → ℝ) (hg : ∀ v a, 0 ≤ g v a) (hs : ∀ v, ∑ a, g v a = 1) :
    ∃ k : α → Fin N,
      p.mean (fun w => ∑ a, g (out w) a * gain w a) ≤
        p.mean (fun w => gain w (k (out w))) := by
  classical
  let score := fun v a => ∑ w with out w = v, p.p w * gain w a
  obtain ⟨k, hk⟩ := Classical.skolem.mp (fun v => choose_max (g v) (score v) (hg v) (hs v))
  refine ⟨k, ?_⟩
  unfold Law.mean
  rw [← sum_fiberwise univ out, ← sum_fiberwise univ out (fun w => p.p w * gain w (k (out w)))]
  apply sum_le_sum
  intro v _
  calc
    _ = ∑ a, g v a * score v a := by
      simp only [score, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun w hw => ?_
      rw [(mem_filter.mp hw).2, mul_left_comm]
    _ ≤ score v (k v) := hk v
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]

/-- A fixed mapping from transcripts to guesses beats the randomized rule
in total expected correct guesses. By compile_pulls no query is added. -/
theorem derandomize (p : Law Ω) (P : Ω → Decision D N m α) (lab : Ω → Label D N m)
    (t : Ω → Tapes D N m) (g : α → Pair D m → Fin N → ℝ)
    (hg : ∀ v b a, 0 ≤ g v b a) (hs : ∀ v b, ∑ a, g v b a = 1) :
    ∃ k : α → Guess D N m,
      p.mean (fun w => ∑ b : Pair D m, ∑ a, g (decideRun (t w) (P w) 0).2 b a *
        (if lab w (b.1, a) = some b.2 then 1 else 0)) ≤
      p.mean (fun w => ((correct (lab w) (run (t w) (compile k (P w)) 0)).card : ℝ)) := by
  let out (w : Ω) := (decideRun (t w) (P w) 0).2
  let gain (b : Pair D m) (w : Ω) (a : Fin N) : ℝ :=
    if lab w (b.1, a) = some b.2 then 1 else 0
  obtain ⟨u, hu⟩ := Classical.skolem.mp (fun b =>
    pure_rule p out (gain b) (fun v a => g v b a) (fun v => hg v b) (fun v => hs v b))
  let k : α → Guess D N m := fun v b => u b v
  refine ⟨k, ?_⟩
  rw [p.sum_mean univ (fun b w => ∑ a, g (out w) b a * gain b w a)]
  apply (sum_le_sum (fun b _ => hu b)).trans
  rw [← p.sum_mean]
  apply p.mono
  intro w
  simp only [compile_run, gain, out, k, sum_boole, correct, named, le_refl]

end HorizonFree.Query
