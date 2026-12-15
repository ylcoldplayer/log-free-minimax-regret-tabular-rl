import HorizonFree.Search
import HorizonFree.Product
import HorizonFree.Reference

/-! A query procedure with a random seed independent of the entire label
and tape table. N below is the number of physical arms per group, N_A. -/
noncomputable section
namespace HorizonFree
open Finset

namespace Law
variable {X Y : Type*} [Fintype X] [Fintype Y]

def cross (p : Law X) (q : Law Y) : Law (X × Y) where
  p w := p.p w.1 * q.p w.2
  nn w := mul_nonneg (p.nn _) (q.nn _)
  norm := by simp [Fintype.sum_prod_type, ← mul_sum, q.norm, p.norm]

theorem cross_mean (p : Law X) (q : Law Y) (f : X × Y → ℝ) :
    (p.cross q).mean f = p.mean fun x => q.mean fun y => f (x, y) := by
  simp only [mean, cross, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem linear (p : Law X) (a b : ℝ) (f : X → ℝ) :
    p.mean (fun x => a * (f x + b)) = a * (p.mean f + b) := by
  simp only [mean, mul_left_comm (p.p _) a, ← mul_sum, mul_add (p.p _),
    sum_add_distrib, ← sum_mul, p.norm, one_mul]

theorem factor (p : Law X) (a : ℝ) (f : X → ℝ) :
    p.mean (fun x => a * f x) = a * p.mean f := by
  simpa using p.linear a 0 f

end Law
namespace Query

variable {Seed : Type*} [Fintype Seed] {D N m n s : ℕ} {γ : ℝ}

/-- General randomized finite query experiment with no a priori deterministic
budget required for the search inequality. -/
theorem randomized_search (p : Law Seed) (P : Seed → Tree D N m)
    (hD : 0 < D) (hm : 2^20 ≤ m) (hN : m ≤ N) (hg : γ ∈ Set.Icc (0 : ℝ) 1)
    (hn : (n : ℝ) * γ ^ 2 ≤ Real.log m / 10) (s : ℕ) :
    let law := p.cross (productLaw D n s hm hN hg)
    let out := fun w : Seed × Data D N m n s => result (P w.1) w.2
    law.mean (fun w => ((correct (labels w.2) (out w)).card : ℝ)) / (D * (m : ℝ)) ≤
      law.mean (fun w => (queries (out w) : ℝ)) / (D * (N : ℝ) * (n + 1)) +
        (m : ℝ) / N + 1 / 1024 := by
  intro law out
  refine search (by omega : 0 < m) (by omega : 0 < N) hD law (fun w => labels w.2) out ?_
  intro a
  unfold law
  rw [Law.cross_mean, Law.cross_mean, ← Law.linear]
  exact p.mono fun i => per_arm n s hm hN hg hn (P i) a

def cutoff (m γ : ℝ) : ℕ := ⌊Real.log m / 10 / γ^2⌋₊

theorem cutoff_spec {M : ℝ} (hM : 2^20 ≤ M) (hg : 0 < γ) :
    (cutoff M γ : ℝ) * γ^2 ≤ Real.log M / 10 ∧
      Real.log M / 10 / γ^2 < (cutoff M γ : ℝ) + 1 := by
  have hl : 0 < Real.log M := by linarith [log_large hM]
  exact ⟨(le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)), Nat.lt_floor_add_one _⟩

end Query
end HorizonFree
