import HorizonFree.Experiment
import HorizonFree.Decision

/-! A single episode after a randomized adaptive replay. The learner's
terminal information controls the fresh policy. The guess rule itself
is constructed in the proof and need not be supplied as a hypothesis. -/
noncomputable section
namespace HorizonFree
open Finset Query Reference

variable {B D N m n s t K : ℕ} {τ γ z : ℝ}
  {Seed Transcript Coin : Type} [Fintype Seed] [Fintype Transcript] [Fintype Coin]

def transcript (P : Seed → Decision D N m Transcript) (w : Seed × Data D N m n s) :=
  decideRun (tapes w.2) (P w.1) 0

/-- An explicit *representation hypothesis*. The replay tree uses the
independent seed and observed answers. Its output determines the policy.
The count z is the mean on a fresh active episode. Each arm's suffix alone
has length K m², at least the total number of pulls. -/
inductive Replay (B D N m K : ℕ) (τ γ z : ℝ) : Prop where
  | model {Seed Transcript Coin : Type} [Fintype Seed] [Fintype Transcript] [Fintype Coin]
      (hm : 2^20 ≤ m) (hN : m ≤ N) (hg : γ ∈ Set.Icc (0:ℝ) 1)
      (p : Law Seed) (P : Seed → Decision D N m Transcript)
      (e : Transcript → Episode B D N m Coin) (idx : Pair D m → Visits.Pair)
      (t : ℕ) (ht : t ≤ K) (active : Seed → ℕ → Bool)
      (coin : ∀ i < t, (∑ a, p.p a * (if active a i then 1 else 0)) = τ)
      (cap : ∀ w : Seed × Data D N m (cutoff m γ) (m^2 * K),
         (∑ a, (transcript P w).1 a) ≤ m^2 * ∑ i ∈ range t, if active w.1 i then 1 else 0)
      (count_eq : z = (p.cross (productLaw D (cutoff m γ) (m^2 * K) hm hN hg)).mean
        (fun w => fresh γ (e (transcript P w).2) idx (labels w.2))) : Replay B D N m K τ γ z

theorem policy_to_tree (hm : 1 ≤ m) (hN : 0 < N) (hγ : 0 ≤ γ) (hg : γ ≤ 1 / (m : ℝ)^4)
    (pr : Law (Seed × Data D N m n s)) (P : Seed → Decision D N m Transcript)
    (e : Transcript → Episode B D N m Coin) (idx : Pair D m → Visits.Pair) :
    ∃ k : Transcript → Guess D N m,
      pr.mean (fun w => fresh γ (e (transcript P w).2) idx (labels w.2)) ≤
       Real.exp (1 / (m : ℝ)^2) *
       (pr.mean (fun w => ((correct (labels w.2) (result (compile k (P w.1)) w.2)).card : ℝ)) /
       Visits.volume B m) := by
  let d : Fin N := ⟨0, hN⟩
  let g (v : Transcript) (b : Pair D m) := Visits.guess (fair (e v)) d (idx b)
  obtain ⟨k, hk⟩ := derandomize pr (fun w => P w.1) (fun w => labels w.2)
    (fun w => tapes w.2) g
    (fun v b => (Visits.guess_law _ _ _).1) (fun v b => (Visits.guess_law _ _ _).2)
  let G (w : Seed × Data D N m n s) :=
    Visits.guessed (fair (e (transcript P w).2)) d idx (isGood (labels w.2))
  have hv : 0 ≤ Visits.volume B m := by unfold Visits.volume; positivity
  refine ⟨k, ?_⟩
  calc
    _ ≤ pr.mean (fun w => Real.exp (1 / (m : ℝ)^2) * (G w / Visits.volume B m)) := by
      apply pr.mono
      intro w
      exact (change_of_measure hm hγ hg _ _ _).trans (mul_le_mul_of_nonneg_left
        (Visits.visits_to_guesses _ d _ (isGood_nonneg _)) (Real.exp_pos _).le)
    _ = Real.exp (1 / (m : ℝ)^2) * (pr.mean G / Visits.volume B m) := by
      rw [Law.factor]
      simp only [Law.mean, ← mul_div_assoc, ← sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk hv) (Real.exp_pos _).le

/-- Learner half of (prop:one-episode), from a finite replay representation.
This composes the adaptive search, chi-square calculation, reference law,
uniform reset injection, and constants, including the floor in n. -/
theorem Replay.bound
    (h : Replay B D N m K τ γ z) (hB : 0 < B) (hτ : 0 < τ)
    (hsmall : 1000000 * m < N) (hd : 8 * m^2 * B * m ≤ D) (hd' : D ≤ 11 * m^2 * B * m)
    (hk : threshold m B N ≤ τ * K) (he : γ = bias m B N (τ * K)) :
    z < 6 / 1000 * (m : ℝ)^2 := by
  cases h with
  | @model Seed Transcript Coin _ _ _ hm hN hg p P e idx t ht active coin cap count_eq =>
    have hm' : (2:ℝ)^20 ≤ m := by exact_mod_cast hm
    have hm₀ : 0 < m := by omega
    have hn₀ : 0 < N := by omega
    have hd₀ : 0 < D := lt_of_lt_of_le (by positivity) hd
    have hb : 0 < (B:ℝ) := by exact_mod_cast hB
    have hn : 0 < (N:ℝ) := by exact_mod_cast hn₀
    have hsm : (m:ℝ) / N ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ hn (by norm_num)]
      have ht' : 1000000 * (m:ℝ) < N := by exact_mod_cast hsmall
      linarith
    obtain ⟨_, hpos, hgamma, _⟩ := bias_bounds hm' hb hn hk
    rw [← he] at hpos hgamma
    obtain ⟨hcut, hnext⟩ := cutoff_spec hm' hpos
    let q := productLaw D (cutoff m γ) (m^2 * K) hm hN hg
    let pr := p.cross q
    obtain ⟨k, htree⟩ := policy_to_tree hm₀ hn₀ hg.1 hgamma pr P e idx
    let out := fun w : Seed × Data D N m (cutoff m γ) (m^2 * K) =>
      result (compile k (P w.1)) w.2
    have hbudget : pr.mean (fun w => (queries (out w) : ℝ)) ≤ (m:ℝ)^2 * (τ * K) := by
      have hcoin (i : ℕ) (hi : i < t) :
          pr.mean (fun w => if active w.1 i then 1 else 0) = τ := by
        unfold pr
        rw [Law.cross_mean]
        change p.mean (fun x => q.mean (fun _ => if active x i then 1 else 0)) = τ
        simp_rw [Law.const]
        exact coin i hi
      have hcap (w : Seed × Data D N m (cutoff m γ) (m^2 * K)) :
          queries (out w) ≤ m^2 * ∑ i ∈ range t, if active w.1 i then 1 else 0 := by
        unfold queries out result
        rw [compile_pulls]
        exact cap w
      have ht' := replay_budget ht hτ.le pr.nn (fun w => active w.1) out hcoin hcap
      rw [Nat.cast_pow] at ht'
      exact ht'
    have hs := randomized_search p (fun x => compile k (P x)) hd₀ hm hN hg hcut (m^2 * K)
    rw [← count_eq] at htree
    refine learner hm' hb hn hsm hk (by exact_mod_cast hd) (by exact_mod_cast hd') hbudget
      (n := cutoff m γ) ?_ hs le_rfl htree
    rw [← he]
    exact hnext

end HorizonFree
