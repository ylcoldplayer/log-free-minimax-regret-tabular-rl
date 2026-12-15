import HorizonFree.Physical
import HorizonFree.Interaction
import HorizonFree.Guesses

/-!
# Expected advantage of an adaptive learner

For each t, run the first t episodes with the actual trajectory laws.
The resulting policy determines a guess. Query credits pay for the t past
episodes, whereas the guess concerns the fresh episode. Summing the resulting
prior bounds uses the same learner and the same unknown table throughout.
-/
noncomputable section
namespace HorizonFree
open Size Finset

variable {m A K : ℕ} {γ τ : ℝ} {U Y : Type} [Fintype Y]

namespace Run

/-- Conditional expectation of a policy statistic t episodes from now. -/
def atTime (p : U → Law Y) (L : Learner Y U) (g : U → ℝ) : ℕ → List Y → ℝ
  | 0, h => g (L h)
  | t+1, h => (p (L h)).mean (fun y => atTime p L g t (y::h))

theorem total_mean (p : U → Law Y) (L : Learner Y U) (g : U → ℝ) (k : ℕ) (h : List Y) :
    (law p L k h).mean (total L (fun u _ => g u) k h) =
      ∑ t ∈ range k, atTime p L g t h := by
  induction k generalizing h with
  | zero =>
    have e : total L (fun u _ => g u) 0 h = fun _ => 0 := by funext; rfl
    simp [e]
  | succ k ih =>
    rw [mean_step, sum_range_succ']
    simp only [total_step, Law.plus, Law.const, ih]
    rw [Law.sum_mean (p (L h)) (range k) (fun t y => atTime p L g t (y::h))]
    rw [add_comm]
    simp only [atTime]

end Run

namespace Adaptive

private theorem mean_div {X : Type} [Fintype X] (p : Law X) (f : X → ℝ) (d : ℝ) :
    p.mean (fun x => f x / d) = p.mean f / d := by
  simp only [Law.mean, ← mul_div_assoc, ← sum_div]

private theorem charged (hg : γ ∈ Set.Icc (0:ℝ) 1) (price cost fee : ℝ)
    (p : Labels m A → U → Law Y) (F : Labels m A → U → ℝ)
    (stop : ∀ π : U, Can hg fee (fun i => F i π / price))
    (step : ∀ (b : ℝ) (π : U) (v : Labels m A → Y → ℝ),
      (∀ y, Can hg fee (fun i => v i y - b)) →
        Can hg fee (fun i => (p i π).mean (v i) - (b + fee * cost)))
    (L : Run.Learner Y U) (t : ℕ) (h : List Y) :
    Can hg fee (fun i => Run.atTime (p i) L (F i) t h / price - (t:ℝ) * (fee * cost)) := by
  induction t generalizing h with
  | zero => simpa only [Run.atTime, Nat.cast_zero, zero_mul, sub_zero] using stop (L h)
  | succ t ih =>
    have hs := step ((t:ℝ) * (fee * cost)) (L h)
      (fun i y => Run.atTime (p i) L (F i) t (y::h) / price) (fun y => ih (y::h))
    simpa only [Run.atTime, mean_div, Nat.cast_succ, add_mul, one_mul] using hs

private theorem prior_at (hD : 0 < D m) (hm : 2^20 ≤ m)
    (hpos : 0 < A*N m) (hN : m ≤ A*N m) (hg : γ ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (hn : (n:ℝ) * γ^2 ≤ Real.log m / 10)
    {price cost : ℝ} (hp : 0 < price) (hc : 0 ≤ cost)
    (p : Labels m A → U → Law Y) (F : Labels m A → U → ℝ)
    (stop : ∀ {fee : ℝ} (π : U), Can hg fee (fun i => F i π / price))
    (step : ∀ {fee b : ℝ}, 0 ≤ fee → ∀ (π : U) (v : Labels m A → Y → ℝ),
      (∀ y, Can hg fee (fun i => v i y - b)) →
        Can hg fee (fun i => (p i π).mean (v i) - (b + fee * cost)))
    (L : Run.Learner Y U) (t : ℕ) (ht : t ≤ K) :
    (Availability.tableLaw (D m) hpos hN).mean
        (fun i => Run.atTime (p i) L (F i) t []) ≤
      ((D m:ℝ) * m * ((m:ℝ)/(A*N m:ℕ) + 1/1024) +
        (K:ℝ) * (((m:ℝ)/(A*N m:ℕ)/(n+1)) * cost)) * price := by
  let fee := (m:ℝ)/(A*N m:ℕ)/(n+1)
  let pr := Availability.tableLaw (D m) hpos hN
  let G (i : Labels m A) := Run.atTime (p i) L (F i) t []
  have hf : 0 ≤ fee := by unfold fee; positivity
  obtain ⟨P, htP⟩ := charged hg price cost fee p F stop
    (fun b => step (b := b) hf) L t [] pr.p pr.nn
  have h : pr.mean (fun i => G i / price - t * (fee * cost)) ≤
      (D m:ℝ) * m * ((m:ℝ)/(A*N m:ℕ) + 1/1024) :=
    htP.trans (Oracle.bound hD hm hpos hN hg hn P)
  rw [Law.minus, Law.const, mean_div, sub_le_iff_le_add] at h
  apply (div_le_iff₀ hp).mp
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ht) (mul_nonneg hf hc)))



private theorem fee_budget {D N m K τ n : ℝ} (hd : 0 < D) (hn : 0 < N)
    (hm : 0 < m) (hn₀ : 0 ≤ n) :
    (D * m * (m/N + 1/1024) + K * ((m/N/(n+1)) * (τ*m^2))) / (D*m) ≤
      m^2 * (τ*K) / (D*N*(n+1)) + m/N + 1/1024 := by
  apply le_of_eq
  field_simp
  ring

private theorem numerical (hm : 2^20 ≤ m) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K)
    (hpos : 0 < A*N m) {n : ℕ}
    (hn : Real.log m / 10 / gamma m A K τ ^ 2 < (n:ℝ) + 1) :
    ((D m:ℝ) * m * ((m:ℝ)/(A*N m:ℕ) + 1/1024) +
        (K:ℝ) * (((m:ℝ)/(A*N m:ℕ)/(n+1)) * (τ*(m:ℝ)^2))) *
        Envelope.price m (gamma m A K τ) ≤
      0.006 * (m:ℝ)^2 * Envelope.unit m (gamma m A K τ) := by
  let J := (D m:ℝ) * m * ((m:ℝ)/(A*N m:ℕ) + 1/1024) +
        (K:ℝ) * (((m:ℝ)/(A*N m:ℕ)/(n+1)) * (τ*(m:ℝ)^2))
  have hm₀ : 1 ≤ m := by omega
  have hm' : (2:ℝ)^20 ≤ m := by exact_mod_cast hm
  have hD : 0 < (D m:ℝ) := Nat.cast_pos.mpr ((B_pos hm₀).trans (B_le_D hm₀))
  have hB : 0 < (B m:ℝ) := Nat.cast_pos.mpr (B_pos hm₀)
  have hN : 0 < ((A*N m:ℕ):ℝ) := Nat.cast_pos.mpr hpos
  have hsmall : (m:ℝ)/(A*N m:ℕ) ≤ 1/1000000 := by
    have h₁ : 1000000 * (m:ℝ) < ((A*N m:ℕ):ℝ) := by exact_mod_cast arms hm ha
    rw [div_le_div_iff₀ hN (by norm_num)]
    linarith
  have hk' : threshold m (B m) (A*N m:ℕ) ≤ τ*K := by
    rw [mul_comm τ]
    exact (div_le_iff₀ hτ).mp hk
  have hguess := fee_budget (K := (K:ℝ)) (τ := τ) hD hN (Nat.cast_pos.mpr hm₀) (Nat.cast_nonneg n)
  have hbound : Real.exp (1/(m:ℝ)^2) * (J / Visits.volume (B m) m) <
      6 / 1000 * (m:ℝ)^2 :=
    learner hm' hB hN hsmall hk'
      (by exact_mod_cast (D_bounds hm₀).1) (by exact_mod_cast (D_bounds hm₀).2)
      le_rfl hn hguess le_rfl le_rfl
  have hg : 0 < gamma m A K τ := (large_K hm ha hτ hk).2.1
  have hu : 0 ≤ Envelope.unit m (gamma m A K τ) := by unfold Envelope.unit; positivity
  change J * Envelope.price _ _ ≤ _
  calc
    _ = (Real.exp (1/(m:ℝ)^2) * (J / Visits.volume (B m) m)) *
        Envelope.unit m (gamma m A K τ) := by
      unfold Envelope.price
      ring
    _ ≤ _ := by
      rw [show (0.006:ℝ) = 6/1000 by norm_num]
      exact mul_le_mul_of_nonneg_right hbound.le hu

end Adaptive

/-- Uniform prior bound for the sum of all K fresh policy statistics.
No independence between the chosen policies is required. -/
theorem adaptive (hm : 2^20 ≤ m) (ha : 2 ≤ A) (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K)
    (hpos : 0 < A*N m) (hN : m ≤ A*N m) (hg : gamma m A K τ ∈ Set.Icc (0:ℝ) 1)
    (p : Labels m A → U → Law Y) (F : Labels m A → U → ℝ)
    (stop : ∀ {fee : ℝ} (π : U),
      Can hg fee (fun i => F i π / Envelope.price m (gamma m A K τ)))
    (step : ∀ {fee b : ℝ}, 0 ≤ fee → ∀ (π : U) (v : Labels m A → Y → ℝ),
      (∀ y, Can hg fee (fun i => v i y - b)) →
        Can hg fee (fun i => (p i π).mean (v i) - (b + fee * (τ*(m:ℝ)^2))))
    (L : Run.Learner Y U) :
    (Availability.tableLaw (D m) hpos hN).mean (fun i =>
      (Run.law (p i) L K []).mean (Run.total L (fun π _ => F i π) K [])) ≤
      0.006*K*(m:ℝ)^2*Envelope.unit m (gamma m A K τ) := by
  have hm₀ : 1 ≤ m := by omega
  have hD := (B_pos hm₀).trans (B_le_D hm₀)
  have hγ := (large_K hm ha hτ hk).2.1
  have hp := Envelope.price_pos hm₀ hγ
  obtain ⟨hcut,hnext⟩ := Query.cutoff_spec (M := m) (by exact_mod_cast hm) hγ
  simp_rw [Run.total_mean]
  rw [Law.sum_mean _ (range K) (fun t i => Run.atTime (p i) L (F i) t [])]
  have hub (t : ℕ) (ht : t ∈ range K) :
      (Availability.tableLaw (D m) hpos hN).mean (fun i => Run.atTime (p i) L (F i) t []) ≤
        0.006 * (m:ℝ)^2 * Envelope.unit m (gamma m A K τ) :=
    (Adaptive.prior_at hD hm hpos hN hg hcut hp (mul_nonneg hτ.le (sq_nonneg _))
      p F stop step L t (mem_range.mp ht).le).trans (Adaptive.numerical hm ha hτ hk hpos hnext)
  apply (sum_le_sum hub).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end HorizonFree
