import HorizonFree.Envelope
import HorizonFree.FlowBounds

/-! A fresh policy's positive excess over the common baseline is bounded
by a terminal guess. An arbitrary weighting can concentrate on only those
tables on which the excess is positive. -/
noncomputable section
namespace HorizonFree.Envelope
open Flow States Size Query Finset
variable {m A : ℕ} {γ fee : ℝ}

def price (m : ℕ) (γ : ℝ) :=
  unit m γ * Real.exp (1/(m:ℝ)^2) / Visits.volume (B m) m

theorem vol_pos (hm : 1 ≤ m) : 0 < Visits.volume (B m) m := by
  have hb := B_pos hm
  have h : 0 < m := hm
  unfold Visits.volume
  positivity

theorem price_pos (hm : 1 ≤ m) (hg : 0 < γ) : 0 < price m γ := by
  have h : 0 < m := hm
  unfold price unit
  have hv := vol_pos hm
  positivity

def hits (w : Labels m A → ℝ) (x : Pair (D m) m) (a : Fin (A*N m)) :=
  ∑ i, w i * (if i x.1 a = some x.2 then (1:ℝ) else 0)

theorem tally (hg : γ ∈ Set.Icc (0:ℝ) 1) (fee : ℝ) (w : Labels m A → ℝ)
    (g : Guess (D m) (A*N m) m) :
    ∑ x, hits w x (g x) = ∑ i, w i * Oracle.value γ fee hg i (.stop g) := by
  unfold hits
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_boole]
  rfl

theorem as_guess (hm : 2^20 ≤ m) (hN : 0 < A * N m) (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (hg₀ : 0 < γ) (hγ : γ ≤ 1/(m:ℝ)^4) (V : Labels m A → ℝ) (fee : ℝ)
    (h : ∀ (w : Labels m A → ℝ) (v : Weights m), (∀ i, 0 ≤ w i) → (∀ x, 0 ≤ v x) →
      Covers w v → (∑ i, w i * V i) ≤
        mass w * baseline m + unit m γ * inflation m 0 γ * resetPot v) :
    Can hg fee (fun i => max (V i - baseline m) 0 / price m γ) := by
  intro w hw
  have hm' : 1 ≤ m := by omega
  let w' (i : Labels m A) := if baseline m ≤ V i then w i else 0
  have hw' (i) : 0 ≤ w' i := by unfold w'; split <;> simp [hw]
  have hww (i) : w' i ≤ w i := by unfold w'; split <;> simp [hw]
  have hn : univ.Nonempty (α := Fin (A*N m)) := ⟨⟨0,hN⟩,mem_univ _⟩
  choose g hg' using fun x : Pair (D m) m =>
    show ∃ a, ∀ b, hits w' x b ≤ hits w' x a from by
      obtain ⟨a,_,ha⟩ := exists_max_image _ (hits w' x) hn
      exact ⟨a, fun b => ha b (mem_univ b)⟩
  let v (x : Pair (D m) m) := hits w' x (g x)
  have hv (x) : 0 ≤ v x :=
    sum_nonneg fun i _ => mul_nonneg (hw' i) (by split <;> norm_num)
  have he := h w' v hw' hv hg'
  have he' : ∑ i, w i * max (V i - baseline m) 0 =
      (∑ i, w' i * V i) - mass w' * baseline m := by
    unfold mass
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold w'
    split
    · next hi => rw [max_eq_left (sub_nonneg.mpr hi)]; ring
    · next hi => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]; ring
  have hint : unit m γ * inflation m 0 γ * resetPot v ≤ price m γ * ∑ x, v x := by
    have hp : 0 ≤ unit m γ := div_nonneg hg₀.le (by positivity)
    have hi := inf_bound hm hg₀.le hγ 0
    have hnn := mul_nonneg hp (show 0 ≤ inflation m 0 γ by linarith [hi.1])
    refine (mul_le_mul_of_nonneg_left (Flow.reset_upper hm' hv) hnn).trans ?_
    rw [price, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi.2.1 hp) (sum_nonneg fun x _ => hv x)) (vol_pos hm').le
  refine ⟨.stop g, ?_⟩
  simp only [← mul_div_assoc, ← sum_div]
  rw [he']
  apply le_trans (b := ∑ x, v x)
  · rw [div_le_iff₀ (price_pos hm' hg₀), mul_comm _ (price m γ)]
    linarith only [he, hint]
  · unfold v
    rw [tally hg fee w']
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hww i)
      (show 0 ≤ Oracle.value γ fee hg i (.stop g) by rw [Oracle.value]; positivity)

end HorizonFree.Envelope
