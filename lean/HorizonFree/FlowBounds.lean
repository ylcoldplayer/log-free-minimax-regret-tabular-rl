import HorizonFree.Flow

/-!
# Uniform-reset potential bounds

For an upper bound, sum the recurrence over all positions in one layer.
After fixing the current row the map to the next layer is injective
on live positions. Positions that are frozen contribute zero.

For a lower bound with unit weights, a backwards induction charges
missing visits to squared displacement from the reset score. A fair
step increases the mean squared displacement by exactly one while live.
-/

noncomputable section
namespace HorizonFree.Flow

open Size States Finset

variable {m ℓ : ℕ} {w : Weights m}

private abbrev Cell (m ℓ : ℕ) :=
  (Fin (modeCount m ℓ) × Fin (scores m)) × Fin m

private def locate (hlt : ℓ < m^2) (c : Cell m ℓ) : Query.Pair (D m) m :=
  (group hlt c.1.2 c.1.1, c.2)

private def level (x : Query.Pair (D m) m) : ℕ :=
  ((Fintype.equivFinOfCardEq (group_card m)).symm x.1).1.val

private theorem locate_inj (hlt : ℓ < m^2) : Function.Injective (locate hlt) := by
  rintro ⟨⟨i,k⟩,j⟩ ⟨⟨i',k'⟩,j'⟩ h
  simp only [locate, group, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h
  have hp := eq_of_heq (Sigma.mk.inj h.1).2
  exact Prod.ext hp h.2

private def future (w : Weights m) (ℓ : ℕ) (x : Query.Pair (D m) m) : ℝ :=
  if ℓ ≤ level x then w x else 0

private theorem cost (hw : ∀ x, 0 ≤ w x) (hlt : ℓ < m^2) :
    (∑ c, w (locate hlt c)) ≤ (∑ x, future w ℓ x) - ∑ x, future w (ℓ+1) x := by
  classical
  let debit := fun x => future w ℓ x - future w (ℓ+1) x
  have he (c : Cell m ℓ) : debit (locate hlt c) = w (locate hlt c) := by
    simp [debit, future, level, locate, group]
  have hn (x : Query.Pair (D m) m) : 0 ≤ debit x := by
    unfold debit future
    split_ifs <;> linarith [hw x]
  rw [← sum_sub_distrib]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.image (locate hlt)) hn)
  rw [sum_image (locate_inj hlt).injOn]
  exact (sum_congr rfl (fun c _ => (he c).symm)).le

private def move (hlt : ℓ < m^2) (y : Bits m) (c : Cell m ℓ) : Cell m (ℓ+1) :=
  ((nextI hlt c.1.1 c.2, nextK c.1.2 y c.2), c.2)

private def awake (c : Cell m ℓ) : Prop := Policy.live m (score m c.1.2)

private theorem move_inj (hlt : ℓ < m^2) (y : Bits m) : Set.InjOn (move hlt y) {c | awake c} := by
  rintro ⟨⟨i,k⟩,j⟩ hk ⟨⟨i',k'⟩,j'⟩ hk' h
  change Policy.live m (score m k) at hk
  change Policy.live m (score m k') at hk'
  simp only [move, Prod.mk.injEq] at h
  obtain ⟨⟨hi, hs⟩, rfl⟩ := h
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hki : k = k' := by
    have hs' := congrArg (score m) hs
    rw [nextK_score, nextK_score, Policy.step, Policy.step, if_pos hk, if_pos hk'] at hs'
    apply Fin.ext
    unfold score at hs'
    omega
  have hii : i = i' := by
    have he (a : Fin (modeCount m ℓ)) :
        (modeAt m (ℓ+1) (nextI hlt a j).val : ℤ) =
          (modeAt m ℓ a.val : ℤ) - Visits.decrement m ℓ (j.val+1) := by
      rw [nextI, (next_mode hm hlt a j).exists.choose_spec, shift_int hm hlt a (valid_report j)]
    have hi' := (he i).symm.trans ((congrArg
      (fun r : Fin (modeCount m (ℓ+1)) => (modeAt m (ℓ+1) r.val : ℤ)) hi).trans (he i'))
    apply Fin.ext
    unfold modeAt at hi'
    omega
  rw [hii, hki]

private def cellPot (w : Weights m) (h : ℓ ≤ m^2) (c : Cell m ℓ) :=
  pot w ℓ h c.1.2 c.1.1 c.2

private theorem move_bound (hw : ∀ x, 0 ≤ w x) (hlt : ℓ < m^2) (y : Bits m) :
    (∑ c, cellPot w hlt (move hlt y c)) ≤ ∑ d, cellPot w hlt d := by
  classical
  have hi : Set.InjOn (move hlt y) (↑(univ.filter (fun c : Cell m ℓ => awake c))) := by
    simpa only [coe_filter, mem_univ, true_and] using move_inj hlt y
  have hz (c : Cell m ℓ) : cellPot w hlt (move hlt y c) =
      if awake c then cellPot w hlt (move hlt y c) else 0 := by
    by_cases hl : awake c
    · rw [if_pos hl]
    rw [if_neg hl]
    apply pot_frozen
    change ¬ Policy.live m (score m c.1.2) at hl
    change ¬ Policy.live m (score m (nextK c.1.2 y c.2))
    rw [nextK_score, Policy.step, if_neg hl, add_zero]
    exact hl
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg
    (s := (univ.filter (fun c : Cell m ℓ => awake c)).image (move hlt y))
    (f := cellPot w hlt) (fun d => pot_nonneg hw _ _ _ _ _))
  rw [sum_image hi, sum_filter]
  exact (sum_congr rfl (fun c _ => hz c)).le

private theorem layer_bound (hw : ∀ x, 0 ≤ w x) (ℓ : ℕ) (h : ℓ ≤ m^2) :
    (∑ c, cellPot w h c) ≤ ∑ x, future w ℓ x := by
  induction h using Nat.decreasingInduction with
  | self =>
    simp only [cellPot, pot_end, sum_const_zero]
    apply sum_nonneg
    intro x _
    unfold future
    split
    · exact hw x
    · exact le_rfl
  | of_succ ℓ h ih =>
    let p := Kernel.uniform (Bits m)
    have hstep (c : Cell m ℓ) : cellPot w h.le c ≤
        w (locate h c) + p.mean (fun y => cellPot w h (move h y c)) := by
      unfold cellPot
      rw [pot_step _ h]
      apply add_le_add _ le_rfl
      split
      · exact le_rfl
      · exact hw _
    refine le_trans (sum_le_sum (fun c _ => hstep c)) ?_
    rw [sum_add_distrib, ← p.sum_mean univ (fun c y => cellPot w h (move h y c))]
    have hm := p.mono (fun y => move_bound hw h y)
    rw [Law.const] at hm
    exact (add_le_add (cost hw h) (hm.trans ih)).trans (sub_add_cancel _ _).le

private def embed (x : Resets m) : Cell m 0 := ((resetI x, resetK x), x.2.1)

private theorem embed_inj : Function.Injective (embed (m := m)) := by
  intro x y he
  simp only [embed, Prod.mk.injEq] at he
  obtain ⟨⟨hi,hk⟩,hj⟩ := he
  have hs := congrArg (score m) hk
  rw [resetK_score, resetK_score] at hs
  have hb : B m + x.1.val = B m + y.1.val := by
    rw [← resetI_mode, ← resetI_mode, hi]
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext hj (Fin.ext (by omega)))

/-- Summing over each layer bounds every group-context coefficient by
one before dividing by the number of resets. -/
theorem reset_upper (_hm : 1 ≤ m) (hw : ∀ x, 0 ≤ w x) :
    resetPot w ≤ (∑ x, w x) / Visits.volume (B m) m := by
  classical
  rw [resetPot, Information.avg, Visits.volume_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := layer_bound hw 0 (Nat.zero_le _)
  simp only [future, Nat.zero_le, if_true] at hh
  refine le_trans ?_ ((sum_le_univ_sum_of_nonneg
    (s := univ.image (embed (m := m))) (f := cellPot w (Nat.zero_le _))
    (fun c => pot_nonneg hw _ _ _ _ _)).trans hh)
  rw [sum_image embed_inj.injOn]
  exact le_rfl

private theorem mean_plus {X : Type} [Fintype X] (p : Law X) (f g : X → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [Law.mean, mul_add, sum_add_distrib]

private theorem mean_left {X : Type} [Fintype X] (p : Law X) (a : ℝ) (f : X → ℝ) :
    p.mean (fun x => a * f x) = a * p.mean f := by
  simp only [Law.mean, mul_sum, mul_left_comm a]

private theorem fair_square (a : ℝ) (k : Fin (scores m)) (j : Fin m)
    (hl : Policy.live m (score m k)) :
    (Kernel.uniform (Bits m)).mean (fun y => ((score m (nextK k y j) : ℝ) - a)^2) =
      ((score m k : ℝ) - a)^2 + 1 := by
  have he (y : Bits m) :
      ((score m (nextK k y j) : ℝ) - a)^2 =
        (((score m k : ℝ) - a)^2 + 1) +
        (2 * ((score m k : ℝ) - a)) * Information.sign y j := by
    rw [nextK_score, Policy.step, if_pos hl]
    unfold Information.sign
    split <;> push_cast <;> ring
  have hs : (Kernel.uniform (Bits m)).mean (fun y => Information.sign y j) = 0 :=
    Kernel.signs_mean (γ := 0) (by norm_num) none j
  simp_rw [he]
  rw [mean_plus, mean_left, hs, Law.const, mul_zero, add_zero]

/-- Backwards second-moment bound. With n steps left, the possible loss
of visits is charged to n times the squared starting displacement and
the sum 0 + 1 + ... + (n-1). -/
private theorem remaining_live (a : ℝ) (ha : |a| ≤ m) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    let n := ((m^2 - ℓ : ℕ) : ℝ)
    9 * (m : ℝ)^2 * n ≤ 9 * (m : ℝ)^2 * pot (fun _ => 1) ℓ h k i j +
      n * ((score m k : ℝ) - a)^2 + n * (n-1) / 2 := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih =>
    dsimp only
    by_cases hl : Policy.live m (score m k)
    · have hb := (Kernel.uniform (Bits m)).mono
        (fun y => ih (nextK k y j) (nextI h i j))
      rw [Law.const, mean_plus, mean_plus, mean_left, mean_left, fair_square a k j hl,
        Law.const] at hb
      rw [pot_step _ h, if_pos hl, show m^2 - ℓ = m^2 - (ℓ+1) + 1 by omega, Nat.cast_succ]
      linarith only [hb, sq_nonneg ((score m k : ℝ) - a)]
    · have hx : 4 * (m : ℝ) ≤ |(score m k : ℝ)| := by
        unfold Policy.live at hl
        have hx' : 4 * (m : ℤ) ≤ |score m k| := by rw [le_abs]; omega
        exact_mod_cast hx'
      have hd : 3 * (m : ℝ) ≤ |(score m k : ℝ) - a| := by
        linarith [abs_sub_abs_le_abs_sub (score m k : ℝ) a]
      have hs := pow_le_pow_left₀ (by positivity) hd 2
      rw [sq_abs] at hs
      have hn : (1 : ℝ) ≤ ((m^2 - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m^2 - ℓ by omega)
      rw [pot_frozen _ ℓ h.le k i j hl]
      linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hn),
        mul_nonneg (zero_le_one.trans hn) (sub_nonneg.mpr hn)]

theorem live_from_reset (hm : 1 ≤ m) (x : Resets m) :
    15 / 16 * (m : ℝ)^2 ≤ pot (fun _ => 1) 0 (Nat.zero_le _) (resetK x) (resetI x) x.2.1 := by
  have ha : |(score m (resetK x) : ℝ)| ≤ m := by
    have ht : |score m (resetK x)| ≤ (m : ℤ) := by
      rw [resetK_score, abs_le]
      have := x.2.2.isLt
      omega
    exact_mod_cast ht
  have hh := remaining_live (score m (resetK x)) ha 0 (Nat.zero_le _) (resetK x) (resetI x) x.2.1
  simp only [Nat.sub_zero, Nat.cast_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hh
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
  linarith only [hh, sq_nonneg (m : ℝ), sq_nonneg ((m : ℝ)^2)]

theorem reset_lower (hm : 1 ≤ m) :
    15 / 16 * (m : ℝ)^2 ≤ resetPot (m := m) (fun _ => 1) := by
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero (B m) := ⟨by have := B_pos hm; omega⟩
  rw [← Information.avg_const (X := Resets m) (15 / 16 * (m : ℝ)^2)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => live_from_reset hm x) (by positivity)

end HorizonFree.Flow
end
