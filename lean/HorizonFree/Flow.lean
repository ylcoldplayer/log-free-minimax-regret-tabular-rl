import HorizonFree.Kernel

/-!
# Expected live visits under fair signs

The potential starts at an actual layer, mode and score of the kernel.
It follows truthful reports at a fixed context. The weights on live
visits can depend on the group and context. Under uniform resets the
coefficient of each weight is at most the reciprocal of the reset count.
-/

noncomputable section
namespace HorizonFree.Flow

open Size States Finset

abbrev Weights (m : ℕ) := Query.Pair (D m) m → ℝ
abbrev Resets (m : ℕ) := Visits.Reset (B m) m

variable {m ℓ : ℕ} {w v : Weights m}

def nextK (k : Fin (scores m)) (y : Bits m) (j : Fin m) :=
  (score_step k y j).exists.choose

def nextI (hlt : ℓ < m^2) (i : Fin (modeCount m ℓ)) (j : Fin m) :=
  (next_mode (by have := j.isLt; omega) hlt i j).exists.choose

def group (hlt : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) :=
  Fintype.equivFinOfCardEq (group_card m) ⟨⟨ℓ,hlt⟩,i,k⟩

def resetK (x : Resets m) :=
  (score_index (m := m) (k := (x.2.2.val : ℤ) - m)
    (by have := x.2.2.isLt; unfold Policy.Valid; omega)).exists.choose

def resetI (x : Resets m) := (reset_chain x.1 x.2.1).1.exists.choose

theorem nextK_score (k : Fin (scores m)) (y : Bits m) (j : Fin m) :
    score m (nextK k y j) = Policy.step m (score m k) (if y j then 1 else -1) :=
  (score_step k y j).exists.choose_spec

theorem resetK_score (x : Resets m) : score m (resetK x) = (x.2.2.val : ℤ) - m :=
  (score_index (m := m) (k := (x.2.2.val : ℤ) - m)
    (by have := x.2.2.isLt; unfold Policy.Valid; omega)).exists.choose_spec

theorem resetI_mode (x : Resets m) : modeAt m 0 (resetI x).val = B m + x.1.val :=
  (reset_chain x.1 x.2.1).1.exists.choose_spec

def pot (w : Weights m) (ℓ : ℕ) (_h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) : ℝ :=
  if hlt : ℓ < m^2 then
    (if Policy.live m (score m k) then w (group hlt k i,j) else 0) +
      (Kernel.uniform (Bits m)).mean (fun y =>
        pot w (ℓ+1) hlt (nextK k y j) (nextI hlt i j) j)
  else 0
termination_by m^2 - ℓ
decreasing_by omega

def resetPot (w : Weights m) : ℝ :=
  Information.avg fun x : Resets m =>
    pot w 0 (Nat.zero_le _) (resetK x) (resetI x) x.2.1

theorem pot_step (w : Weights m) (hlt : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    pot w ℓ hlt.le k i j =
      (if Policy.live m (score m k) then w (group hlt k i,j) else 0) +
      (Kernel.uniform (Bits m)).mean (fun y =>
        pot w (ℓ+1) hlt (nextK k y j) (nextI hlt i j) j) := by
  rw [pot, dif_pos hlt]

@[simp] theorem pot_end (w : Weights m) (k : Fin (scores m))
    (i : Fin (modeCount m (m^2))) (j : Fin m) :
    pot w (m^2) le_rfl k i j = 0 := by
  rw [pot, dif_neg (lt_irrefl _)]

theorem pot_mono (hw : ∀ x, w x ≤ v x) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    pot w ℓ h k i j ≤ pot v ℓ h k i j := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih =>
    rw [pot_step w h, pot_step v h]
    apply add_le_add
    · split
      · exact hw _
      · exact le_rfl
    · exact Law.mono _ (fun y => ih _ _)

theorem pot_zero (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    pot (fun _ => 0) ℓ h k i j = 0 := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih => simp only [pot_step _ h, ite_self, ih, Law.const, add_zero]

theorem pot_nonneg (hw : ∀ x, 0 ≤ w x) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    0 ≤ pot w ℓ h k i j := by
  rw [← pot_zero ℓ h k i j]
  exact pot_mono hw ℓ h k i j

theorem pot_const_le (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    pot (fun _ => 1) ℓ h k i j ≤ ((m^2 - ℓ : ℕ) : ℝ) := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih =>
    rw [pot_step _ h, show m^2 - ℓ = 1 + (m^2 - (ℓ+1)) by omega, Nat.cast_add, Nat.cast_one]
    apply add_le_add
    · split <;> norm_num
    · exact ((Kernel.uniform (Bits m)).mono (fun y => ih (nextK k y j) _)).trans
        (Law.const _ _).le

theorem pot_frozen (w : Weights m) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m)
    (hd : ¬ Policy.live m (score m k)) : pot w ℓ h k i j = 0 := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih =>
    have hz (y : Bits m) : pot w (ℓ+1) h (nextK k y j) (nextI h i j) j = 0 := by
      apply ih
      rw [nextK_score, Policy.step, if_neg hd, add_zero]
      exact hd
    simp only [pot_step _ h, if_neg hd, hz, Law.const, add_zero]

variable {Ω : Type*} [Fintype Ω]

private theorem mean_add (p : Law Ω) (f g : Ω → ℝ) :
    p.mean (fun ω => f ω + g ω) = p.mean f + p.mean g := by
  simp only [Law.mean, mul_add, sum_add_distrib]

private theorem mean_mul (p : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    p.mean (fun ω => a * f ω) = a * p.mean f := by
  simp only [Law.mean, mul_sum, mul_left_comm a]

theorem pot_add (w v : Weights m) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    pot (fun x => w x + v x) ℓ h k i j = pot w ℓ h k i j + pot v ℓ h k i j := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih =>
    simp only [pot_step _ h, ih, mean_add]
    split <;> ring

theorem pot_mul (a : ℝ) (w : Weights m) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    pot (fun x => a * w x) ℓ h k i j = a * pot w ℓ h k i j := by
  induction h using Nat.decreasingInduction generalizing k with
  | self => simp
  | of_succ ℓ h ih =>
    simp only [pot_step _ h, ih, mean_mul]
    split <;> ring

omit [Fintype Ω] in
theorem pot_sum (s : Finset Ω) (f : Ω → Weights m) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    (∑ a ∈ s, pot (f a) ℓ h k i j) = pot (fun x => ∑ a ∈ s, f a x) ℓ h k i j := by
  classical
  induction s using Finset.induction with
  | empty => simp [pot_zero]
  | @insert a s ha ih => simp only [sum_insert ha, ih, pot_add]

theorem pot_mean (p : Law Ω) (f : Ω → Weights m) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    p.mean (fun a => pot (f a) ℓ h k i j) = pot (fun x => p.mean (fun a => f a x)) ℓ h k i j := by
  unfold Law.mean
  simp_rw [← pot_mul]
  exact pot_sum univ (fun a x => p.p a * f a x) ℓ h k i j

theorem reset_zero (m : ℕ) : resetPot (m := m) (fun _ => 0) = 0 := by
  simp [resetPot, Information.avg, pot_zero]

theorem reset_mono (hw : ∀ x, w x ≤ v x) : resetPot w ≤ resetPot v :=
  div_le_div_of_nonneg_right
    (sum_le_sum (fun x _ => pot_mono hw 0 (Nat.zero_le _) (resetK x) (resetI x) x.2.1))
    (by positivity)

theorem reset_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ resetPot w := by
  rw [← reset_zero m]
  exact reset_mono hw

theorem reset_add (w v : Weights m) :
    resetPot (fun x => w x + v x) = resetPot w + resetPot v := by
  simp only [resetPot, pot_add, Information.avg_add]

theorem reset_mul (a : ℝ) (w : Weights m) :
    resetPot (fun x => a * w x) = a * resetPot w := by
  simp only [resetPot, pot_mul, Information.avg_mul]

omit [Fintype Ω] in
theorem reset_sum (s : Finset Ω) (f : Ω → Weights m) :
    (∑ a ∈ s, resetPot (f a)) = resetPot (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [reset_zero]
  | @insert a s ha ih => simp only [sum_insert ha, ih, reset_add]

theorem reset_mean (p : Law Ω) (f : Ω → Weights m) :
    p.mean (fun a => resetPot (f a)) = resetPot (fun x => p.mean (fun a => f a x)) := by
  unfold Law.mean
  simp_rw [← reset_mul]
  exact reset_sum univ (fun a x => p.p a * f a x)
