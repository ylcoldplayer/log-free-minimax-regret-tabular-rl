import HorizonFree.BlockLines

/-! One common action choice across all hidden tables, selected by the
weighted Bellman inequality. The continuation after a row is allowed to
depend on that row. The chosen history includes all intervening forced steps. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

theorem sink_zero (e : Setup m u A) (π : Agent m u A) (T : ℕ) (h : Hist m u A) :
    V e π T h sink = 0 := by
  induction T generalizing h with
  | zero => exact V_zero _ _ _ _
  | succ T ih =>
    rw [V_step]
    have he : QV e π (T+1) h sink = (fun _ => 0) := by
      funext a
      rw [QV, show step e sink a = .quiet (point sink) by rfl]
      simp only [nextLaw, reward, ite_self, zero_add, mean_point, Nat.succ_sub_one, ih]
    rw [he,Law.const]

theorem active_upper (hu : m = 2^u) (hu' : 0 < u) (_ha : 2 ≤ A)
    (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A)
    (T : ℕ) (h : Hist m u A) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) :
    ∃ b : Fin (A * N m), ∃ h' : Hist m u A,
      WVal c w π T h (following hu' ℓ hl.le k i) ≤
      ∑ y : Bits m, WVal c (fun j => w j *
        (signs (c j).hg ((c j).labels (group ℓ hl k i,b))).p y)
        π (T-(d m u+1)) h' (reports hu' ℓ hl k i y) := by
  rw [following_active hu' ℓ hl]
  obtain ⟨p,h₁,hp⟩ := tree_upper c w π T h _ (arms_ok A u ℓ hl k i)
  obtain ⟨a,ha⟩ := WVal_choice c w π (T-d m u) h₁ (arms u ℓ hl k i (d m u) le_rfl p)
  refine ⟨Fintype.equivFinOfCardEq (arm_card hu A) (p,a),
    (arms u ℓ hl k i (d m u) le_rfl p,a)::h₁, hp.trans (ha.trans_eq ?_)⟩
  simp only [QV,arms_leaf hu hu' ℓ hl k i p, reward, nextLaw, ite_self, zero_add,
    mean_push]
  simp only [WVal, Law.mean, mul_sum, mul_assoc, show T-d m u-1=T-(d m u+1) by omega]
  exact sum_comm

theorem report_upper (hu : m = 2^u) (hu' : 0 < u) (_ha : 2 ≤ A)
    (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A)
    (T : ℕ) (h : Hist m u A) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (y : Bits m) :
    ∃ r : Fin m, ∃ h' : Hist m u A,
      WVal c w π T h (reports hu' ℓ hl k i y) ≤
      WVal c w π (T - (duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) -
        (d m u+1))) h' (child hu' ℓ hl k i y r) := by
  obtain ⟨r,h₁,hr⟩ := fork_upper hu hu' c w π T h
    (activeFork ℓ hl k i y) (activeLeaf hu ℓ hl k i y) (fun _ _ _ => rfl)
  obtain ⟨h₂,hb⟩ := line_upper c w π (T-u) h₁ _ (actLine_ok hu' ℓ hl k i y r A)
  rw [actLine_start hu,actLine_end,active_budget hu ℓ hl] at hb
  exact ⟨r,h₂,hr.trans hb⟩

theorem terminal_upper (hu : m = 2^u) (hu' : 0 < u) (_ha : 2 ≤ A)
    (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A)
    (T : ℕ) (h : Hist m u A) (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) :
    ∃ r : Fin m, WVal c w π T h (following hu' (m^2) le_rfl k i) ≤
      ∑ j, w j * (if 2*W m + offset m (C m) (modeAt m (m^2) i.val) (r.val+1) ≤ T
        then Policy.pay m (r.val+1) (score m k) else 0) := by
  rw [following_terminal]
  obtain ⟨r,h₁,hr⟩ := fork_upper hu hu' c w π T h
    (lastFork k i) (lastLeaf hu k i) (fun _ _ _ => rfl)
  obtain ⟨h₂,hb⟩ := line_upper c w π (T-u) h₁ _ (lastLine_ok hu k i r A)
  obtain ⟨a,ha⟩ := WVal_choice c w π
    (T-u-(terminalWait m u (modeAt m (m^2) i.val) r.val-1)) h₂ (lastLine hu k i r _ le_rfl)
  refine ⟨r,hr.trans (hb.trans (ha.trans_eq ?_))⟩
  refine sum_congr rfl (fun j _ => ?_)
  rw [QV,(last_pay hu k i r (c j) a).1,(last_pay hu k i r (c j) a).2,
    mean_point, sink_zero, add_zero]
  simp only [last_budget hu]

theorem reset_upper (hu : m = 2^u) (_hu' : 0 < u) (_ha : 2 ≤ A)
    (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A) :
    ∃ f : Seed m → Hist m u A, WVal c w π (H m) [] start ≤
      Information.avg (fun x : Seed m =>
        WVal c w π (initialTime x) (f x) (initialRoot x)) := by
  have hm : 1 ≤ m := hu ▸ Nat.pow_pos (by decide : 0 < 2)
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero (B m) := ⟨by have := B_pos hm; omega⟩
  obtain ⟨a,ha⟩ := WVal_choice c w π (H m) [] start
  choose f hf using fun x : Seed m => line_upper c w π (H m-1) [(start,a)] _ (resetLine_ok A u x)
  refine ⟨f, ha.trans ?_⟩
  have he (j : J) : step (c j) start a =
      .quiet (push (uniform (Seed m)) (resetState (m := m) (u := u))) := rfl
  simp only [QV,he,reward,ite_self,zero_add,nextLaw,mean_push]
  rw [mean_exchange,← mean_uniform]
  apply Law.mono
  intro x
  have hx := hf x
  rw [resetLine_start, resetLine_end, reset_budget] at hx
  exact hx
end HorizonFree.Blocks
