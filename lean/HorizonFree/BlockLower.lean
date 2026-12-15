import HorizonFree.BlockUpper

/-! Optimal Bellman lower inequalities at the same physical boundaries.
Any specified arm can be reached, and any report can be selected. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

theorem active_lower (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ)
    (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ))
    (b : Fin (A * N m)) :
    (signs e.hg (e.labels (group ℓ hl k i,b))).mean
      (fun y => best e (T-(d m u+1)) (reports e.hu' ℓ hl k i y)) ≤
      best e T (following e.hu' ℓ hl.le k i) := by
  rw [following_active e.hu' ℓ hl]
  obtain ⟨⟨p,a⟩,rfl⟩ := (Fintype.equivFinOfCardEq (arm_card e.hu A)).surjective b
  have ht := tree_lower e ha T _ (arms_ok A u ℓ hl k i) p
  have hb := best_step e (T-d m u) (arms u ℓ hl k i (d m u) le_rfl p) a
  simp only [arms_leaf e.hu e.hu' ℓ hl k i p, reward, nextLaw, ite_self, zero_add,
    mean_push, show T-d m u-1=T-(d m u+1) by omega] at hb
  exact hb.trans ht

theorem report_lower (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ)
    (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ))
    (y : Bits m) (r : Fin m) :
    best e (T - (duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) -
      (d m u+1))) (child e.hu' ℓ hl k i y r) ≤ best e T (reports e.hu' ℓ hl k i y) := by
  have hr := fork_lower e ha T (activeFork ℓ hl k i y)
    (activeLeaf e.hu ℓ hl k i y) r (fun _ _ _ => rfl)
  have hb := line_lower e ha (T-u) _ (actLine_ok e.hu' ℓ hl k i y r A)
  rw [actLine_start e.hu,actLine_end,active_budget e.hu ℓ hl] at hb
  exact hb.trans hr

theorem terminal_lower (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ)
    (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) (r : Fin m) :
    (if 2*W m + offset m (C m) (modeAt m (m^2) i.val) (r.val+1) ≤ T
      then Policy.pay m (r.val+1) (score m k) else 0) ≤
    best e T (following e.hu' (m^2) le_rfl k i) := by
  rw [following_terminal]
  have hr := fork_lower e ha T (lastFork k i) (lastLeaf e.hu k i) r (fun _ _ _ => rfl)
  have hl := line_lower e ha (T-u) _ (lastLine_ok e.hu k i r A)
  let a : Fin A := ⟨0,by omega⟩
  have hb := best_step e (T-u-(terminalWait m u (modeAt m (m^2) i.val) r.val-1))
    (lastLine e.hu k i r _ le_rfl) a
  have hs (n : ℕ) : best e n sink = 0 := by
    obtain ⟨π,hπ⟩ := attain e ha n sink
    exact hπ.symm.trans (sink_zero e π n [])
  rw [(last_pay e.hu k i r e a).1,(last_pay e.hu k i r e a).2,
    mean_point,hs,add_zero] at hb
  simp only [last_budget e.hu] at hb
  exact hb.trans (hl.trans hr)

theorem reset_lower (e : Setup m u A) (ha : 2 ≤ A) :
    Information.avg (fun x : Seed m => best e (initialTime x) (initialRoot x)) ≤
      best e (H m) start := by
  letI : NeZero m := ⟨by have := e.positive; omega⟩
  letI : NeZero (B m) := ⟨by have := B_pos e.positive; omega⟩
  let a : Fin A := ⟨0,by omega⟩
  have hb := best_step e (H m) start a
  have he : step e start a = .quiet (push (uniform (Seed m)) (resetState (m := m) (u := u))) := rfl
  simp only [he,reward,ite_self,zero_add,nextLaw,mean_push] at hb
  rw [← mean_uniform]
  apply le_trans _ hb
  apply Law.mono
  intro x
  have hx := line_lower e ha (H m-1) _ (resetLine_ok A u x)
  rw [resetLine_start,resetLine_end,reset_budget] at hx
  exact hx
end HorizonFree.Blocks
