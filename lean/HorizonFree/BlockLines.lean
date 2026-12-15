import HorizonFree.BlockTrees

/-! Forced reset, active, and terminal chains of the actual kernel. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

def resetLine (x : Seed m) : Line m u (resetWait m x.1.val x.2.1.val) :=
  fun j _ => if hj : j < resetWait m x.1.val x.2.1.val
    then .inr (.inl (x.2.2,⟨x.1,x.2.1,⟨j,hj⟩⟩)) else initialRoot x

theorem resetLine_ok (A u : ℕ) (x : Seed m) : LineOK A (resetLine (u := u) x) := by
  intro j hj e a
  unfold resetLine
  rw [dif_pos hj]
  dsimp only [step, resetStep]
  by_cases he : j + 1 < resetWait m x.1.val x.2.1.val
  · simp only [dif_pos he]
  · simp only [dif_neg he]
    rfl

theorem resetLine_start (u : ℕ) (x : Seed m) :
    resetLine (u := u) x 0 (Nat.zero_le _) = resetState x := by
  rw [resetLine, dif_pos (lt_of_le_of_lt (Nat.zero_le _) (reset_chain x.1 x.2.1).2.1)]
  rfl

theorem resetLine_end (u : ℕ) (x : Seed m) : resetLine (u := u) x _ le_rfl = initialRoot x := by
  rw [resetLine, dif_neg (Nat.lt_irrefl _)]

theorem reset_budget (x : Seed m) :
    H m - 1 - resetWait m x.1.val x.2.1.val = initialTime x := by
  have h := (reset_chain x.1 x.2.1).2.2.2
  unfold initialTime
  omega

section Active
variable (hu : m = 2^u) (hu' : 0 < u) (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m))
   (i : Fin (modeCount m ℓ)) (y : Bits m) (r : Fin m)

def actLine (hu' : 0 < u) (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) (y : Bits m) (r : Fin m) :
    Line m u (activeWait m u (spacing m ℓ) (modeAt m ℓ i.val) r.val) :=
  fun j _ => if hj : j < activeWait m u (spacing m ℓ) (modeAt m ℓ i.val) r.val
    then activeNode ⟨ℓ,hl⟩ k i (.inr (y,.inr ⟨r,⟨j,hj⟩⟩)) else child hu' ℓ hl k i y r

theorem actLine_ok (A : ℕ) : LineOK A (actLine hu' ℓ hl k i y r) := by
  intro j hj e a
  unfold actLine
  rw [dif_pos hj]
  dsimp only [activeNode, step, activeStep]
  by_cases he : j + 1 < activeWait m u (spacing m ℓ) (modeAt m ℓ i.val) r.val
  · simp only [dif_pos he]
  · simp only [dif_neg he]
    rfl

theorem actLine_start :
    actLine hu' ℓ hl k i y r 0 (Nat.zero_le _) = activeLeaf hu ℓ hl k i y r := by
  rw [actLine, dif_pos (active_chain hu hl i r).1]
  rfl

theorem actLine_end : actLine hu' ℓ hl k i y r _ le_rfl = child hu' ℓ hl k i y r := by
  rw [actLine,dif_neg (Nat.lt_irrefl _)]

include hu hl in
theorem active_budget (T : ℕ) :
    T - u - activeWait m u (spacing m ℓ) (modeAt m ℓ i.val) r.val =
      T - (duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) - (d m u+1)) := by
  have := (active_chain hu hl i r).2.2
  omega
end Active

section Last
variable (hu : m = 2^u) (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) (r : Fin m)

def lastLine (hu : m = 2^u) (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) (r : Fin m) :
    Line m u (terminalWait m u (modeAt m (m^2) i.val) r.val - 1) :=
  fun j hj => terminalNode k i (.inr ⟨r,⟨j,by have := (terminal_chain hu i r).1; omega⟩⟩)

theorem lastLine_ok (A : ℕ) : LineOK A (lastLine hu k i r) := by
  intro j hj e a
  have he : j + 1 < terminalWait m u (modeAt m (m^2) i.val) r.val := by omega
  dsimp only [lastLine,terminalNode,step,terminalStep]
  rw [dif_pos he]

theorem last_pay (e : Setup m u A) (a : Fin A) :
    reward (step e (lastLine hu k i r _ le_rfl) a) =
      Policy.pay m (r.val+1) (score m k) ∧
    nextLaw sink (step e (lastLine hu k i r _ le_rfl) a) = point sink := by
  have he : ¬ terminalWait m u (modeAt m (m^2) i.val) r.val - 1 + 1 <
      terminalWait m u (modeAt m (m^2) i.val) r.val := by omega
  dsimp only [lastLine,terminalNode,step,terminalStep]
  rw [dif_neg he]
  exact ⟨rfl,rfl⟩

include hu in
theorem last_budget (T : ℕ) :
    0 < T - u - (terminalWait m u (modeAt m (m^2) i.val) r.val - 1) ↔
      2*W m + offset m (C m) (modeAt m (m^2) i.val) (r.val+1) ≤ T := by
  have := (terminal_chain hu i r).2.2
  have := (terminal_chain hu i r).1
  omega
end Last
end HorizonFree.Blocks
