import HorizonFree.Trajectories

/-! Decision boundaries of the physical kernel, indexed by actual state coordinates. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

abbrev Hist (m u A : ℕ) := History (State m u) A
abbrev Agent (m u A : ℕ) := Plan (State m u) A
abbrev Seed (m : ℕ) := Visits.Reset (B m) m

def V (e : Setup m u A) (π : Agent m u A) (T : ℕ) (h : Hist m u A) (s : State m u) :=
  evaluate sink (step e) π T h s id

def WVal (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A) (T : ℕ)
    (h : Hist m u A) (s : State m u) := ∑ j, w j * V (c j) π T h s

def Q (e : Setup m u A) (F : State m u → ℝ) (s : State m u) (a : Fin A) :=
  reward (step e s a) + (nextLaw sink (step e s a)).mean F

def best (e : Setup m u A) : ℕ → State m u → ℝ
  | 0, _ => 0
  | T+1, s => if h : 0 < A then
      univ.sup' ⟨⟨0,h⟩,mem_univ _⟩ (Q e (best e T) s) else 0

def group (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) :=
  Fintype.equivFinOfCardEq (group_card m) ⟨⟨ℓ,hl⟩,i,k⟩

def reports (hu' : 0 < u) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (y : Bits m) : State m u :=
  activeNode ⟨ℓ,hl⟩ k i (.inr (y,.inl (reportRoot hu')))

def nextK (k : Fin (scores m)) (y : Bits m) (r : Fin m) : Fin (scores m) :=
  (score_step k y r).exists.choose

def nextI (ℓ : ℕ) (hl : ℓ < m^2) (i : Fin (modeCount m ℓ)) (r : Fin m) :
    Fin (modeCount m (ℓ+1)) :=
  (next_mode (by have := r.isLt; omega) hl i r).exists.choose

def child (hu' : 0 < u) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (y : Bits m) (r : Fin m) : State m u :=
  following hu' (ℓ+1) hl (nextK k y r) (nextI ℓ hl i r)

def resetK (x : Seed m) : Fin (scores m) :=
  (score_index (m := m) (k := (x.2.2.val:ℤ) - m)
    (by have := x.2.2.isLt; unfold Policy.Valid; omega)).exists.choose
def resetI (x : Seed m) : Fin (modeCount m 0) := (reset_chain x.1 x.2.1).1.exists.choose
def initialTime (x : Seed m) :=
  2 * W m * (m^2+1) + offset m 2 (B m+x.1.val) (x.2.1.val+1)
def initialRoot (x : Seed m) : State m u :=
  armRoot ⟨0,Nat.pow_pos (by have := x.2.1.isLt; omega)⟩ (resetK x) (resetI x)

theorem following_active (hu' : 0 < u) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) :
    following hu' ℓ hl.le k i = armRoot ⟨ℓ,hl⟩ k i := by simp [following,hl]

theorem following_terminal (hu' : 0 < u) (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) :
    following hu' (m^2) le_rfl k i = terminalNode k i (.inl (reportRoot hu')) := by
  simp [following]

theorem initial_following (hu' : 0 < u) (x : Seed m) :
    initialRoot (u := u) x = following hu' 0 (Nat.zero_le _) (resetK x) (resetI x) :=
  (following_active hu' 0 (Nat.pow_pos (by have := x.2.1.isLt; omega)) _ _).symm
end HorizonFree.Blocks
