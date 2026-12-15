import HorizonFree.Route

/-! The actual binary trees and their endpoint encodings. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

def arms (u : ℕ) (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) :
    Nodes m u (d m u) :=
  fun j hj p => activeNode ⟨ℓ,hl⟩ k i (.inl ⟨⟨j, Nat.lt_succ_of_le hj⟩,p⟩)

theorem arms_ok (A u : ℕ) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) : TreeOK A (arms u ℓ hl k i) := by
  intro j hj p e a
  change armStep e ⟨ℓ,hl⟩ k i a ⟨⟨j,_⟩,p⟩ = _
  dsimp only [armStep]
  rw [dif_pos hj]
  rfl

theorem arms_leaf (hu : m = 2^u) (hu' : 0 < u) (ℓ : ℕ) (hl : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (p : Bits (d m u))
    (e : Setup m u A) (a : Fin A) :
    step e (arms u ℓ hl k i (d m u) le_rfl p) a =
      .quiet (push (signs e.hg (e.labels (group ℓ hl k i,
        Fintype.equivFinOfCardEq (arm_card hu A) (p,a)))) (reports hu' ℓ hl k i)) := by
  change armStep e ⟨ℓ,hl⟩ k i a ⟨⟨d m u,_⟩,p⟩ = _
  dsimp only [armStep]
  rw [dif_neg (Nat.lt_irrefl _)]
  rfl

def leafCode (hu : m = 2^u) : Bits u ≃ Fin m :=
  Fintype.equivFinOfCardEq ((bits_card u).trans hu.symm)

def forks (hu : m = 2^u) (node : Prefixes u → State m u) (leaf : Fin m → State m u) :
    Nodes m u u :=
  fun j hj p => if hj' : j < u then node ⟨⟨j,hj'⟩,p⟩
    else leaf (Fintype.equivFinOfCardEq
      (show Fintype.card (Bits j) = m by rw [bits_card, show j = u by omega, ← hu]) p)

theorem forks_ok (hu : m = 2^u) (node : Prefixes u → State m u) (leaf : Fin m → State m u)
    (ok : ∀ (v : Prefixes u) (e : Setup m u A) (a : Fin A),
      step e (node v) a = .quiet (point (reportStep hu a v node leaf))) :
    TreeOK A (forks hu node leaf) := by
  intro j hj p e a
  unfold forks
  rw [dif_pos hj,ok]
  rfl

theorem forks_start (hu : m = 2^u) (hu' : 0 < u) (node : Prefixes u → State m u)
    (leaf : Fin m → State m u) :
    forks hu node leaf 0 (Nat.zero_le _) Fin.elim0 = node (reportRoot hu') := by
  rw [forks,dif_pos hu']
  rfl

theorem forks_end (hu : m = 2^u) (node : Prefixes u → State m u)
    (leaf : Fin m → State m u) (p : Bits u) :
    forks hu node leaf u le_rfl p = leaf (leafCode hu p) := by
  rw [forks,dif_neg (Nat.lt_irrefl _)]
  rfl

theorem fork_upper (hu : m = 2^u) (hu' : 0 < u)
    (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A) (T : ℕ) (h : Hist m u A)
    (node : Prefixes u → State m u) (leaf : Fin m → State m u)
    (ok : ∀ (v : Prefixes u) (e : Setup m u A) (a : Fin A),
      step e (node v) a = .quiet (point (reportStep hu a v node leaf))) :
    ∃ r, ∃ h', WVal c w π T h (node (reportRoot hu')) ≤ WVal c w π (T-u) h' (leaf r) := by
  obtain ⟨p,h',h₁⟩ := tree_upper c w π T h _ (forks_ok hu node leaf ok)
  rw [forks_start hu hu',forks_end] at h₁
  exact ⟨_,h',h₁⟩

theorem fork_lower (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ)
    (node : Prefixes u → State m u) (leaf : Fin m → State m u) (r : Fin m)
    (ok : ∀ (v : Prefixes u) (e' : Setup m u A) (a : Fin A),
      step e' (node v) a = .quiet (point (reportStep e.hu a v node leaf))) :
    best e (T-u) (leaf r) ≤ best e T (node (reportRoot e.hu')) := by
  obtain ⟨p,hp⟩ := (leafCode e.hu).surjective r
  have h₁ := tree_lower e ha T _ (forks_ok e.hu node leaf ok) p
  rw [forks_start e.hu e.hu',forks_end,hp] at h₁
  exact h₁

def activeFork (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) (y : Bits m) (v : Prefixes u) : State m u :=
  activeNode ⟨ℓ,hl⟩ k i (.inr (y,.inl v))

def activeLeaf (hu : m = 2^u) (ℓ : ℕ) (hl : ℓ < m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) (y : Bits m) (r : Fin m) : State m u :=
  activeNode ⟨ℓ,hl⟩ k i (.inr (y,.inr ⟨r,⟨0,(active_chain hu hl i r).1⟩⟩))

def lastFork (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) (v : Prefixes u) :
    State m u := terminalNode k i (.inl v)
def lastLeaf (hu : m = 2^u) (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) (r : Fin m) :
    State m u := terminalNode k i (.inr ⟨r,⟨0,(terminal_chain hu i r).1⟩⟩)
end HorizonFree.Blocks
