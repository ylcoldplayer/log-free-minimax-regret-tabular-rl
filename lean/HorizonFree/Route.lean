import HorizonFree.Bellman

/-! Deterministic binary trees of zero-reward steps. A chain is the special
case in which the state ignores its binary address. -/
noncomputable section
namespace HorizonFree.Blocks
open Kernel Clock States Size Finset
open scoped Classical

variable {m u A : ℕ} {J : Type} [Fintype J]

abbrev Nodes (m u n : ℕ) := (j : ℕ) → j ≤ n → Bits j → State m u

variable {n : ℕ}

def TreeOK (A : ℕ) (v : Nodes m u n) :=
  ∀ (j : ℕ) (hj : j < n) (p : Bits j) (e : Setup m u A) (a : Fin A),
  step e (v j hj.le p) a = .quiet (point (v (j+1) hj (appendBit p (bit a))))

theorem tree_upper (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A)
    (T : ℕ) (h : Hist m u A) (v : Nodes m u n) (hv : TreeOK A v) :
    ∃ p : Bits n, ∃ h' : Hist m u A, WVal c w π T h (v 0 (Nat.zero_le _) Fin.elim0) ≤
      WVal c w π (T-n) h' (v n le_rfl p) := by
  suffices aux : ∀ (t j : ℕ) (he : j + t = n) (p : Bits j) (T : ℕ) (h : Hist m u A),
      ∃ q : Bits n, ∃ h' : Hist m u A, WVal c w π T h (v j (by omega) p) ≤
        WVal c w π (T-t) h' (v n le_rfl q) from aux n 0 (by omega) Fin.elim0 T h
  intro t
  induction t with
  | zero =>
    intro j he p T h
    rw [Nat.add_zero] at he
    subst j
    exact ⟨p,h,le_rfl⟩
  | succ t ih =>
    intro j he p T h
    have hj : j < n := by omega
    obtain ⟨a,ha⟩ := WVal_quiet c w π T h (v j hj.le p)
      (fun a => v (j+1) hj (appendBit p (bit a))) (hv j hj p)
    obtain ⟨q,h',hq⟩ := ih (j+1) (by omega) (appendBit p (bit a)) (T-1) _
    exact ⟨q,h', by rw [show T-(t+1) = T-1-t by omega]; exact ha.trans hq⟩

def cut {n j : ℕ} (q : Bits n) (hj : j ≤ n) : Bits j :=
  fun x => q ⟨x.val, lt_of_lt_of_le x.isLt hj⟩

theorem append_cut (ha : 2 ≤ A) (q : Bits n) (j : ℕ) (hj : j < n) :
    ∃ a : Fin A, appendBit (cut q hj.le) (bit a) = cut q (Nat.succ_le_of_lt hj) := by
  refine ⟨if q ⟨j,hj⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩,?_⟩
  funext x
  by_cases hx : x.val < j
  · simp [appendBit, cut, hx]
  · have xe : x.val = j := by omega
    have hw : cut q (Nat.succ_le_of_lt hj) x = q ⟨j,hj⟩ :=
      congrArg q (Fin.ext xe)
    rw [hw,appendBit,dif_neg hx]
    cases q ⟨j,hj⟩ <;> simp [bit]

theorem tree_lower (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ)
    (v : Nodes m u n) (hv : TreeOK A v) (q : Bits n) :
    best e (T-n) (v n le_rfl q) ≤ best e T (v 0 (Nat.zero_le _) Fin.elim0) := by
  have aux (j : ℕ) (hj : j ≤ n) :
      best e (T-j) (v j hj (cut q hj)) ≤ best e T (v 0 (Nat.zero_le _) Fin.elim0) := by
    induction j with
    | zero =>
      rw [show cut q hj = Fin.elim0 by funext x; exact Fin.elim0 x]
      exact le_rfl
    | succ j ih =>
      obtain ⟨a,hbit⟩ := append_cut ha q j hj
      have hx := hv j hj (cut q (by omega)) e a
      rw [hbit] at hx
      rw [show T-(j+1)=T-j-1 by omega]
      exact (best_quiet e (T-j) _ a _ hx).trans (ih (by omega))
  exact aux n le_rfl

abbrev Line (m u n : ℕ) := (j : ℕ) → j ≤ n → State m u
def LineOK (A : ℕ) (v : Line m u n) :=
  ∀ (j : ℕ) (hj : j < n) (e : Setup m u A) (a : Fin A),
  step e (v j hj.le) a = .quiet (point (v (j+1) hj))

theorem line_upper (c : J → Setup m u A) (w : J → ℝ) (π : Agent m u A)
    (T : ℕ) (h : Hist m u A) (v : Line m u n) (hv : LineOK A v) :
    ∃ h' : Hist m u A, WVal c w π T h (v 0 (Nat.zero_le _)) ≤
      WVal c w π (T-n) h' (v n le_rfl) :=
  (tree_upper c w π T h (fun j hj _ => v j hj) (fun j hj _ => hv j hj)).choose_spec

theorem line_lower (e : Setup m u A) (ha : 2 ≤ A) (T : ℕ)
    (v : Line m u n) (hv : LineOK A v) :
    best e (T-n) (v n le_rfl) ≤ best e T (v 0 (Nat.zero_le _)) :=
  tree_lower e ha T (fun j hj _ => v j hj) (fun j hj _ => hv j hj) (fun _ => false)
end HorizonFree.Blocks
