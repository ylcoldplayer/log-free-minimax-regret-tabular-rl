import HorizonFree.Size
import HorizonFree.Visits
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
A finite type for the state set used in the proof of lem:size. The arm nodes
are binary prefixes through depth d. Report leaves are the initial states
of the waiting chains. The two singleton states are indexed by Bool. The
cardinality proofs here concern the states, not the stochastic kernel.
-/
namespace HorizonFree.States

open HorizonFree.Clock HorizonFree.Size Finset

abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Prefixes (d : ℕ) := Σ h : Fin d, Bits h.val

def d (m u : ℕ) := 8 * depth m (C m) u

def activeWait (m u c b i : ℕ) :=
  duration m (C m) c b (i+1) - (d m u + u + 1)

def terminalWait (m u b i : ℕ) := 2*W m + offset m (C m) b (i+1) - u
def resetWait (m i j : ℕ) := 2*W m - offset m 2 (B m+i) (j+1)

abbrev Active (m u c b : ℕ) :=
  Prefixes (d m u + 1) ⊕ Bits m ×
    (Prefixes u ⊕ Σ i : Fin m, Fin (activeWait m u c b i.val))

abbrev Terminal (m u b : ℕ) :=
  Prefixes u ⊕ Σ i : Fin m, Fin (terminalWait m u b i.val)

abbrev Reset (m : ℕ) :=
  Fin (2*m+1) × (Σ i : Fin (B m), Σ j : Fin m, Fin (resetWait m i.val j.val))

abbrev AtLayer (m u ℓ : ℕ) :=
  Fin (scores m) × (Σ i : Fin (modeCount m ℓ),
    Active m u (spacing m ℓ) (modeAt m ℓ i.val))

abbrev Final (m u : ℕ) :=
  Fin (scores m) × (Σ i : Fin (modeCount m (m^2)), Terminal m u (modeAt m (m^2) i.val))

abbrev State (m u : ℕ) :=
  Bool ⊕ Reset m ⊕ Final m u ⊕ Σ ℓ : Fin (m^2), AtLayer m u ℓ.val

abbrev Group (m : ℕ) := Σ ℓ : Fin (m^2), Fin (modeCount m ℓ.val) × Fin (scores m)

variable {m u ℓ c b n : ℕ}

theorem bits_card (d : ℕ) : Fintype.card (Bits d) = 2^d := by
  simp [Bits]



theorem indexed_card (k : ℕ) (T : ℕ → Type) [∀ i, Fintype (T i)]
    (f : ℕ → ℕ) (h : ∀ i, Fintype.card (T i) = f i) :
    Fintype.card (Σ i : Fin k, T i.val) = ∑ i ∈ range k, f i := by
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => h i.val)

theorem prefix_card (d : ℕ) : Fintype.card (Prefixes d) = 2^d - 1 := by
  unfold Prefixes
  rw [indexed_card d Bits _ bits_card]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, Nat.pow_succ, ih]
    have : 0 < 2^d := Nat.pow_pos (by decide)
    omega

theorem arm_card (hu : m = 2^u) (A : ℕ) :
    Fintype.card (Bits (d m u) × Fin A) = A * N m := by
  rw [Fintype.card_prod, bits_card, Fintype.card_fin, Nat.mul_comm]
  rw [show N m = 2^(d m u) from (tree_depths hu).1]

theorem group_card (m : ℕ) : Fintype.card (Group m) = D m := by
  unfold Group D
  apply indexed_card (m^2) (fun ℓ => Fin (modeCount m ℓ) × Fin (scores m))
  intro i
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem active_card (hu : m = 2^u) (c b : ℕ) :
    Fintype.card (Active m u c b) = active m u c b := by
  unfold Active
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sum,
    prefix_card, bits_card, prefix_card, Nat.pow_succ, Nat.mul_comm (2^d m u),
    ← (show N m = 2^(d m u) from (tree_depths hu).1), ← hu]
  rw [indexed_card m (fun i => Fin (activeWait m u c b i)) (activeWait m u c b)
    (fun i => Fintype.card_fin _)]
  rfl

theorem terminal_card (hu : m = 2^u) (b : ℕ) :
    Fintype.card (Terminal m u b) = terminal m u b := by
  unfold Terminal
  rw [Fintype.card_sum, prefix_card, ← hu]
  rw [indexed_card m (fun i => Fin (terminalWait m u b i)) (terminalWait m u b)
    (fun i => Fintype.card_fin _)]
  rfl

theorem reset_card (m : ℕ) : Fintype.card (Reset m) = reset m := by
  unfold Reset
  rw [Fintype.card_prod, Fintype.card_fin]
  exact congrArg (fun x => (2*m+1)*x)
    (indexed_card (B m) (fun i => Σ j : Fin m, Fin (resetWait m i j.val))
      (fun i => ∑ j ∈ range m, resetWait m i j)
      (fun i => indexed_card m (fun j => Fin (resetWait m i j)) (resetWait m i)
        (fun j => Fintype.card_fin _)))

theorem active_layer_card (hu : m = 2^u) (ℓ : ℕ) :
    Fintype.card (AtLayer m u ℓ) = activeLayer m u ℓ := by
  unfold AtLayer
  rw [Fintype.card_prod, Fintype.card_fin]
  exact congrArg (fun x => scores m * x)
    (indexed_card (modeCount m ℓ) (fun i => Active m u (spacing m ℓ) (modeAt m ℓ i))
      (fun i => active m u (spacing m ℓ) (modeAt m ℓ i)) (fun _ => active_card hu _ _))

theorem final_card (hu : m = 2^u) : Fintype.card (Final m u) = lastLayer m u := by
  unfold Final
  rw [Fintype.card_prod, Fintype.card_fin]
  exact congrArg (fun x => scores m * x)
    (indexed_card (modeCount m (m^2)) (fun i => Terminal m u (modeAt m (m^2) i))
      (fun i => terminal m u (modeAt m (m^2) i)) (fun _ => terminal_card hu _))

theorem state_card (hu : m = 2^u) : Fintype.card (State m u) = S m u := by
  unfold State
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_bool,
    reset_card, final_card hu, indexed_card (m^2) (AtLayer m u) (activeLayer m u)
      (active_layer_card hu), S]
  omega

theorem cvar_state_card (hu : m = 2^u) :
    Fintype.card (Option (State m u)) = S m u + 1 := by
  rw [Fintype.card_option, state_card hu]

/-- Every allowable mode has exactly one index in the disjoint union. -/
theorem mode_index (hm : 1 ≤ m) (hℓ : ℓ ≤ m^2)
    (h : Layer m (C m) (spacing m ℓ) b n) :
    ∃! i : Fin (modeCount m ℓ), modeAt m ℓ i.val = b := by
  have lb : B m ≤ b + 2*m*spacing m ℓ := h.lower
  have ub : b < 2*B m := h.upper
  have hb := mode_bound hm hℓ
  refine ⟨⟨b - (B m - 2*m*spacing m ℓ), by unfold modeCount; omega⟩, ?_, ?_⟩
  · unfold modeAt
    dsimp only
    omega
  · intro i hi
    apply Fin.ext
    unfold modeAt at hi
    dsimp only
    omega

theorem active_mode (hm : 1 ≤ m) (hℓ : ℓ < m^2) (i : Fin (modeCount m ℓ)) :
    Layer m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (m^2-ℓ-1+1) := by
  rw [show m^2-ℓ-1+1 = m^2-ℓ by omega]
  exact mode_layer hm hℓ.le i.isLt

theorem valid_report (r : Fin m) : valid m (r.val+1) := ⟨by omega, r.isLt⟩

theorem next_mode (hm : 1 ≤ m) (hℓ : ℓ < m^2) (i : Fin (modeCount m ℓ)) (r : Fin m) :
    ∃! j : Fin (modeCount m (ℓ+1)), modeAt m (ℓ+1) j.val =
      shift m (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) := by
  have h := ((active_mode hm hℓ i).update (valid_report r)).2
  have he : advance m (spacing m ℓ) = spacing m (ℓ+1) := by
    unfold advance spacing
    rw [Nat.pow_succ]
    ring
  rw [he] at h
  exact mode_index hm hℓ h

theorem depths (hu : m = 2^u) : d m u + u + 1 < W m := (tree_depths hu).2

theorem active_chain (hu : m = 2^u) (hℓ : ℓ < m^2) (i : Fin (modeCount m ℓ)) (r : Fin m) :
    let c := spacing m ℓ
    let b := modeAt m ℓ i.val
    let w := activeWait m u c b r.val
    0 < w ∧ w < 3 * W m ∧ d m u + 1 + u + w = duration m (C m) c b (r.val+1) := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  have h := active_mode hm hℓ i
  have hb : 2*W m ≤ duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) ∧
      duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) < 3*W m :=
    h.duration_bounds (valid_report r)
  have hd := depths hu
  dsimp only [activeWait]
  omega

theorem terminal_chain (hu : m = 2^u) (i : Fin (modeCount m (m^2))) (r : Fin m) :
    let b := modeAt m (m^2) i.val
    let w := terminalWait m u b r.val
    0 < w ∧ w < 3 * W m ∧ u + w = 2*W m + offset m (C m) b (r.val+1) := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  have h := mode_layer hm (le_refl (m^2)) i.isLt
  have hb : offset m (C m) (modeAt m (m^2) i.val) (r.val+1) < W m :=
    h.offset_lt_width (valid_report r)
  have hd := depths hu
  dsimp only [terminalWait]
  omega

theorem reset_chain (i : Fin (B m)) (p : Fin m) :
    (∃! j : Fin (modeCount m 0), modeAt m 0 j.val = B m + i.val) ∧
    W m < resetWait m i.val p.val ∧ resetWait m i.val p.val ≤ 2*W m ∧
    1 + resetWait m i.val p.val +
      (2*W m*(m^2+1) + offset m 2 (B m+i.val) (p.val+1)) = H m := by
  have hm : 1 ≤ m := by have := p.isLt; omega
  have hl : B m ≤ B m + i.val := by omega
  have hu : B m + i.val < 2*B m := by have := i.isLt; omega
  exact ⟨mode_index hm (Nat.zero_le _) (initial hm hl hu),
    reset_length hm hl hu (valid_report p)⟩

/-- Action 1 is represented by 0 in Fin A. All other actions go right. -/
def directions {k A : ℕ} (a : Fin k → Fin A) : Bits k := fun i => decide (a i ≠ ⟨0, by
  have := (a i).isLt
  omega⟩)

theorem all_leaves {A k : ℕ} (hA : 2 ≤ A) (w : Bits k) :
    ∃ a : Fin k → Fin A, directions a = w := by
  refine ⟨fun i => if w i then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  funext i
  cases hw : w i <;> simp [directions, hw, Fin.ext_iff]

/-- Integer k is stored at index k+4m. -/
def score (m : ℕ) (i : Fin (scores m)) : ℤ := (i.val : ℤ) - 4*m

theorem score_valid (i : Fin (scores m)) : Policy.Valid m (score m i) := by
  have hi := i.isLt
  unfold scores at hi
  unfold score Policy.Valid
  omega

theorem score_index {k : ℤ} (hk : Policy.Valid m k) :
    ∃! i : Fin (scores m), score m i = k := by
  unfold Policy.Valid at hk
  refine ⟨⟨(k+4*m).toNat, by unfold scores; omega⟩, ?_, ?_⟩
  · unfold score
    dsimp only
    omega
  · intro i hi
    apply Fin.ext
    unfold score at hi
    dsimp only
    omega

theorem score_step (i : Fin (scores m)) (y : Bits m) (r : Fin m) :
    ∃! j : Fin (scores m), score m j =
      Policy.step m (score m i) (if y r then 1 else -1) :=
  score_index (Policy.step_valid (score_valid i) (by split <;> omega))

theorem payment_bounds (i : Fin (scores m)) (r : Fin m) :
    3 / 8 ≤ Policy.pay m (r.val+1) (score m i) ∧ Policy.pay m (r.val+1) (score m i) ≤ 7 / 8 :=
  Policy.pay_bounds (by have := r.isLt; omega) r.isLt (score_valid i)

/-- The integer subtraction in the reference-episode path agrees exactly
with the natural-number clock update on the allocated modes. -/
theorem shift_int (hm : 1 ≤ m) (hℓ : ℓ < m^2) (i : Fin (modeCount m ℓ))
    {r : ℕ} (hr : valid m r) :
    let b := modeAt m ℓ i.val
    (shift m (spacing m ℓ) b r : ℤ) = b - Visits.decrement m ℓ r := by
  have h := ((active_mode hm hℓ i).update hr).1
  have hv := congrArg (fun x : ℕ => (x:ℤ)) h
  have ha := grow (c := spacing m ℓ) hm
  dsimp only at hv ⊢
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_sub ha] at hv
  dsimp only [Visits.decrement, spacing]
  unfold advance spacing at hv
  push_cast at hv
  linarith only [hv]

/-- All reference paths with legal reports and signs are representable in
the counted state set, including paths that have already forfeited payment. -/
theorem path_indices (x : Visits.Reset (B m) m) {y : ℕ → ℕ → ℤ} {r : ℕ → ℕ}
    (hr : ∀ t < m^2, valid m (r t)) (hy : ∀ t < m^2, -1 ≤ y t (r t) ∧ y t (r t) ≤ 1)
    (hℓ : ℓ ≤ m^2) :
    ∃ i : Fin (modeCount m ℓ), ∃ k : Fin (scores m),
      Visits.path m y r (Visits.initial x) ℓ = ((modeAt m ℓ i.val : ℤ), score m k) := by
  have hm : 1 ≤ m := by have := x.2.1.isLt; omega
  induction ℓ with
  | zero =>
    obtain ⟨i,hi,_⟩ := (reset_chain x.1 x.2.1).1
    have hs : Policy.Valid m ((x.2.2.val:ℤ) - m) := by
      have := x.2.2.isLt
      unfold Policy.Valid
      omega
    obtain ⟨k,hk,_⟩ := score_index hs
    refine ⟨i,k,?_⟩
    rw [Visits.path, Visits.initial, hi, hk, Int.natCast_add]
  | succ ℓ ih =>
    obtain ⟨i,k,h⟩ := ih (by omega)
    have hf := ((active_mode hm hℓ i).update (hr ℓ hℓ)).2
    have he : advance m (spacing m ℓ) = spacing m (ℓ+1) := by
      unfold advance spacing
      rw [Nat.pow_succ]
      ring
    rw [he] at hf
    obtain ⟨j,hj,_⟩ := mode_index hm hℓ hf
    obtain ⟨k',hk,_⟩ := score_index (Policy.step_valid (score_valid k) (hy ℓ hℓ))
    refine ⟨j,k',?_⟩
    rw [Visits.path, h, hj, hk, shift_int hm hℓ i (hr ℓ hℓ)]
end HorizonFree.States
