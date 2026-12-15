import HorizonFree.Clock
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
Finite state counts for the disjoint trees and chains of the manuscript.
The two tree depths are u (reports) and 8 · depth (arms). Only the action
count A changes the number of arms per leaf. None of the state counts use A.
-/
namespace HorizonFree.Size
open HorizonFree.Clock Finset

def C (m : ℕ) := lastSpacing m
def B (m : ℕ) := modes m (C m)
def W (m : ℕ) := width m (C m)
def N (m : ℕ) := leaves m (C m)
def H (m : ℕ) := horizon m (C m)
def spacing (m ℓ : ℕ) := (4*m)^ℓ * 2
def scores (m : ℕ) := 8*m+1
def modeCount (m ℓ : ℕ) := B m + 2*m*spacing m ℓ
def modeAt (m ℓ i : ℕ) := B m - 2*m*spacing m ℓ + i

def D (m : ℕ) := ∑ ℓ ∈ range (m^2), modeCount m ℓ * scores m

/-- For each sign vector, m−1 internal report nodes and m chains, counting
the report leaves as the first nodes of the chains. -/
def active (m u c b : ℕ) := 2*N m - 1 + 2^m * ((m-1) +
    ∑ i ∈ range m, (duration m (C m) c b (i+1) - (8 * depth m (C m) u + u + 1)))

def terminal (m u b : ℕ) := (m-1) +
    ∑ i ∈ range m, (2*W m + offset m (C m) b (i+1) - u)

def reset (m : ℕ) := (2*m+1) * ∑ i ∈ range (B m),
    ∑ j ∈ range m, (2*W m - offset m 2 (B m+i) (j+1))

def activeLayer (m u ℓ : ℕ) := scores m * ∑ i ∈ range (modeCount m ℓ),
    active m u (spacing m ℓ) (modeAt m ℓ i)

def lastLayer (m u : ℕ) := scores m * ∑ i ∈ range (modeCount m (m^2)),
    terminal m u (modeAt m (m^2) i)

/-- The two singletons are the initial state and the absorbing state. -/
def S (m u : ℕ) := 2 + reset m + lastLayer m u + ∑ ℓ ∈ range (m^2), activeLayer m u ℓ

variable {m u ℓ i c b n A : ℕ}

theorem sum_upper {a k : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, f i ≤ a) :
    ∑ i ∈ range k, f i ≤ k * a := by
  simpa only [sum_const_nat (m := a) (f := fun _ : ℕ => a) (by intros; rfl), card_range] using
    sum_le_sum (s := range k) (g := fun _ => a) (f := f) (fun i hi => h i (mem_range.mp hi))

theorem sum_lower {a k : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, a ≤ f i) :
    k * a ≤ ∑ i ∈ range k, f i := by
  simpa only [sum_const_nat (m := a) (f := fun _ : ℕ => a) (by intros; rfl), card_range] using
    sum_le_sum (s := range k) (f := fun _ => a) (g := f) (fun i hi => h i (mem_range.mp hi))

theorem spacing_pos (hm : 1 ≤ m) : 1 ≤ spacing m ℓ := by
  unfold spacing
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)

theorem C_pos (hm : 1 ≤ m) : 1 ≤ C m := spacing_pos hm
theorem B_pos (hm : 1 ≤ m) : 1 ≤ B m :=
  Nat.mul_pos (Nat.mul_pos (by decide) hm) (C_pos hm)
theorem W_pos (hm : 1 ≤ m) : 1 ≤ W m := width_pos hm
theorem N_pos (hm : 1 ≤ m) : 1 ≤ N m := Nat.pow_pos (W_pos hm)

theorem spacing_le (hm : 1 ≤ m) (hℓ : ℓ ≤ m^2) : spacing m ℓ ≤ C m :=
  Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by omega : 0 < 4*m) hℓ)

theorem mode_bound (hm : 1 ≤ m) (hℓ : ℓ ≤ m^2) :
    5 * (2*m*spacing m ℓ) ≤ B m := by
  unfold B modes
  have := Nat.mul_le_mul_left (10*m) (spacing_le hm hℓ)
  linarith only [this]

theorem mode_layer (hm : 1 ≤ m) (hℓ : ℓ ≤ m^2) (hi : i < modeCount m ℓ) :
    Layer m (C m) (spacing m ℓ) (modeAt m ℓ i) (m^2 - ℓ) := by
  have hb := mode_bound hm hℓ
  unfold modeCount at hi
  refine ⟨hm, spacing_pos hm, ?_, ?_, ?_⟩
  · rw [spacing, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hℓ]
    rfl
  · change B m ≤ modeAt m ℓ i + _
    unfold modeAt
    omega
  · change modeAt m ℓ i < 2 * B m
    unfold modeAt
    omega

theorem groups (hm : 1 ≤ m) (hℓ : ℓ ≤ m^2) :
    8 * B m * m ≤ modeCount m ℓ * scores m ∧
    modeCount m ℓ * scores m ≤ 11 * B m * m := by
  have hb := mode_bound hm hℓ
  unfold modeCount scores
  constructor
  · nlinarith
  · have h1 := Nat.mul_le_mul_right (8*m+1) hb
    have h2 := Nat.mul_le_mul_left (B m) hm
    linarith only [h1, h2]

theorem D_bounds (hm : 1 ≤ m) :
    8 * m^2 * B m * m ≤ D m ∧ D m ≤ 11 * m^2 * B m * m := by
  unfold D
  rw [show 8 * m^2 * B m * m = m^2 * (8 * B m * m) by ring,
      show 11 * m^2 * B m * m = m^2 * (11 * B m * m) by ring]
  exact ⟨sum_lower (fun _ h => (groups hm h.le).1),
         sum_upper (fun _ h => (groups hm h.le).2)⟩



theorem base_le (m : ℕ) : base m ≤ W m :=
  Nat.le_self_pow (n := 2 * modes m (C m) + m * C m + 2) (by omega) _

theorem sign_count (hm : 1 ≤ m) : 2^m ≤ W m := by
  have h1 := Nat.mul_le_mul_left m (C_pos hm)
  have h2 : m ≤ 2 * modes m (C m) + m * C m + 2 := by omega
  exact (Nat.pow_le_pow_left (show 2 ≤ base m by have := base_ge hm; omega) m).trans
    (Nat.pow_le_pow_right (by have := base_ge hm; omega) h2)

theorem m_le (hm : 1 ≤ m) : m ≤ W m := Nat.lt_two_pow_self.le.trans (sign_count hm)

theorem N_huge (hm : 2^20 ≤ m) : 2^192 ≤ N m := by
  have h := base_le m
  unfold base at h
  exact Nat.pow_le_pow_left (by omega : 2^24 ≤ W m) 8

theorem arms (hm : 2^20 ≤ m) (hA : 2 ≤ A) : 1000000 * m < A * N m := by
  have hm' : 1 ≤ m := by omega
  calc
    _ < m*m := Nat.mul_lt_mul_of_pos_right (by omega) hm'
    _ = m^2 := by ring
    _ ≤ W m ^ 2 := Nat.pow_le_pow_left (m_le hm') _
    _ ≤ N m := Nat.pow_le_pow_right (W_pos hm') (by decide : 2 ≤ 8)
    _ ≤ A * N m := Nat.le_mul_of_pos_left _ (by omega)

theorem cube_le (hm : 1 ≤ m) : 6 * (W m)^3 ≤ N m := by
  have hw := (base_ge hm).trans (base_le m)
  calc
    _ ≤ W m * (W m)^3 := Nat.mul_le_mul_right _ (by omega)
    _ = (W m)^4 := by ring
    _ ≤ N m := Nat.pow_le_pow_right (W_pos hm) (by decide : 4 ≤ 8)

theorem reports_le (hm : 1 ≤ m) : 2^m * ((m-1) + m*(3*W m)) ≤ N m := by
  have hw := m_le hm
  have h1 := Nat.le_self_pow (by decide : 2 ≠ 0) (W m)
  have h2 := Nat.mul_le_mul_right (3*W m) hw
  calc
    _ ≤ W m * (4 * W m ^ 2) :=
      Nat.mul_le_mul (sign_count hm) (by linarith only [h1,h2,show m-1 ≤ W m by omega])
    _ ≤ 6 * (W m)^3 := by nlinarith
    _ ≤ N m := cube_le hm

theorem reset_bound (hm : 1 ≤ m) : reset m ≤ B m * m * N m := by
  have hb : (2*m+1) * (2*W m) ≤ N m := by
    have h1 := m_le hm
    have h2 := Nat.mul_le_mul_right (2*W m) (show 2*m+1 ≤ 3*W m by omega)
    have h3 := Nat.pow_le_pow_right (W_pos hm) (show 2 ≤ 3 by decide)
    linarith only [h2, h3, cube_le hm]
  calc
    _ ≤ (2*m+1) * (B m * (m * (2*W m))) :=
      Nat.mul_le_mul_left _ (sum_upper (fun _ _ => sum_upper (fun _ _ => Nat.sub_le _ _)))
    _ = B m * m * ((2*m+1) * (2*W m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem active_bound (h : Layer m (C m) c b (n+1)) :
    N m ≤ active m u c b ∧ active m u c b ≤ 3 * N m := by
  have hsum : (∑ i ∈ range m, (duration m (C m) c b (i+1) -
      (8 * depth m (C m) u + u + 1))) ≤ m * (3 * W m) := by
    apply sum_upper
    intro i hi
    exact (Nat.sub_le _ _).trans (h.duration_bounds (r := i+1) ⟨by omega, hi⟩).2.le
  have hb := (Nat.mul_le_mul_left (2^m) (Nat.add_le_add_left hsum (m-1))).trans
    (reports_le h.hm)
  unfold active
  have := N_pos h.hm
  omega

theorem terminal_bound (h : Layer m (C m) (C m) b 0) : terminal m u b ≤ N m := by
  have hsum : (∑ i ∈ range m, (2*W m + offset m (C m) b (i+1) - u)) ≤ m * (3 * W m) := by
    apply sum_upper
    intro i hi
    have ho : offset m (C m) b (i+1) < W m := h.offset_lt_width ⟨by omega, hi⟩
    omega
  exact (Nat.add_le_add_left hsum (m-1)).trans
    ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))).trans (reports_le h.hm))

theorem active_layer (hm : 1 ≤ m) (hℓ : ℓ < m^2) :
    modeCount m ℓ * scores m * N m ≤ activeLayer m u ℓ ∧
    activeLayer m u ℓ ≤ modeCount m ℓ * scores m * (3 * N m) := by
  have ha (i : ℕ) (hi : i < modeCount m ℓ) := mode_layer hm hℓ.le hi
  have hb (i : ℕ) (hi : i < modeCount m ℓ) :
      Layer m (C m) (spacing m ℓ) (modeAt m ℓ i) (m^2 - ℓ - 1 + 1) := by
    rw [show m^2 - ℓ - 1 + 1 = m^2 - ℓ by omega]
    exact ha i hi
  unfold activeLayer
  rw [Nat.mul_comm (modeCount m ℓ), Nat.mul_assoc, Nat.mul_assoc (scores m) (modeCount m ℓ)]
  exact ⟨Nat.mul_le_mul_left _ (sum_lower (fun i hi => (active_bound (hb i hi)).1)),
         Nat.mul_le_mul_left _ (sum_upper (fun i hi => (active_bound (hb i hi)).2))⟩

theorem last_bound (hm : 1 ≤ m) : lastLayer m u ≤ 11 * B m * m * N m := by
  calc
    _ ≤ scores m * (modeCount m (m^2) * N m) := by
      unfold lastLayer
      apply Nat.mul_le_mul_left
      apply sum_upper
      intro i hi
      have h := mode_layer hm (le_refl (m^2)) hi
      rw [Nat.sub_self] at h
      exact terminal_bound h
    _ = modeCount m (m^2) * scores m * N m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (groups hm (le_refl (m^2))).2

theorem state_bounds (hm : 1 ≤ m) :
    D m * N m ≤ S m u ∧ S m u ≤ (33 * m^2 + 12) * B m * m * N m + 2 := by
  have hl : D m * N m ≤ ∑ ℓ ∈ range (m^2), activeLayer m u ℓ := by
    rw [D, sum_mul]
    exact sum_le_sum (fun ℓ hℓ => (active_layer hm (mem_range.mp hℓ)).1)
  have hu : (∑ ℓ ∈ range (m^2), activeLayer m u ℓ) ≤ D m * (3 * N m) := by
    rw [D, sum_mul]
    exact sum_le_sum (fun ℓ hℓ => (active_layer hm (mem_range.mp hℓ)).2)
  have hd := hu.trans (Nat.mul_le_mul_right _ (D_bounds hm).2)
  unfold S
  constructor
  · omega
  · linarith only [hd, reset_bound hm, last_bound (u := u) hm]

theorem count_actions (hm : 1 ≤ m) :
    (S m u + 1) * A ≤ 100 * m^2 * B m * m * (A * N m) := by
  have h1 : 1 ≤ B m * m * N m := Nat.mul_pos (Nat.mul_pos (B_pos hm) hm) (N_pos hm)
  have h2 := Nat.mul_le_mul_right (B m * m * N m) (Nat.one_le_pow 2 m hm)
  calc
    _ ≤ (100 * m^2 * B m * m * N m) * A :=
      Nat.mul_le_mul_right _ (by linarith only [h1,h2,(state_bounds (u := u) hm).2])
    _ = _ := by ring

theorem B_le_D (hm : 1 ≤ m) : B m ≤ D m := by
  have h : 0 < 8 * m^2 * m := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) hm
  calc
    _ ≤ B m * (8 * m^2 * m) := Nat.le_mul_of_pos_right _ h
    _ = 8 * m^2 * B m * m := by ring
    _ ≤ _ := (D_bounds hm).1

theorem horizon_bound (hm : 4 ≤ m) : H m ≤ 3 * m^2 * W m := by
  have h1 : 16 ≤ m^2 := Nat.pow_le_pow_left hm 2
  have h2 := Nat.mul_le_mul_right (W m) h1
  change 1 + 2 * W m * (m^2+1) + 2 * W m ≤ _
  linarith only [h2, W_pos (m := m) (by omega)]

theorem horizon_pow (hm : 4 ≤ m) : (H m)^8 ≤ S m u := by
  have hm' : 1 ≤ m := by omega
  have hpow : (3*m^2)^8 ≤ B m := by
    calc
      _ ≤ ((4*m)^2)^8 := Nat.pow_le_pow_left (by nlinarith) _
      _ = (4*m)^16 := (Nat.pow_mul (4*m) 2 8).symm
      _ ≤ (4*m)^(m^2) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hm 2)
      _ ≤ C m := Nat.le_mul_of_pos_right _ (show 0 < 2 by decide)
      _ ≤ B m := Nat.le_mul_of_pos_left _ (show 0 < 10*m by omega)
  calc
    _ ≤ (3 * m^2 * W m)^8 := Nat.pow_le_pow_left (horizon_bound hm) _
    _ = (3 * m^2)^8 * N m := Nat.mul_pow _ _ _
    _ ≤ D m * N m := Nat.mul_le_mul_right _ (hpow.trans (B_le_D hm'))
    _ ≤ _ := (state_bounds hm').1

/-- Numerical conclusions of lem:size. The count S m u uses the actual
disjoint chain lengths. The final two conjuncts witness the tree depths. -/
theorem size (hm : 2^20 ≤ m) (hu : m = 2^u) (hA : 2 ≤ A) :
    8 * m^2 * B m * m ≤ D m ∧
    D m ≤ 11 * m^2 * B m * m ∧
    D m * N m ≤ S m u ∧
    S m u ≤ (33 * m^2 + 12) * B m * m * N m + 2 ∧
    2^192 ≤ N m ∧
    (S m u + 1) * A ≤ 100 * m^2 * B m * m * (A * N m) ∧
    H m ≤ 3 * m^2 * W m ∧
    (H m)^8 ≤ S m u ∧
    1000000 * m < A * N m ∧
    N m = 2^(8 * depth m (C m) u) ∧
    8 * depth m (C m) u + u + 1 < W m := by
  have hm' : 1 ≤ m := by omega
  exact ⟨(D_bounds hm').1, (D_bounds hm').2, (state_bounds hm').1, (state_bounds hm').2,
    N_huge hm, count_actions hm', horizon_bound (by omega), horizon_pow (by omega),
    arms hm hA, tree_depths hu⟩
end HorizonFree.Size
