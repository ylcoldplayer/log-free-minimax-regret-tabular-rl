import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic

/-!
The deterministic clock in the proof of `lem:clock`. All times are counts of
actions, including the action at the root. The list of reports contains just
the active layers. The terminal report is a separate, mandatory argument.
-/
namespace HorizonFree.Clock

def base (m : ℕ) := 16 * m
def advance (m c : ℕ) := 4 * m * c
def modes (m C : ℕ) := 10 * m * C
def width (m C : ℕ) := base m ^ (2 * modes m C + m * C + 2)
def gap (m c b q : ℕ) := base m ^ (b + c * q)

/-- The offset starts with the gap at index 2. -/
def offset (m c b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | q + 2 => offset m c b (q + 1) + gap m c b (q + 2)

def shift (m c b r : ℕ) := b - ((advance m c - c) * r + m * c)

def valid (m p : ℕ) := 1 ≤ p ∧ p ≤ m

/-- C is the spacing at the terminal layer. n active reports remain. -/
structure Layer (m C c b n : ℕ) : Prop where
  hm : 1 ≤ m
  hc : 1 ≤ c
  finish : (4*m)^n * c = C
  lower : modes m C ≤ b + 2*m*c
  upper : b < 2 * modes m C

variable {m C c b p q r n : ℕ}

theorem base_ge (hm : 1 ≤ m) : 16 ≤ base m := by unfold base; omega

theorem gap_pos (hm : 1 ≤ m) : 0 < gap m c b q :=
  Nat.pow_pos (by have := base_ge hm; omega)

theorem gap_mono (hm : 1 ≤ m) (hpq : p ≤ q) : gap m c b p ≤ gap m c b q :=
  Nat.pow_le_pow_right (by have := base_ge hm; omega)
    (Nat.add_le_add_left (Nat.mul_le_mul_left c hpq) b)

theorem offset_step (hp : 1 ≤ p) :
    offset m c b (p+1) = offset m c b p + gap m c b (p+1) := by
  cases p with
  | zero => omega
  | succ p => rfl

theorem offset_mono (hpq : p ≤ q) : offset m c b p ≤ offset m c b q := by
  induction hpq with
  | refl => exact le_rfl
  | @step q _ ih =>
    refine ih.trans ?_
    cases q with
    | zero => exact le_rfl
    | succ q => exact Nat.le_add_right _ _

theorem offset_lt (hm : 1 ≤ m) (hc : 1 ≤ c) (q : ℕ) :
    offset m c b q < 2 * gap m c b q := by
  induction q with
  | zero =>
    rw [offset]
    have := gap_pos (c := c) (b := b) (q := 0) hm
    omega
  | succ q ih =>
    by_cases hq : q = 0
    · subst q
      change 0 < 2 * gap m c b 1
      have := gap_pos (c := c) (b := b) (q := 1) hm
      omega
    rw [offset_step (by omega : 1 ≤ q)]
    have h : 2 * gap m c b q ≤ gap m c b (q+1) := by
      calc
        _ ≤ base m * gap m c b q := Nat.mul_le_mul_right _ (by have := base_ge hm; omega)
        _ = base m ^ (b + c * q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; rfl
        _ ≤ gap m c b (q+1) := by
          apply Nat.pow_le_pow_right (by have := base_ge hm; omega)
          rw [Nat.mul_add, Nat.mul_one]
          omega
    omega

theorem Layer.le_end (h : Layer m C c b n) : c ≤ C := by
  have hpow : 1 ≤ (4*m)^n := Nat.pow_pos (by have := h.hm; omega)
  calc c = 1*c := by ring
       _ ≤ (4*m)^n * c := Nat.mul_le_mul_right _ hpow
       _ = C := h.finish

theorem grow (hm : 1 ≤ m) : c ≤ advance m c := by
  have h := Nat.mul_le_mul_right c hm
  unfold advance
  rw [Nat.mul_assoc]
  omega

theorem Layer.update (h : Layer m C c b (n+1)) (hr : valid m r) :
    shift m c b r + ((advance m c - c) * r + m*c) = b ∧
    Layer m C (advance m c) (shift m c b r) n := by
  have ha := grow (c := c) h.hm
  have hfin : (4*m)^n * advance m c = C := by
    rw [← h.finish, Nat.pow_succ, Nat.mul_assoc]
    rfl
  have hpow : 1 ≤ (4*m)^n := Nat.pow_pos (by have := h.hm; omega)
  have hbound : advance m c ≤ C := by
    have := Nat.mul_le_mul_right (advance m c) hpow
    omega
  have hcost : 2*m*c + ((advance m c - c) * r + m*c) ≤ 2*m*advance m c := by
    have h1 := Nat.mul_le_mul_left (advance m c - c) hr.2
    rw [Nat.sub_mul (advance m c) c m] at h1
    have h2 := Nat.mul_le_mul_right m ha
    have h3 : 2*c ≤ advance m c := by
      unfold advance
      rw [Nat.mul_assoc]
      have := Nat.mul_le_mul_right c h.hm
      omega
    have h4 := Nat.mul_le_mul_right m h3
    rw [Nat.mul_assoc] at h4
    rw [Nat.mul_comm (advance m c) m, Nat.mul_comm c m] at h1 h2
    rw [Nat.mul_comm (advance m c) m, Nat.mul_comm c m] at h4
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hh : 2*m*advance m c ≤ modes m C := by
    unfold modes
    rw [Nat.mul_assoc, Nat.mul_assoc]
    have := Nat.mul_le_mul_left m hbound
    omega
  have lo := h.lower
  have hsub : shift m c b r + ((advance m c - c) * r + m*c) = b :=
    Nat.sub_add_cancel (by omega)
  refine ⟨hsub, h.hm, h.hc.trans ha, hfin, ?_, ?_⟩
  · omega
  · have := h.upper
    omega

/-- The two exponent comparisons in the clock argument. The upper comparison
is made at r and the lower comparison at r+1, hence at the adjacent gaps. -/
theorem Layer.exponents (h : Layer m C c b (n+1)) (hr : valid m r) :
    shift m c b r + advance m c * r ≤ b ∧
    b + c*(m+1) + 1 ≤ shift m c b r + advance m c * (r+1) := by
  have hs := (h.update hr).1
  rw [Nat.sub_mul] at hs
  have ha := Nat.mul_le_mul_right r (grow (c := c) h.hm)
  have hrm := Nat.mul_le_mul_left c hr.2
  have hcr := Nat.mul_le_mul_left c hr.1
  have hcm := Nat.mul_le_mul_left c h.hm
  have hc := h.hc
  rw [Nat.mul_comm c m] at hrm hcm
  rw [Nat.mul_add c m, Nat.mul_add (advance m c) r, Nat.mul_comm c m]
  have hv : advance m c = 4 * (m*c) := by unfold advance; ring
  omega

theorem Layer.small (h : Layer m C c b (n+1)) (hr : valid m r) :
    offset m (advance m c) (shift m c b r) r < 2 * base m ^ b := by
  have ha := h.hc.trans (grow h.hm)
  apply (offset_lt h.hm ha r).trans_le
  exact Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by have := base_ge h.hm; omega) (h.exponents hr).1)

theorem Layer.large (h : Layer m C c b (n+1)) (hr : valid m r) :
    16 * gap m c b (m+1) ≤ gap m (advance m c) (shift m c b r) (r+1) := by
  calc
    _ ≤ base m * gap m c b (m+1) := Nat.mul_le_mul_right _ (base_ge h.hm)
    _ = base m ^ (b + c * (m+1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by have := base_ge h.hm; omega) (h.exponents hr).2

theorem Layer.gap_lower (h : Layer m C c b n) (hp : 1 ≤ p) :
    16 * base m ^ b ≤ gap m c b p := by
  calc
    _ ≤ base m * base m ^ b := Nat.mul_le_mul_right _ (base_ge h.hm)
    _ = base m ^ (b+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by have := base_ge h.hm; omega)
              (Nat.add_le_add_left (Nat.mul_pos h.hc hp) b)

theorem Layer.shorter (h : Layer m C c b (n+1)) (hr : valid m r) :
    offset m (advance m c) (shift m c b r) r ≤ offset m c b r := by
  rcases hr.1.eq_or_lt with he|he
  · subst r; exact le_rfl
  have h1 := h.small hr
  have h2 := h.gap_lower (p := 2) (by decide)
  have h3 := offset_mono (m := m) (c := c) (b := b) he
  simp only [offset, zero_add] at h3
  omega

variable {θ : ℕ}

/-- Slack is integral. Multiplying its bound by four avoids rounding. -/
theorem Layer.down (h : Layer m C c b (n+1)) (hp : valid m p) (hr : valid m r)
    (hθ : 4 * θ ≤ gap m c b (p+1)) (hle : r ≤ p) :
    offset m c b r ≤ offset m c b p + θ ∧
    4 * (offset m c b p + θ - offset m c b r) ≤
      gap m (advance m c) (shift m c b r) (r+1) := by
  have ha := offset_mono (m := m) (c := c) (b := b) hle
  have hb := offset_lt (b := b) h.hm h.hc p
  have hd := gap_mono (b := b) (c := c) h.hm (show p + 1 ≤ m + 1 by have := hp.2; omega)
  have he := gap_mono (b := b) (c := c) h.hm (show p ≤ p + 1 by omega)
  have hf := h.large hr
  omega

/-- An overreport leaves strictly fewer actions than the next base time. -/
theorem Layer.up (h : Layer m C c b (n+1)) (hp : valid m p) (hr : valid m r)
    (hθ : 4 * θ ≤ gap m c b (p+1)) (hlt : p < r) :
    offset m c b p + θ + offset m (advance m c) (shift m c b r) r <
      offset m c b r := by
  have ha := offset_mono (m := m) (c := c) (b := b) hlt
  rw [offset_step hp.1] at ha
  have hb := h.small hr
  have hd := h.gap_lower (p := p+1) (by omega)
  omega

/-- From the current root, how many actions are needed to reach and take
the paying action? The first summand in the recursive case is Δ. -/
def duration (m C c b r : ℕ) :=
  2 * width m C + offset m c b r - offset m (advance m c) (shift m c b r) r

def required (m C c b : ℕ) : List ℕ → ℕ → ℕ
  | [], z => 2 * width m C + offset m c b z
  | r :: rs, z => duration m C c b r +
      required m C (advance m c) (shift m c b r) rs z

/-- Adjacent comparisons from the current context through the final report. -/
def descending (p : ℕ) : List ℕ → ℕ → Prop
  | [], z => z ≤ p
  | r :: rs, z => r ≤ p ∧ descending r rs z

variable {rs : List ℕ} {z : ℕ}

theorem required_lower (h : Layer m C c b rs.length) (hrs : ∀ r ∈ rs, valid m r) :
    2 * width m C * (rs.length + 1) ≤ required m C c b rs z := by
  induction rs generalizing c b with
  | nil =>
    rw [required, List.length_nil, Nat.mul_one]
    omega
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hrs
    rw [List.length_cons] at h
    have hb := ih (h.update hrs.1).2 hrs.2
    have ha := h.shorter hrs.1
    rw [required, duration, List.length_cons, Nat.mul_succ]
    omega

theorem terminal_iff (h : Layer m C c b 0) (hp : valid m p)
    (hθ : 4 * θ ≤ gap m c b (p+1)) :
    offset m c b z ≤ offset m c b p + θ ↔ z ≤ p := by
  constructor
  · intro hz
    by_contra! hlt
    have hn := offset_mono (m := m) (c := c) (b := b) hlt
    rw [offset_step hp.1] at hn
    have := gap_pos (c := c) (b := b) (q := p+1) h.hm
    omega
  · intro hle
    exact (offset_mono hle).trans (Nat.le_add_right _ _)

/-- Clock lemma (b), including every continuation after the first overreport. -/
theorem payment_iff (h : Layer m C c b rs.length) (hp : valid m p)
    (hrs : ∀ r ∈ rs, valid m r) (hθ : 4 * θ ≤ gap m c b (p+1)) :
    required m C c b rs z ≤ 2 * width m C * (rs.length + 1) + offset m c b p + θ
      ↔ descending p rs z := by
  induction rs generalizing c b p θ with
  | nil =>
    rw [required, descending, List.length_nil, Nat.mul_one, ← terminal_iff h hp hθ]
    omega
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hrs
    rw [List.length_cons] at h
    have hh := (h.update hrs.1).2
    have ha := h.shorter hrs.1
    rw [required, duration, descending, List.length_cons, Nat.mul_succ]
    by_cases hr : r ≤ p
    · obtain ⟨hd, hs⟩ := h.down hp hrs.1 hθ hr
      rw [← ih hh hrs.1 hrs.2 hs]
      omega
    · have hu := h.up hp hrs.1 hθ (by omega)
      have ht := required_lower (z := z) hh hrs.2
      omega

/-- Uniform offset estimate (eq:offset), clearing the denominator R³. -/
theorem Layer.offset_bound (h : Layer m C c b n) (hr : valid m r) :
    offset m c b r * base m ^ 3 < 2 * width m C := by
  have hb := h.upper
  have h1 := Nat.mul_le_mul h.le_end hr.2
  rw [Nat.mul_comm C m] at h1
  have h2 : b + c*r + 3 ≤ 2 * modes m C + m*C + 2 := by omega
  have hp : 0 < base m := by have := base_ge h.hm; omega
  calc
    _ < 2 * gap m c b r * base m ^ 3 :=
      Nat.mul_lt_mul_of_pos_right (offset_lt h.hm h.hc r) (Nat.pow_pos hp)
    _ = 2 * base m ^ (b+c*r+3) := by rw [gap, Nat.pow_add (base m) (b+c*r) 3, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp h2)

def allowance (m C : ℕ) := width m C / (m^2 + 1)

theorem width_pos (hm : 1 ≤ m) : 0 < width m C :=
  Nat.pow_pos (by have := base_ge hm; omega)

theorem base_cube (hm : 1 ≤ m) : 2*(m^2+1) ≤ base m ^ 3 := by
  unfold base
  nlinarith [Nat.mul_le_mul_right (m^2) hm]

theorem Layer.offset_le (h : Layer m C c b n) (hr : valid m r) :
    offset m c b r ≤ allowance m C := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < m^2 + 1)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = offset m c b r * (2*(m^2+1)) := by ring
    _ ≤ offset m c b r * base m ^ 3 := Nat.mul_le_mul_left _ (base_cube h.hm)
    _ ≤ _ := (h.offset_bound hr).le

theorem total_allowance (hm : 1 ≤ m) : m^2 * allowance m C < width m C := by
  have h : allowance m C * (m^2+1) ≤ width m C := Nat.div_mul_le_self _ _
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (allowance m C) (m^2)] at h
  by_cases h0 : allowance m C = 0
  · rw [h0, Nat.mul_zero]
    exact width_pos hm
  omega

theorem Layer.offset_lt_width (h : Layer m C c b n) (hr : valid m r) :
    offset m c b r < width m C := by
  have ha := Nat.mul_le_mul_right (allowance m C) (Nat.pow_pos (n := 2) h.hm)
  have hb := total_allowance (C := C) h.hm
  have := h.offset_le hr
  omega

theorem Layer.duration_bounds (h : Layer m C c b (n+1)) (hr : valid m r) :
    2 * width m C ≤ duration m C c b r ∧ duration m C c b r < 3 * width m C := by
  have h1 := h.shorter hr
  have h2 := h.offset_lt_width hr
  unfold duration
  omega

/-- All active roots are reached with > 3W actions left, the terminal
root with > W. These are lower bounds on actual remaining action counts. -/
def reached (m C c b time : ℕ) : List ℕ → Prop
  | [] => width m C < time
  | r :: rs => 3 * width m C < time ∧
      reached m C (advance m c) (shift m c b r) (time - duration m C c b r) rs

theorem all_reached {time debt : ℕ} (h : Layer m C c b rs.length)
    (hrs : ∀ r ∈ rs, valid m r)
    (ht : 2 * width m C * (rs.length+1) ≤ time + debt)
    (hd : debt + rs.length * allowance m C < width m C) :
    reached m C c b time rs := by
  induction rs generalizing c b time debt with
  | nil =>
    simp only [reached, List.length_nil] at *
    omega
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hrs
    rw [List.length_cons] at h
    rw [List.length_cons, Nat.mul_succ, Nat.mul_succ] at ht
    rw [List.length_cons, Nat.succ_mul] at hd
    rw [reached]
    refine ⟨by omega, ih (debt := debt + allowance m C) (h.update hrs.1).2 hrs.2 ?_ ?_⟩
    · have h1 := h.offset_le hrs.1
      unfold duration
      rw [Nat.mul_succ]
      omega
    · omega

/-- The last spacing, c_L. -/
def lastSpacing (m : ℕ) := (4*m)^(m^2) * 2

theorem initial {b : ℕ} (hm : 1 ≤ m) (hl : modes m (lastSpacing m) ≤ b)
    (hu : b < 2 * modes m (lastSpacing m)) :
    Layer m (lastSpacing m) 2 b (m^2) :=
  ⟨hm, by decide, rfl, by omega, hu⟩

/-- Complete timing test from a reset triple. The terminal report z may in
particular be any element of [m]. Even histories missing payment visit all roots. -/
theorem clock (hm : 1 ≤ m) (hl : modes m (lastSpacing m) ≤ b)
    (hu : b < 2 * modes m (lastSpacing m)) (hp : valid m p)
    (hn : rs.length = m^2) (hrs : ∀ r ∈ rs, valid m r) (z : ℕ) :
    let C := lastSpacing m
    let t := 2 * width m C * (m^2 + 1) + offset m 2 b p
    reached m C 2 b t rs ∧ (required m C 2 b rs z ≤ t ↔ descending p rs z) := by
  have h := initial hm hl hu
  rw [← hn] at h
  constructor
  · apply all_reached (debt := 0) h hrs
    · simp only [hn]
      omega
    · simpa only [zero_add, hn] using (total_allowance (C := lastSpacing m) hm)
  · simpa only [hn, add_zero] using payment_iff (z := z) h hp hrs (θ := 0) (by omega)

def horizon (m C : ℕ) := 1 + 2 * width m C * (m^2 + 1) + 2 * width m C
def leaves (m C : ℕ) := width m C ^ 8
def depth (m C u : ℕ) := (u+4) * (2 * modes m C + m*C + 2)

theorem reset_length (hm : 1 ≤ m) (hl : modes m (lastSpacing m) ≤ b)
    (hu : b < 2 * modes m (lastSpacing m)) (hp : valid m p) :
    let C := lastSpacing m
    let t := 2 * width m C * (m^2 + 1) + offset m 2 b p
    let w := 2 * width m C - offset m 2 b p
    width m C < w ∧ w ≤ 2 * width m C ∧ 1 + w + t = horizon m C := by
  have := (initial hm hl hu).offset_lt_width hp
  unfold horizon
  dsimp only
  omega

theorem depth_large {d : ℕ} (hd : 6 ≤ d) : 10 * d < 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 6 ≤ d
    · have := ih h
      rw [Nat.pow_succ]
      omega
    · have : d = 5 := by omega
      subst d
      decide

/-- Depth of the report tree = u. Depth of the arm tree = 8·depth m C u.
The strict inequality leaves room for the forced chain after both trees
and the pull. -/
theorem tree_depths {u : ℕ} (hu : m = 2^u) :
    leaves m C = 2 ^ (8 * depth m C u) ∧
    8 * depth m C u + u + 1 < width m C := by
  have hbase : base m = 2^(u+4) := by
    rw [base, hu, Nat.pow_add, Nat.mul_comm]
  have hw : width m C = 2 ^ depth m C u := by rw [width, hbase, depth, Nat.pow_mul]
  have hm : 2 ≤ 2 * modes m C + m*C + 2 := by omega
  have he : (u+4) * 2 ≤ depth m C u := Nat.mul_le_mul_left _ hm
  constructor
  · rw [leaves, hw, Nat.mul_comm 8, Nat.pow_mul]
  · rw [hw]
    have := depth_large (d := depth m C u) (by omega)
    omega
end HorizonFree.Clock
