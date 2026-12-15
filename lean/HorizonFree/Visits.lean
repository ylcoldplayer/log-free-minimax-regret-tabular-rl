import HorizonFree.Policy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Reference episodes: rare visits and guesses

The reset is uniform on `Fin B × Fin m × Fin (2*m+1)`.
One atom of the auxiliary finite space fixes all fair vectors and all
policy randomness. In particular, its vectors are indexed by layer only,
while actions and reports may depend on the reset. The reference policy
is specified independently of the labels given the past transcript.
-/

namespace HorizonFree.Visits
open HorizonFree.Policy
open scoped Classical
noncomputable section

abbrev Reset (B m : ℕ) := Fin B × Fin m × Fin (2 * m + 1)
abbrev State := ℤ × ℤ

variable {B m n p : ℕ}

def context (r : Reset B m) : ℕ := r.2.1.val + 1

def initial (r : Reset B m) : State :=
  ((B : ℤ) + r.1.val, (r.2.2.val : ℤ) - m)

/-- Actual per-report mode decrement, with c_i = 2(4m)^i and
c_{i+1}/4 = m c_i. -/
def decrement (m i j : ℕ) : ℤ :=
  let c : ℤ := 2 * (4 * (m : ℤ)) ^ i
  (4 * m * c - c) * j + m * c

def path (m : ℕ) (y : ℕ → ℕ → ℤ) (report : ℕ → ℕ) (start : State) : ℕ → State
  | 0 => start
  | i + 1 =>
    let s := path m y report start i
    (s.1 - decrement m i (report i), step m s.2 (y i (report i)))

/-- A live endpoint excludes the information loss at either frozen boundary.
For two histories with the same reports and signs this recovers the start. -/
theorem recover_start {y : ℕ → ℕ → ℤ} {a b : ℕ → ℕ} {s t : State}
    (hr : ∀ i < n, a i = b i)
    (heq : path m y a s n = path m y b t n)
    (hl : live m (path m y a s n).2) : s = t := by
  induction n with
  | zero => exact heq
  | succ n ih =>
    have hl' : live m (path m y b t (n+1)).2 := heq ▸ hl
    have prev {r : ℕ → ℕ} {z : State} (h : live m (path m y r z (n+1)).2) :
        live m (path m y r z n).2 := by
      by_contra h'
      simp only [path, step, if_neg h', add_zero] at h
      exact h' h
    have ha := prev hl
    have hb := prev hl'
    apply ih (fun i hi => hr i (by omega)) _ ha
    simp only [path, step, if_pos ha, if_pos hb, hr n (by omega), Prod.mk.injEq,
      sub_left_inj, add_left_inj] at heq
    exact Prod.ext heq.1 heq.2

/-- One group-context pair. A family of these is indexed by a finite type. -/
structure Pair where
  layer : ℕ
  ctx : ℕ
  state : State

def eligible (y : ℕ → ℕ → ℤ) (report : Reset B m → ℕ → ℕ) (x : Pair)
    (r : Reset B m) : Prop :=
  context r = x.ctx ∧ (∀ i < x.layer, report r i = x.ctx) ∧
  path m y (report r) (initial r) x.layer = x.state ∧ live m x.state.2

/-- For fixed vectors and a fixed eligible pair there is at most one
reset, even for reports depending arbitrarily on that reset. -/
theorem recover_reset {y : ℕ → ℕ → ℤ} {report : Reset B m → ℕ → ℕ} {x : Pair}
    {r s : Reset B m} (hr : eligible y report x r) (hs : eligible y report x s) :
    r = s := by
  have h := recover_start (fun i hi => (hr.2.1 i hi).trans (hs.2.1 i hi).symm)
    (hr.2.2.1.trans hs.2.2.1.symm) (hr.2.2.1.symm ▸ hr.2.2.2)
  have he := hr.1.trans hs.1.symm
  simp only [initial, Prod.mk.injEq] at h
  unfold context at he
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem rare_reset (y : ℕ → ℕ → ℤ) (report : Reset B m → ℕ → ℕ) (x : Pair) :
    (∑ r : Reset B m, if eligible y report x r then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ r, eligible y report x r
  · obtain ⟨r, hr⟩ := h
    have e : ∀ s, eligible y report x s ↔ s = r := fun s =>
      ⟨fun hs => recover_reset hs hr, fun he => he.symm ▸ hr⟩
    simp [e]
  · push Not at h
    simp [h]

variable {Ω A X : Type*} [Fintype Ω] [Fintype A] [Fintype X]

/-- A fresh reference experiment given one fixed transcript. The atom
law is common to all resets. The upper bound does not require fairness
once such an independent, layer-indexed representation is available. -/
structure Ref (B m : ℕ) (Ω A : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1
  y : Ω → ℕ → ℕ → ℤ
  report : Ω → Reset B m → ℕ → ℕ
  arm : Ω → Reset B m → ℕ → A

def volume (B m : ℕ) : ℝ := (B : ℝ) * m * (2 * (m : ℝ) + 1)

theorem volume_card (B m : ℕ) : volume B m = Fintype.card (Reset B m) := by
  simp [Reset, volume, Fintype.card_prod, mul_assoc]

/-- Joint probability of an eligible visit to x and pulling arm a. -/
def mass (e : Ref B m Ω A) (x : Pair) (a : A) : ℝ :=
  (∑ ω, e.w ω * ∑ r : Reset B m,
    if eligible (e.y ω) (e.report ω) x r ∧ e.arm ω r x.layer = a then 1 else 0) / volume B m

omit [Fintype A] in
theorem mass_nonneg (e : Ref B m Ω A) (x : Pair) (a : A) : 0 ≤ mass e x a := by
  unfold mass volume
  refine div_nonneg (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (e.nonneg ω) (Finset.sum_nonneg fun r _ => ?_)) (by positivity)
  split <;> norm_num

theorem rare_visit (e : Ref B m Ω A) (x : Pair) :
    (∑ a, mass e x a) ≤ 1 / volume B m := by
  unfold mass
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by unfold volume; positivity)
  refine le_trans (b := ∑ ω, e.w ω) (Finset.sum_le_sum fun ω _ => ?_) e.total.le
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_of_le_one_right (e.nonneg ω)
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (rare_reset (e.y ω) (e.report ω) x)
  by_cases h : eligible (e.y ω) (e.report ω) x r <;> simp [h]

/-- A default arm in rows of zero mass. Otherwise, condition on the visit. -/
def guess (e : Ref B m Ω A) (fallback : A) (x : Pair) (a : A) : ℝ :=
  if (∑ b, mass e x b) = 0 then (if a = fallback then 1 else 0)
  else mass e x a / ∑ b, mass e x b

theorem guess_law (e : Ref B m Ω A) (fallback : A) (x : Pair) :
    (∀ a, 0 ≤ guess e fallback x a) ∧ (∑ a, guess e fallback x a) = 1 := by
  by_cases h : (∑ b, mass e x b) = 0
  · simp [guess, h]
    intro a
    split <;> norm_num
  · simp only [guess, if_neg h, ← Finset.sum_div, div_self h]
    exact ⟨fun a => div_nonneg (mass_nonneg e x a)
      (Finset.sum_nonneg fun i _ => mass_nonneg e x i), trivial⟩

theorem guess_factor (e : Ref B m Ω A) (fallback : A) (x : Pair) (a : A) :
    mass e x a = (∑ b, mass e x b) * guess e fallback x a := by
  by_cases h : (∑ b, mass e x b) = 0
  · rw [h, zero_mul]
    refine le_antisymm ?_ (mass_nonneg e x a)
    exact (Finset.single_le_sum (f := mass e x)
      (fun i _ => mass_nonneg e x i) (Finset.mem_univ a)).trans h.le
  · rw [guess, if_neg h, mul_div_cancel₀ _ h]

/-- A direct weighted count in a fresh reference episode. The score
`correct x a` is normally the 0/1 indicator for the fixed labels. -/
def reference (e : Ref B m Ω A) (idx : X → Pair) (correct : X → A → ℝ) : ℝ :=
  (∑ ω, e.w ω * ∑ r : Reset B m, ∑ x : X,
    if eligible (e.y ω) (e.report ω) (idx x) r then correct x (e.arm ω r (idx x).layer)
    else 0) / volume B m

/-- Expected number of correct guesses using only the reference model. -/
def guessed (e : Ref B m Ω A) (fallback : A) (idx : X → Pair)
    (correct : X → A → ℝ) : ℝ :=
  ∑ x : X, ∑ a, guess e fallback (idx x) a * correct x a

theorem split_reference (e : Ref B m Ω A) (idx : X → Pair) (correct : X → A → ℝ) :
    reference e idx correct = ∑ x, ∑ a, mass e (idx x) a * correct x a := by
  unfold reference mass
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul, mul_assoc]
  conv_rhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun x ω => _)]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : eligible (e.y ω) (e.report ω) (idx x) r <;> simp [h]

theorem visits_to_guesses (e : Ref B m Ω A) (fallback : A) (idx : X → Pair)
    {correct : X → A → ℝ} (hc : ∀ x a, 0 ≤ correct x a) :
    reference e idx correct ≤ guessed e fallback idx correct / volume B m := by
  rw [split_reference, guessed, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro a _
  calc
    _ = (∑ b, mass e (idx x) b) * (guess e fallback (idx x) a * correct x a) := by
        rw [← mul_assoc, ← guess_factor]
    _ ≤ (1 / volume B m) * (guess e fallback (idx x) a * correct x a) :=
      mul_le_mul_of_nonneg_right (rare_visit e (idx x))
        (mul_nonneg ((guess_law e fallback (idx x)).1 a) (hc x a))
    _ = _ := by ring

/-- The estimates can be averaged under an arbitrary joint law of the
transcript and labels. The guessing law is a function of the transcript
alone, even when the labels are correlated with that transcript. -/
theorem reference_bound {Transcript Label : Type*} [Fintype Transcript] [Fintype Label]
    (e : Transcript → Ref B m Ω A) (fallback : A) (idx : X → Pair)
    {joint : Transcript → Label → ℝ} (hw : ∀ g l, 0 ≤ joint g l)
    {correct : Label → X → A → ℝ} (hc : ∀ l x a, 0 ≤ correct l x a) :
    (∑ g, ∑ l, joint g l * reference (e g) idx (correct l)) ≤
      (∑ g, ∑ l, joint g l * guessed (e g) fallback idx (correct l)) /
        ((B : ℝ) * m * (2 * (m : ℝ) + 1)) := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro g _
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro l _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (visits_to_guesses (e g) fallback idx (hc l)) (hw g l)

end
end HorizonFree.Visits
