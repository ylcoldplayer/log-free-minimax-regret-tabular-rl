import HorizonFree.Query
import HorizonFree.Visits

/-!
# Adaptive sign draws and the query budget

This file compares a fresh episode with one using fair signs, at fixed
labels. All policies use the same deterministic decision tree once their
auxiliary randomness and the reset are fixed. Each next arm can depend
on every earlier answer. The labels enter only in the law of a draw.
-/

namespace HorizonFree.Reference

open Information Query Finset
noncomputable section

variable {D N m n B : ℕ} {γ : ℝ}

/-- Density against a fair row, including the null label. -/
def factor (γ : ℝ) : Option (Fin m) → Row m → ℝ
  | none, _ => 1
  | some j, y => tilt γ j y

theorem factor_bounds (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (l : Option (Fin m)) (y : Row m) :
    0 ≤ factor γ l y ∧ factor γ l y ≤ 1 + γ := by
  cases l with
  | none => simp [factor, hγ.1]
  | some j =>
    refine ⟨tilt_nonneg hγ j y, ?_⟩
    cases hy : y j <;> simp [factor, tilt, sign, hy]
    linarith [hγ.1]

theorem factor_normalized (γ : ℝ) (l : Option (Fin m)) :
    avg (factor γ l) = 1 := by
  cases l with
  | none => exact avg_const 1
  | some j => exact tilt_mean γ j

/-- Uniform complete tapes can be averaged one row at a time. -/
theorem avg_cons (f : Tape m (n + 1) → ℝ) :
    avg f = avg (fun y : Row m => avg fun z : Tape m n => f (Fin.cons y z)) := by
  let e : Row m × Tape m n ≃ Tape m (n + 1) :=
    Fin.consEquiv (fun _ => Row m)
  unfold avg
  rw [← e.sum_comp f, ← Fintype.card_congr e, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, ← sum_div]
  change (∑ y, ∑ z, f (Fin.cons y z)) / _ = _
  ring

/-- The choice of a physical arm is made before seeing the next row. -/
inductive Program (D N m : ℕ) : ℕ → Type
  | done : Program D N m 0
  | pull {n : ℕ} (a : Arm D N) (next : Row m → Program D N m n) : Program D N m (n+1)

/-- The nested conditional expectation with the chosen arm's actual law.
A statistic f may depend on the full tape as well as the fixed labels. -/
def eval (γ : ℝ) (l : Label D N m) :
    {n : ℕ} → Program D N m n → (Tape m n → ℝ) → ℝ
  | 0, .done, f => avg f
  | _+1, .pull a next, f =>
    avg fun y => factor γ (l a) y * eval γ l (next y) (fun z => f (Fin.cons y z))

theorem eval_normalized (γ : ℝ) (l : Label D N m) (P : Program D N m n) :
    eval γ l P (fun _ => 1) = 1 := by
  induction P with
  | done => exact avg_const 1
  | pull a next ih =>
    simp only [eval, ih, mul_one, factor_normalized]

private theorem avg_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

private theorem avg_nonneg {X : Type*} [Fintype X] {f : X → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

theorem eval_le_pow (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (l : Label D N m) (P : Program D N m n) {f : Tape m n → ℝ}
    (hf : ∀ z, 0 ≤ f z) :
    eval γ l P f ≤ (1 + γ) ^ n * avg f := by
  induction P with
  | done => simp [eval]
  | @pull n a next ih =>
    rw [eval, avg_cons f, ← avg_mul]
    apply avg_mono
    intro y
    have hy := factor_bounds hγ (l a) y
    have hf' : ∀ z : Tape m n, 0 ≤ f (Fin.cons y z) := fun z => hf _
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih y hf') hy.1).trans
      (mul_le_mul_of_nonneg_right hy.2
        (mul_nonneg (pow_nonneg (by linarith [hγ.1]) _) (avg_nonneg hf')))

theorem eval_le_exp (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hg : γ ≤ 1 / (m : ℝ)^4)
    (l : Label D N m) (P : Program D N m (m^2)) {f : Tape m (m^2) → ℝ}
    (hf : ∀ z, 0 ≤ f z) :
    eval γ l P f ≤ Real.exp (1 / (m : ℝ)^2) * avg f := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hg' : γ ≤ 1 := hg.trans (div_le_self (by norm_num) (one_le_pow₀ hm'))
  refine (eval_le_pow ⟨hγ, hg'⟩ l P hf).trans (mul_le_mul_of_nonneg_right ?_ (avg_nonneg hf))
  have he : 1 + γ ≤ Real.exp γ := by linarith [Real.add_one_le_exp γ]
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left hg (sq_nonneg (m : ℝ))).trans
  field_simp
  exact le_rfl

/-- Arm index within the current group, extended off the episode. -/
def pick (fallback : Fin N) : {n : ℕ} → Program D N m n → Tape m n → ℕ → Fin N
  | 0, .done, _, _ => fallback
  | _+1, .pull a _, _, 0 => a.2
  | _+1, .pull _ next, y, t+1 => pick fallback (next (y 0)) (Fin.tail y) t

/-- Row coordinates in the paper's one-based convention. -/
def rows (z : Tape m n) (t j : ℕ) : ℤ :=
  if ht : t < n then
    if hj : 1 ≤ j ∧ j ≤ m then
      if z ⟨t, ht⟩ ⟨j-1, by omega⟩ then 1 else -1
    else 0
  else 0

theorem rows_sign (z : Tape m n) (t : Fin n) (j : Fin m) :
    (rows z t.val (j.val+1) : ℝ) = sign (z t) j := by
  have hj : 1 ≤ j.val+1 ∧ j.val+1 ≤ m := by omega
  simp [rows, t.isLt, hj, sign]

variable {Ω : Type*} [Fintype Ω]

/-- Once the transcript is fixed, a seed and the reset determine the
adaptive arm program. The proof of this upper bound even allows the
reports to be arbitrary functions of the whole tape. -/
structure Episode (B D N m : ℕ) (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1
  fallback : Fin N
  program : Ω → Visits.Reset B m → Program D N m (m^2)
  report : Ω → Visits.Reset B m → Tape m (m^2) → ℕ → ℕ

/-- Fair rows independent of the seed and of the uniform reset. -/
def fair (e : Episode B D N m Ω) :
    Visits.Ref B m (Ω × Tape m (m^2)) (Fin N) where
  w s := e.w s.1 / Fintype.card (Tape m (m^2))
  nonneg s := div_nonneg (e.nonneg _) (by positivity)
  total := by
    have hc : (Fintype.card (Tape m (m^2)) : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc, e.total]
  y s := rows s.2
  report s r := e.report s.1 r s.2
  arm s r := pick e.fallback (e.program s.1 r) s.2

def isGood (l : Label D N m) (x : Pair D m) (a : Fin N) : ℝ :=
  if l (x.1, a) = some x.2 then 1 else 0

theorem isGood_nonneg (l : Label D N m) (x : Pair D m) (a : Fin N) :
    0 ≤ isGood l x a := by unfold isGood; split <;> norm_num

open scoped Classical

/-- The same stopped count is evaluated under both sets of row laws. The
index map enumerates the physical group-context pairs. -/
def count (e : Episode B D N m Ω) (idx : Pair D m → Visits.Pair)
    (l : Label D N m) (ω : Ω) (r : Visits.Reset B m) (z : Tape m (m^2)) : ℝ :=
  ∑ x : Pair D m,
    if Visits.eligible ((fair e).y (ω, z)) ((fair e).report (ω, z)) (idx x) r
    then isGood l x ((fair e).arm (ω, z) r (idx x).layer)
    else 0

theorem count_nonneg (e : Episode B D N m Ω) (idx : Pair D m → Visits.Pair)
    (l : Label D N m) (ω : Ω) (r : Visits.Reset B m) (z : Tape m (m^2)) :
    0 ≤ count e idx l ω r z := by
  apply sum_nonneg
  intro x _
  split
  · exact isGood_nonneg _ _ _
  · exact le_rfl

/-- The arm label in the true episode is selected by the adaptive program,
while the count is checked against the same label table in both episodes. -/
def fresh (γ : ℝ) (e : Episode B D N m Ω) (idx : Pair D m → Visits.Pair)
    (l : Label D N m) : ℝ :=
  (∑ ω, e.w ω * ∑ r, eval γ l (e.program ω r) (count e idx l ω r)) / Visits.volume B m

theorem fair_identity (e : Episode B D N m Ω) (idx : Pair D m → Visits.Pair)
    (l : Label D N m) :
    Visits.reference (fair e) idx (isGood l) =
      (∑ ω, e.w ω * ∑ r, avg (count e idx l ω r)) / Visits.volume B m := by
  unfold Visits.reference
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro ω _
  change (∑ z : Tape m (m^2),
    e.w ω / (Fintype.card (Tape m (m^2)) : ℝ) * ∑ r, count e idx l ω r z) = _
  unfold avg
  rw [← mul_sum, sum_comm, ← sum_div]
  ring

/-- Step 1, pointwise in the labels and the transcript. -/
theorem change_of_measure (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hg : γ ≤ 1 / (m : ℝ)^4)
    (e : Episode B D N m Ω) (idx : Pair D m → Visits.Pair) (l : Label D N m) :
    fresh γ e idx l ≤ Real.exp (1 / (m : ℝ)^2) * Visits.reference (fair e) idx (isGood l) := by
  rw [fresh, fair_identity, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by unfold Visits.volume; positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (e.nonneg ω)
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  exact eval_le_exp hm hγ hg l (e.program ω r) (count_nonneg e idx l ω r)

/-- All three learner steps averaged jointly. The policy and random guess
laws can depend on the transcript g. The true labels are never an input
to those laws. -/
theorem learner_to_guesses {Transcript : Type*} [Fintype Transcript]
    (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hg : γ ≤ 1 / (m : ℝ)^4)
    (e : Transcript → Episode B D N m Ω) (idx : Pair D m → Visits.Pair) (fallback : Fin N)
    {joint : Transcript → Label D N m → ℝ} (hw : ∀ g l, 0 ≤ joint g l) :
    (∑ g, ∑ l, joint g l * fresh γ (e g) idx l) ≤
      Real.exp (1 / (m : ℝ)^2) *
        ((∑ g, ∑ l, joint g l * Visits.guessed (fair (e g)) fallback idx (isGood l)) /
          ((B : ℝ) * m * (2 * (m : ℝ) + 1))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Visits.reference_bound (fun g => fair (e g)) fallback idx hw isGood_nonneg)
    (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro g _
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (change_of_measure hm hγ hg (e g) idx l) (hw g l)

/-- For t prior episodes the replay requires at most L queries for each
active episode. Only the active-branch marginals are needed. Thus the
same calculation also covers the all-active case τ = 1. -/
theorem replay_budget {t K L : ℕ} {τ : ℝ} (ht : t ≤ K) (hτ : 0 ≤ τ)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (active : Ω → ℕ → Bool) (result : Ω → Result D N m)
    (coin : ∀ i < t, (∑ ω, w ω * (if active ω i then 1 else 0)) = τ)
    (cap : ∀ ω, queries (result ω) ≤ L * ∑ i ∈ range t, if active ω i then 1 else 0) :
    (∑ ω, w ω * (queries (result ω) : ℝ)) ≤ (L : ℝ) * (τ * K) := by
  have h : ∀ ω, (queries (result ω) : ℝ) ≤
      (L : ℝ) * ∑ i ∈ range t, if active ω i then (1 : ℝ) else 0 := by
    intro ω
    have hω := Nat.cast_le (α := ℝ) |>.mpr (cap ω)
    push_cast at hω
    exact hω
  refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)) ?_
  simp only [mul_left_comm (w _) (L : ℝ), ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range t, τ := sum_congr rfl fun i hi => coin i (mem_range.mp hi)
    _ = τ * t := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hτ

end
end HorizonFree.Reference
