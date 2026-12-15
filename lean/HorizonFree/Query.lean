import HorizonFree.Information

/-!
# Adaptive queries and the pathwise charging argument

After fixing the procedure's random seed it is a decision tree. The labels
are not an input. A query consumes the next unused entry of the chosen tape.
This file works with terminating trees, as suffices for any fixed finite K.
-/

namespace HorizonFree.Query

open Finset Information

variable {D N m n : ℕ}

/-- A physical arm consists of a group and one of its N arms (paper's N_A). -/
abbrev Arm (D N : ℕ) := Fin D × Fin N
abbrev Pair (D m : ℕ) := Fin D × Fin m
abbrev Guess (D N m : ℕ) := Pair D m → Fin N
abbrev Label (D N m : ℕ) := Arm D N → Option (Fin m)
abbrev Counts (D N : ℕ) := Arm D N → ℕ
abbrev Tapes (D N m : ℕ) := Arm D N → ℕ → Row m

/-- Terminal transcript data needed for the search inequality. -/
structure Result (D N m : ℕ) where
  pulls : Counts D N
  guess : Guess D N m

def named (r : Result D N m) (b : Pair D m) : Arm D N := (b.1, r.guess b)

def events (n : ℕ) (r : Result D N m) : Finset (Arm D N) :=
  univ.filter (fun a => n < r.pulls a) ∪ univ.image (named r)

def correct (label : Label D N m) (r : Result D N m) : Finset (Pair D m) :=
  {b | label (named r b) = some b.2}

def queries (r : Result D N m) := ∑ a, r.pulls a

/-- Every correct guess is charged to a distinct nonzero arm satisfying E. -/
theorem correct_bound (n : ℕ) (label : Label D N m) (r : Result D N m) :
    ((correct label r).card : ℝ) ≤
      ∑ a : Arm D N, if a ∈ events n r ∧ label a ≠ none then (1 : ℝ) else 0 := by
  rw [sum_boole, Nat.cast_le]
  apply card_le_card_of_injOn (named r)
  · intro b hb
    have good : label (named r b) = some b.2 := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _, mem_union_right _
      (mem_image_of_mem (named r) (mem_univ b)), by simp [good]⟩
  · intro b hb c hc h
    have gb : label (named r b) = some b.2 := (mem_filter.mp hb).2
    have gc : label (named r c) = some c.2 := (mem_filter.mp hc).2
    exact Prod.ext (congrArg (fun a : Arm D N => a.1) h) (Option.some.inj
      (gb.symm.trans ((congrArg label h).trans gc)))

/-- Counting arms queried at least n+1 times, and arms named in guesses. -/
theorem events_bound (n : ℕ) (r : Result D N m) :
    (∑ a : Arm D N, if a ∈ events n r then (1 : ℝ) else 0) ≤
        (queries r : ℝ) / (n + 1) + (D : ℝ) * m := by
  let heavy := univ.filter (fun a => n < r.pulls a)
  have hq : heavy.card * (n + 1) ≤ queries r := by
    calc
      _ = ∑ _a ∈ heavy, (n + 1) := by simp
      _ ≤ ∑ a ∈ heavy, r.pulls a := sum_le_sum fun a ha => Nat.succ_le_of_lt (mem_filter.mp ha).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hh : (heavy.card : ℝ) ≤ (queries r : ℝ) / (n + 1) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    exact_mod_cast hq
  have hguesses : (univ.image (named r)).card ≤ D * m := by
    simpa [Pair] using (card_image_le (s := univ) (f := named r))
  rw [sum_boole, show univ.filter (fun a => a ∈ events n r) = events n r by ext; simp]
  have hcard : (events n r).card ≤ heavy.card + D * m :=
    (card_union_le heavy (univ.image (named r))).trans (Nat.add_le_add (le_refl _) hguesses)
  have hcast : ((events n r).card : ℝ) ≤ heavy.card + (D : ℝ) * m := by exact_mod_cast hcard
  exact hcast.trans (add_le_add_left hh _)
/-- Adaptive querying with no access to hidden labels. Randomness can be fixed
before choosing the tree. -/
inductive Tree (D N m : ℕ) where
  | stop (give : Guess D N m)
  | ask (a : Arm D N) (next : Row m → Tree D N m)

def incr (c : Counts D N) (a : Arm D N) : Counts D N :=
  fun i => c i + if i = a then 1 else 0

def run (t : Tapes D N m) : Tree D N m → Counts D N → Result D N m
  | .stop g, c => ⟨c, g⟩
  | .ask a next, c => run t (next (t a (c a))) (incr c a)

theorem counts_mono (t : Tapes D N m) (P : Tree D N m)
    (a : Arm D N) (c : Counts D N) : c a ≤ (run t P c).pulls a := by
  induction P generalizing c with
  | stop g => simp [run]
  | ask b next ih =>
    rw [run]
    exact (Nat.le_add_right _ _).trans (ih _ (incr c b))

/-- Even on a branch that reads beyond the cutoff, the event has already been
decided when the procedure commits to the next query. -/
theorem prefix_sufficient (n : ℕ) (a : Arm D N) (t u : Tapes D N m)
    (ht : ∀ b i, b ≠ a ∨ i < n → t b i = u b i)
    (P : Tree D N m) (c : Counts D N) :
    a ∈ events n (run t P c) ↔ a ∈ events n (run u P c) := by
  induction P generalizing c with
  | stop g => simp [run]
  | ask b next ih =>
    rw [run, run]
    by_cases h : b ≠ a ∨ c b < n
    · rw [ht b (c b) h]
      exact ih _ _
    · push Not at h
      obtain ⟨rfl, h⟩ := h
      have h' : n < incr c b b := by simp [incr]; omega
      have he (s : Tapes D N m) (y : Row m) :
          b ∈ events n (run s (next y) (incr c b)) :=
        mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h'.trans_le (counts_mono s (next y) b (incr c b))⟩)
      exact iff_of_true (he _ _) (he _ _)


/-- Store a trial prefix on a single tape. Its suffix may be chosen arbitrarily. -/
def overwrite (a : Arm D N) (t : Tapes D N m) (y : Tape m n) : Tapes D N m :=
  fun b i => if b = a then (if h : i < n then y ⟨i, h⟩ else t b i) else t b i

/-- The test for fixed side information (decision tree and other tapes). -/
def tapeTest (a : Arm D N) (P : Tree D N m) (t : Tapes D N m) (y : Tape m n) : ℝ :=
  if a ∈ events n (run (overwrite a t y) P 0) then 1 else 0

theorem tapeTest_eq (a : Arm D N) (P : Tree D N m) (t u : Tapes D N m)
    (hother : ∀ b, b ≠ a → t b = u b) :
    tapeTest a P t (fun i : Fin n => u a i.val) =
      if a ∈ events n (run u P 0) then (1 : ℝ) else 0 := by
  unfold tapeTest
  apply if_congr _ rfl rfl
  apply prefix_sufficient
  intro b i h
  by_cases e : b = a
  · subst b
    have hi : i < n := h.resolve_left (not_not.mpr rfl)
    simp [overwrite, hi]
  · simp [overwrite, e, hother b e]

theorem tapeTest_mem (a : Arm D N) (P : Tree D N m) (t : Tapes D N m)
    (y : Tape m n) : tapeTest a P t y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tapeTest
  split <;> simp

/-- Conditional probability comparison with side information fixed. -/
theorem tapeTest_bound {γ : ℝ} (hm : 2 ^ 20 ≤ m)
    (hn : (n : ℝ) * γ ^ 2 ≤ Real.log m / 10)
    (a : Arm D N) (P : Tree D N m) (t : Tapes D N m) :
    |alt γ (tapeTest (n := n) a P t) - avg (tapeTest (n := n) a P t)| ≤ 1 / 1024 :=
  test_bound hm hn _ (tapeTest_mem _ _ _)


end HorizonFree.Query
