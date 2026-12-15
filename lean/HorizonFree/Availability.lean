import HorizonFree.Product

/-!
# Fresh labels at an informed visit

A live group and its context may be chosen adaptively from earlier rows
of the label table. The needed invariance says only that replacing one
row cannot change whether *that row* is the live group for the specified
context. This condition is checked before seeing the arm labels there.
-/

namespace HorizonFree.Availability

open Query Finset
noncomputable section

variable {m N D : ℕ}

abbrev Row (N m : ℕ) := Fin N → Option (Fin m)
abbrev Table (D N m : ℕ) := Fin D → Row N m

/-- Exactly the single-label prior used in the tape experiment. -/
def single (hN : 0 < N) (hm : m ≤ N) : Law (Option (Fin m)) where
  p := prior N
  nn := by
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    rintro (_ | j)
    · exact sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hm))
    · simp only [prior]; positivity
  norm := by
    rw [Fintype.sum_option]
    simp [prior, div_eq_mul_inv]

def rowLaw (hN : 0 < N) (hm : m ≤ N) : Law (Row N m) :=
  iid (Fin N) (single hN hm)

def tableLaw (D : ℕ) (hN : 0 < N) (hm : m ≤ N) : Law (Table D N m) :=
  iid (Fin D) (rowLaw hN hm)

def hasGood (j : Fin m) (r : Row N m) : ℝ :=
  if ∃ i, r i = some j then 1 else 0

private def miss (j : Fin m) (l : Option (Fin m)) : ℝ :=
  if l = some j then 0 else 1

private theorem miss_one (hN : 0 < N) (hm : m ≤ N) (j : Fin m) :
    (single hN hm).mean (miss j) = 1 - 1 / (N : ℝ) := by
  let p := single hN hm
  have e (l : Option (Fin m)) : p.p l * miss j l =
      p.p l - if l = some j then p.p l else 0 := by
    unfold miss
    split <;> ring
  change p.mean _ = _
  unfold Law.mean
  simp only [e, sum_sub_distrib, p.norm, sum_ite_eq', mem_univ, if_true]
  rfl

/-- The exact prior probability that the current group contains a good arm. -/
theorem row_probability (hN : 0 < N) (hm : m ≤ N) (j : Fin m) :
    (rowLaw hN hm).mean (hasGood j) = 1 - (1 - 1 / (N : ℝ))^N := by
  let p := rowLaw hN hm
  let q := single hN hm
  have he (r : Row N m) : hasGood j r = 1 - ∏ i, miss j (r i) := by
    by_cases h : ∃ i, r i = some j
    · rw [hasGood, if_pos h]
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (show miss j (r i) = 0 by simp [miss, hi]), sub_zero]
    · rw [hasGood, if_neg h]
      push Not at h
      simp [miss, h]
  have hp : (∑ r : Row N m, p.p r * (∏ i, miss j (r i))) = (1 - 1 / (N : ℝ))^N := by
    change (∑ r : Row N m, (∏ i, q.p (r i)) * (∏ i, miss j (r i))) = _
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin N) l => q.p l * miss j l)]
    change (∏ _ : Fin N, q.mean (miss j)) = _
    simp only [q, miss_one hN hm j, prod_const, card_univ, Fintype.card_fin]
  change p.mean _ = _
  simp only [Law.mean, he, mul_sub, mul_one, sum_sub_distrib, p.norm, hp]

/-- The selector may return no pair if the score is frozen. -/
abbrev Selector (D N m : ℕ) := Table D N m → Option (Pair D m)

def Unseen (select : Selector D N m) : Prop :=
  ∀ (x : Pair D m) (u : Table D N m) (row : Row N m),
    select (Function.update u x.1 row) = some x ↔ select u = some x

def atPair (select : Selector D N m) (x : Pair D m) (u : Table D N m) : ℝ :=
  if select u = some x then 1 else 0

theorem pair_probability (hN : 0 < N) (hm : m ≤ N) (select : Selector D N m)
    (unseen : Unseen select) (x : Pair D m) :
    (tableLaw D hN hm).mean (fun u => atPair select x u * hasGood x.2 (u x.1)) =
      (tableLaw D hN hm).mean (atPair select x) * (1 - (1 - 1 / (N : ℝ))^N) := by
  unfold tableLaw
  rw [← resample x.1]
  simp only [atPair, unseen x, Function.update_self]
  have he (u : Table D N m) :
      (rowLaw hN hm).mean (fun r => (if select u = some x then 1 else 0) * hasGood x.2 r) =
        (if select u = some x then 1 else 0) * (1 - (1 - 1 / (N : ℝ))^N) := by
    by_cases h : select u = some x <;> simp [h, row_probability]
  simp only [he]
  simp only [Law.mean, atPair, ← mul_assoc, sum_mul]

/-- It suffices to inspect earlier layers, with no constraint on how
those labels are used. -/
theorem unseen_of_earlier {select : Selector D N m} {layer : Fin D → ℕ} {t : ℕ}
    (current : ∀ u x, select u = some x → layer x.1 = t)
    (history : ∀ u v, (∀ g, layer g < t → u g = v g) → select u = select v) :
    Unseen select := by
  intro x u row
  by_cases h : layer x.1 = t
  · have e : select (Function.update u x.1 row) = select u := by
      apply history
      intro g hg
      exact Function.update_of_ne (show g ≠ x.1 by intro he; rw [he, h] at hg; omega) _ _
    rw [e]
  · exact iff_of_false (fun he => h (current _ _ he)) (fun he => h (current _ _ he))

def live (select : Selector D N m) (u : Table D N m) : ℝ :=
  if select u = none then 0 else 1

def success (select : Selector D N m) (u : Table D N m) : ℝ :=
  match select u with
  | none => 0
  | some (x,j) => hasGood j (u x)

/-- At a fixed layer and a fixed realization of the auxiliary randomness,
selecting the live group adaptively does not alter its availability. -/
theorem fixed_seed (hN : 0 < N) (hm : m ≤ N) (select : Selector D N m)
    (unseen : Unseen select) :
    (tableLaw D hN hm).mean (success select) =
      (tableLaw D hN hm).mean (live select) * (1 - (1 - 1 / (N : ℝ))^N) := by
  have hl (u : Table D N m) : live select u = ∑ x, atPair select x u := by
    cases h : select u <;> simp [live, atPair, h]
  have hs (u : Table D N m) : success select u =
      ∑ x, atPair select x u * hasGood x.2 (u x.1) := by
    cases h : select u with
    | none => simp [success, atPair, h]
    | some x => simp [success, atPair, h]
  have hl' : live select = fun u => ∑ x, atPair select x u := funext hl
  have hs' : success select = fun u => ∑ x, atPair select x u * hasGood x.2 (u x.1) := funext hs
  rw [hl', hs', Law.sum_mean _ univ (fun x u => atPair select x u * hasGood x.2 (u x.1)),
    Law.sum_mean _ univ (atPair select), sum_mul]
  exact sum_congr rfl fun x _ => pair_probability hN hm select unseen x

/-- The informed-policy factor in the one-episode bound. The outer law
includes the reset and any independent coins used to generate past
outcomes from their respective labels. -/
theorem availability {Ω : Type*} [Fintype Ω] (seed : Law Ω)
    (hN : 0 < N) (hm : m ≤ N) (select : Ω → Selector D N m)
    (unseen : ∀ ω, Unseen (select ω)) :
    seed.mean (fun ω => (tableLaw D hN hm).mean (success (select ω))) =
      seed.mean (fun ω => (tableLaw D hN hm).mean (live (select ω))) *
      (1 - (1 - 1 / (N : ℝ))^N) := by
  unfold Law.mean
  rw [sum_mul]
  exact sum_congr rfl fun ω _ => by
    rw [mul_assoc]
    exact congrArg (seed.p ω * ·) (fixed_seed hN hm (select ω) (unseen ω))

end
end HorizonFree.Availability
