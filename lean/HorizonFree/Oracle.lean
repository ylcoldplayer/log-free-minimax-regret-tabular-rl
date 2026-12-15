import HorizonFree.Kernel
import HorizonFree.Availability
import HorizonFree.Search

/-!
# Search against an oracle that resamples on every query

An arbitrary deterministic adaptive tree is evaluated by the one-step sign
kernels. Each query subtracts a fee. A finite independent stack is used only
inside the proof. Its length is chosen from the tree, so no height or query
budget hypothesis is imposed on the tree.
-/

namespace HorizonFree.Oracle
noncomputable section
open Query Information Finset

variable {D N m n s : ℕ} {γ : ℝ}

/-- Correct guesses less the total query charge, under fresh resampling. -/
def value (γ fee : ℝ) (hg : γ ∈ Set.Icc (0:ℝ) 1) (l : Availability.Table D N m) :
    Tree D N m → ℝ
  | .stop g => (correct (fun a => l a.1 a.2) ⟨0, g⟩).card
  | .ask a next =>
      (Kernel.signs hg (l a.1 a.2)).mean (fun y => value γ fee hg l (next y)) - fee

abbrev Stack (D N m n s : ℕ) := Arm D N → Tape m n × Tape m s

private def join (l : Availability.Table D N m) (z : Stack D N m n s) : Data D N m n s :=
  fun a => (l a.1 a.2, z a)

private def splitData : Data D N m n s ≃ Availability.Table D N m × Stack D N m n s where
  toFun x := (fun d i => (x (d, i)).1, fun a => (x a).2)
  invFun p := join p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private def rowLaw (n s : ℕ) (hg : γ ∈ Set.Icc (0:ℝ) 1) (j : Option (Fin m)) :
    Law (Tape m n × Tape m s) where
  p z := weight γ j z.1 * weight γ j z.2
  nn z := mul_nonneg (weight_nonneg hg _ _) (weight_nonneg hg _ _)
  norm := by simp only [Fintype.sum_prod_type, ← mul_sum, weight_norm, mul_one]

private def stackLaw (n s : ℕ) (hg : γ ∈ Set.Icc (0:ℝ) 1) (l : Availability.Table D N m) :
    Law (Stack D N m n s) where
  p z := ∏ a : Arm D N, (rowLaw n s hg (l a.1 a.2)).p (z a)
  nn z := prod_nonneg fun a _ => (rowLaw n s hg (l a.1 a.2)).nn _
  norm := by
    rw [← Fintype.prod_sum (fun (a : Arm D N) v => (rowLaw n s hg (l a.1 a.2)).p v)]
    simp only [Law.norm, prod_const_one]

/-- Tabulating all labels first and then drawing stacks with those fixed
labels gives exactly the independent product mass used by the search lemma. -/
private theorem split_mean (hm : 2^20 ≤ m) (hpos : 0 < N) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0:ℝ) 1) (f : Data D N m n s → ℝ) :
    (productLaw D n s hm hN hg).mean f =
      (Availability.tableLaw D hpos hN).mean (fun l =>
        (stackLaw n s hg l).mean (fun z => f (join l z))) := by
  unfold Law.mean
  rw [← splitData.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun l _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun z _ => ?_)
  change (∏ a : Arm D N, prior N (l a.1 a.2) * weight γ (l a.1 a.2) (z a).1 *
      weight γ (l a.1 a.2) (z a).2) * f (join l z) =
      (∏ d, ∏ i, prior N (l d i)) *
        ((∏ a : Arm D N, weight γ (l a.1 a.2) (z a).1 * weight γ (l a.1 a.2) (z a).2)
          * f (join l z))
  rw [← Fintype.prod_prod_type' (fun d i => prior N (l d i)), ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_assoc]

private theorem weight_eq_iid (hg : γ ∈ Set.Icc (0:ℝ) 1) (j : Option (Fin m)) (y : Tape m n) :
    weight γ j y = (iid (Fin n) (Kernel.signs hg j)).p y := by
  cases j with
  | none =>
    simp [weight, iid, Kernel.signs, Kernel.uniform, Tape, Row, States.Bits]
  | some j =>
    simp [weight, iid, Kernel.signs, likelihood, prod_div_distrib, Tape, Row, States.Bits]


/-- The auxiliary copy v exchanges places with one coordinate of z. -/
private def swap {I X : Type} [DecidableEq I] (a : I) :
    ((I → X) × X) ≃ ((I → X) × X) where
  toFun u := (Function.update u.1 a u.2, u.1 a)
  invFun u := (Function.update u.1 a u.2, u.1 a)
  left_inv u := by simp
  right_inv u := by simp

private theorem resample_stack (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (l : Availability.Table D N m) (a : Arm D N) (f : Stack D N m n s → ℝ) :
    (stackLaw n s hg l).mean (fun z => (rowLaw n s hg (l a.1 a.2)).mean
      (fun v => f (Function.update z a v))) = (stackLaw n s hg l).mean f := by
  let p := stackLaw n s hg l
  let q := fun b : Arm D N => rowLaw n s hg (l b.1 b.2)
  have hx (z : Stack D N m n s) (v : Tape m n × Tape m s) :
      p.p z * (q a).p v = p.p (Function.update z a v) * (q a).p (z a) := by
    have e : ∏ i ∈ univ.erase a, (q i).p (Function.update z a v i) =
        ∏ i ∈ univ.erase a, (q i).p (z i) := by
      apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    change (∏ i, (q i).p (z i)) * (q a).p v =
      (∏ i, (q i).p (Function.update z a v i)) * (q a).p (z a)
    rw [← mul_prod_erase univ (fun i => (q i).p (z i)) (mem_univ a),
        ← mul_prod_erase univ (fun i => (q i).p (Function.update z a v i)) (mem_univ a),
        Function.update_self, e]
    ring
  have e : (∑ u : Stack D N m n s × (Tape m n × Tape m s),
        p.p u.1 * ((q a).p u.2 * f (Function.update u.1 a u.2))) =
      ∑ u : Stack D N m n s × (Tape m n × Tape m s), p.p u.1 * ((q a).p u.2 * f u.1) := by
    refine Fintype.sum_equiv (swap a) _ _ ?_
    rintro ⟨z, v⟩
    dsimp only [swap, Equiv.coe_fn_mk]
    rw [← mul_assoc, ← mul_assoc, hx]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun u : Stack D N m n s × (Tape m n × Tape m s)
    => p.p u.1 * ((q a).p u.2 * f u.1))] at e
  simp only [← mul_sum, ← sum_mul, (q a).norm, one_mul] at e
  exact e

private def modify (k : ℕ) (v : Tape m n × Tape m s) (y : Row m) : Tape m n × Tape m s :=
  if h : k < n then (Function.update v.1 ⟨k,h⟩ y, v.2)
  else if h' : k - n < s then (v.1, Function.update v.2 ⟨k-n,h'⟩ y) else v

set_option maxHeartbeats 700000 in
private theorem resample_row (hg : γ ∈ Set.Icc (0:ℝ) 1) (j : Option (Fin m))
    (f : Tape m n × Tape m s → ℝ) (k : ℕ) (hk : k < n + s) :
    (rowLaw n s hg j).mean (fun v => (Kernel.signs hg j).mean
      (fun y => f (modify k v y))) = (rowLaw n s hg j).mean f := by
  let q := Kernel.signs hg j
  have split (F : Tape m n × Tape m s → ℝ) :
      (rowLaw n s hg j).mean F =
      (iid (Fin n) q).mean (fun u => (iid (Fin s) q).mean (fun v => F (u,v))) := by
    simp only [rowLaw, Law.mean, Fintype.sum_prod_type, weight_eq_iid hg, q, mul_sum, mul_assoc]
  have split' (F : Tape m n × Tape m s → ℝ) :
      (rowLaw n s hg j).mean F =
      (iid (Fin s) q).mean (fun v => (iid (Fin n) q).mean (fun u => F (u,v))) := by
    rw [split]
    simp only [Law.mean, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  by_cases h : k < n
  · rw [split', split']
    apply congrArg ((iid (Fin s) q).mean)
    funext v
    simp only [modify, dif_pos h]
    exact resample (⟨k,h⟩ : Fin n) q (fun u : Tape m n => f (u,v))
  · have h' : k - n < s := by omega
    rw [split, split]
    apply congrArg ((iid (Fin n) q).mean)
    funext u
    simp only [modify, dif_neg h, dif_pos h']
    exact resample (⟨k-n,h'⟩ : Fin s) q (fun v : Tape m s => f (u,v))

private def write (z : Stack D N m n s) (a : Arm D N) (k : ℕ) (y : Row m) : Stack D N m n s :=
  Function.update z a (modify k (z a) y)

private theorem resample_one (hg : γ ∈ Set.Icc (0:ℝ) 1) (l : Availability.Table D N m)
    (a : Arm D N) (f : Stack D N m n s → ℝ) (k : ℕ) (hk : k < n+s) :
    (stackLaw n s hg l).mean (fun z => (Kernel.signs hg (l a.1 a.2)).mean
      (fun y => f (write z a k y))) = (stackLaw n s hg l).mean f := by
  rw [← resample_stack hg l a, ← resample_stack hg l a f]
  apply congrArg (stackLaw n s hg l).mean
  funext z
  simp only [write, Function.update_self, Function.update_idem]
  exact resample_row hg _ (fun v => f (Function.update z a v)) k hk

private theorem read_write (l : Availability.Table D N m) (z : Stack D N m n s)
    (a : Arm D N) (k : ℕ) (y : Row m) (hk : k < n+s) :
    tapes (join l (write z a k y)) a k = y := by
  by_cases h : k < n
  · simp [tapes, join, write, modify, h]
  · have h' : k - n < s := by omega
    simp [tapes, join, write, modify, h, h']

private theorem other_read (l : Availability.Table D N m) (z : Stack D N m n s)
    (a b : Arm D N) (k i : ℕ) (y : Row m) (hne : b ≠ a ∨ k < i) :
    tapes (join l (write z a k y)) b i = tapes (join l z) b i := by
  by_cases h : b = a
  · subst b
    have hki := hne.resolve_left (not_not.mpr rfl)
    by_cases hk : k < n
    · by_cases hi : i < n
      · have hne' : (⟨i,hi⟩ : Fin n) ≠ ⟨k,hk⟩ := by simp [Fin.ext_iff]; omega
        simp [tapes, join, write, modify, hk, hi, hne']
      · simp [tapes, join, write, modify, hk, hi]
    · have hi : ¬ i < n := by omega
      by_cases hi' : i-n < s
      · have hk' : k-n < s := by omega
        have hne' : (⟨i-n,hi'⟩ : Fin s) ≠ ⟨k-n,hk'⟩ := by simp [Fin.ext_iff]; omega
        simp [tapes, join, write, modify, hk, hi, hk', hi', hne']
      · simp [tapes, hi, hi']
  · simp [tapes, join, write, h]

/-- Changing a consumed entry does not affect the continuation. -/
private theorem consumed (l : Availability.Table D N m) (z : Stack D N m n s)
    (a : Arm D N) (k : ℕ) (y : Row m) (P : Tree D N m) (c : Counts D N)
    (hk : k < c a) :
    run (tapes (join l (write z a k y))) P c = run (tapes (join l z)) P c := by
  induction P generalizing c with
  | stop g => rfl
  | ask b next ih =>
    have he : b ≠ a ∨ k < c b := by by_cases h : b = a <;> simp [h, hk]
    rw [run, run, other_read l z a b _ _ _ he]
    exact ih _ _ (hk.trans_le (Nat.le_add_right _ _))

private def height : Tree D N m → ℕ
  | .stop _ => 0
  | .ask _ next => (univ.sup fun y => height (next y)) + 1

private def feePay (fee : ℝ) (l : Availability.Table D N m) (r : Result D N m) : ℝ :=
  (correct (fun a => l a.1 a.2) r).card - fee * queries r

private theorem mean_comm {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y)
    (f : X → Y → ℝ) :
    p.mean (fun x => q.mean (f x)) = q.mean (fun y => p.mean (fun x => f x y)) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

private theorem mean_sub {X : Type} [Fintype X] (p : Law X) (f : X → ℝ) (c : ℝ) :
    p.mean (fun x => f x - c) = p.mean f - c := by
  simp only [Law.mean, mul_sub, sum_sub_distrib, ← sum_mul, p.norm, one_mul]

private theorem incr_sum (a : Arm D N) (c : Counts D N) :
    ∑ b, incr c a b = (∑ b, c b) + 1 := by
  simp [incr, sum_add_distrib]

/-- Evaluate from any starting counts. Remaining entries are sufficient if
the tree height plus each starting count fits in that arm's stack. -/
private theorem stack_value (fee : ℝ) (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (l : Availability.Table D N m) (P : Tree D N m) (c : Counts D N)
    (room : ∀ b, c b + height P ≤ n+s) :
    (stackLaw n s hg l).mean (fun z => feePay fee l (run (tapes (join l z)) P c)) =
      value γ fee hg l P - fee * ((∑ b, c b : ℕ) : ℝ) := by
  induction P generalizing c with
  | stop g =>
    rw [value]
    simp only [run, Law.const]
    rfl
  | ask a next ih =>
    have hk : c a < n + s := by
      specialize room a
      rw [height] at room
      omega
    have hc (y : Row m) (b : Arm D N) :
        incr c a b + height (next y) ≤ n+s := by
      specialize room b
      rw [height] at room
      have hl : height (next y) ≤ univ.sup (fun z => height (next z)) :=
        le_sup (f := fun z => height (next z)) (mem_univ y)
      unfold incr
      split <;> omega
    let q := Kernel.signs hg (l a.1 a.2)
    let f (z : Stack D N m n s) (y : Row m) :=
      feePay fee l (run (tapes (join l z)) (next y) (incr c a))
    have he (z : Stack D N m n s) (y : Row m) :
        feePay fee l (run (tapes (join l (write z a (c a) y))) (.ask a next) c) = f z y := by
      rw [run, read_write _ _ _ _ _ hk, consumed]
      simp [incr]
    rw [← resample_one hg l a _ _ hk]
    simp only [he]
    rw [mean_comm (stackLaw n s hg l) q f]
    unfold f
    simp_rw [fun y => ih y (incr c a) (hc y)]
    rw [mean_sub, value, incr_sum, Nat.cast_add, Nat.cast_one]
    unfold q
    ring

/-- The online oracle and a sufficiently long finite stack give exactly
the same expected net payoff. The length is internal to the proof. -/
theorem expected (hm : 2^20 ≤ m) (hpos : 0 < N) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0:ℝ) 1) (fee : ℝ) (n : ℕ) (P : Tree D N m) :
    ∃ s : ℕ, (Availability.tableLaw D hpos hN).mean (fun l => value γ fee hg l P) =
      (productLaw D n s hm hN hg).mean (fun x =>
        ((correct (labels x) (result P x)).card : ℝ) - fee * queries (result P x)) := by
  refine ⟨height P, ?_⟩
  rw [split_mean hm hpos]
  apply congrArg (Availability.tableLaw D hpos hN).mean
  funext l
  have he := stack_value (s := height P) (n := n) fee hg l P 0 (by simp)
  simp only [Pi.zero_apply, sum_const_zero, Nat.cast_zero, mul_zero, sub_zero] at he
  exact he.symm

/-- Search bound for every adaptive finite tree with genuinely fresh draws. -/
theorem bound (hD : 0 < D) (hm : 2^20 ≤ m) (hpos : 0 < N) (hN : m ≤ N)
    (hg : γ ∈ Set.Icc (0:ℝ) 1) (hn : (n:ℝ)*γ^2 ≤ Real.log m / 10)
    (P : Tree D N m) :
    (Availability.tableLaw D hpos hN).mean
      (fun l => value γ ((m:ℝ)/N/(n+1)) hg l P) ≤ (D:ℝ)*m*((m:ℝ)/N + 1/1024) := by
  let fee := (m:ℝ)/N/(n+1)
  obtain ⟨s, he⟩ := expected hm hpos hN hg fee n P
  let p := productLaw D n s hm hN hg
  let J (x : Data D N m n s) := ((correct (labels x) (result P x)).card : ℝ)
  let Q (x : Data D N m n s) := (queries (result P x) : ℝ)
  have hs : p.mean J / (D * (m : ℝ)) ≤
      p.mean Q / (D * (N : ℝ) * (n + 1)) + (m : ℝ) / N + 1 / 1024 :=
    search (by omega) hpos hD p labels (result P) (per_arm n s hm hN hg hn P)
  rw [he]
  have hx : p.mean (fun x => J x - fee * Q x) = p.mean J - fee * p.mean Q := by
    simp only [Law.mean, mul_sub, sum_sub_distrib, mul_left_comm (p.p _) fee, ← mul_sum]
  rw [hx]
  have hm' : 0 < m := by omega
  have hd : 0 < (D:ℝ)*m := by positivity
  have h := (div_le_iff₀ hd).mp hs
  refine (sub_le_sub h (le_refl (fee * p.mean Q))).trans ?_
  unfold fee
  apply le_of_eq
  field_simp
  ring

end
end HorizonFree.Oracle
