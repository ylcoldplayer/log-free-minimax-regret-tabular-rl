import HorizonFree.Availability
import HorizonFree.Informed

/-!
# Informed counts under the finite label prior

The selector at a layer either identifies a live group-context pair or
indicates a frozen score. Its inputs include only previously visited
layers' labels and independent coins. For a fixed label table, the
difference between the score increment and γ times the success indicator
has zero mean against every test of the initial and current score.

A direct second-moment argument bounds the expected loss from freezing.
It uses the small conditional drift and needs no exponential tail bound.
-/

noncomputable section
namespace HorizonFree
namespace Comparator
open Finset Availability

/-- The seed includes the independent reset and coins for sampling rows.
Success means that a live group has at least one good arm, precisely the
pulls counted under the informed policy. -/
structure Model (D N m : ℕ) (γ : ℝ) (Ω : Type) [Fintype Ω] where
  seed : Law Ω
  arms : 0 < N
  enough : m ≤ N
  nonneg : 0 ≤ γ
  score : ℕ → Ω → Table D N m → ℝ
  layer : Fin D → ℕ
  select : ℕ → Ω → Selector D N m
  current : ∀ t < m^2, ∀ ω u x, select t ω u = some x → layer x.1 = t
  history : ∀ t < m^2, ∀ ω u v,
    (∀ g, layer g < t → u g = v g) → select t ω u = select t ω v
  active : ∀ t < m^2, ∀ ω u, select t ω u ≠ none ↔ |score t ω u| < 4 * m
  start : ∀ ω u, |score 0 ω u| ≤ m
  bounded : ∀ t < m^2, ∀ ω u, |score t ω u| ≤ 4 * m
  step : ∀ t < m^2, ∀ ω u, |score (t+1) ω u - score t ω u| ≤ 1
  centered : ∀ t < m^2, ∀ u (f : ℝ → ℝ → ℝ),
    seed.mean (fun ω => f (score 0 ω u) (score t ω u) *
      ((score (t+1) ω u - score t ω u) - γ * success (select t ω) u)) = 0

variable {D N m : ℕ} {γ : ℝ} {Ω : Type} [Fintype Ω]

/-- Expected informed count at fixed labels. -/
def Model.count (e : Model D N m γ Ω) (u : Table D N m) : ℝ :=
  e.seed.mean (fun ω => ∑ t ∈ range (m^2), success (e.select t ω) u)

/-- The prior average of the informed count. -/
def Model.total (e : Model D N m γ Ω) : ℝ :=
  (tableLaw D e.arms e.enough).mean e.count

private theorem mean_add (p : Law Ω) (f g : Ω → ℝ) :
    p.mean (fun ω => f ω + g ω) = p.mean f + p.mean g := by
  simp only [Law.mean, mul_add, sum_add_distrib]

private theorem mean_mul (p : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    p.mean (fun ω => a * f ω) = a * p.mean f := by
  simp only [Law.mean, mul_sum, mul_left_comm a]

private theorem swap {X : Type} [Fintype X] (p : Law Ω) (q : Law X) (f : Ω → X → ℝ) :
    p.mean (fun ω => q.mean (f ω)) = q.mean (fun x => p.mean (fun ω => f ω x)) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun ω _ => mul_left_comm _ _ _

private theorem success_cases (s : Selector D N m) (u : Table D N m) :
    success s u = 0 ∨ success s u = 1 := by
  unfold success
  cases s u with
  | none => exact .inl rfl
  | some x =>
    simp only [hasGood]
    split <;> simp

private theorem drift_small (hm : 2^20 ≤ m) (hg : γ ≤ 1 / (m : ℝ)^4) :
    10 * (m : ℝ) * γ ≤ 1 / 8 := by
  have hm' : 10 ≤ (m : ℝ) := by exact_mod_cast (show 10 ≤ m by omega)
  have hm0 : 0 < (m : ℝ) := by linarith
  apply (mul_le_mul_of_nonneg_left hg (show 0 ≤ 10 * (m : ℝ) by positivity)).trans
  field_simp
  linarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 10 by norm_num) hm' 3]

private theorem square_increment {a b c d : ℝ}
    (ha : |a| ≤ m) (hb : |b| ≤ 4 * m) (hc : |c - b| ≤ 1)
    (hd : d = 0 ∨ d = 1) (hg : 0 ≤ γ) (hs : 10 * (m : ℝ) * γ ≤ 1 / 8) :
    (c - a)^2 ≤ ((b - a)^2 + 9 / 8) + 2 * (b - a) * ((c - b) - γ * d) := by
  have h₁ : (c - b)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hc).2)
      (sub_nonneg.mpr (abs_le.mp hc).1)]
  have h₂ : 2 * (b - a) ≤ 10 * (m : ℝ) := by
    linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
  rcases hd with rfl | rfl
  · linarith
  · linarith [mul_le_mul_of_nonneg_right h₂ hg]

/-- A fixed label table suffices for the score estimate. -/
theorem Model.second_moment (e : Model D N m γ Ω)
    (hm : 2^20 ≤ m) (hg : γ ≤ 1 / (m : ℝ)^4) (u : Table D N m)
    {t : ℕ} (ht : t ≤ m^2) :
    e.seed.mean (fun ω => (e.score t ω u - e.score 0 ω u)^2) ≤ (t : ℝ) * (9/8) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < m^2 := ht
    have h := e.centered t ht' u (fun a b => 2 * (b - a))
    refine le_trans (e.seed.mono fun ω => square_increment (e.start ω u)
      (e.bounded t ht' ω u) (e.step t ht' ω u) (success_cases (e.select t ω) u)
      e.nonneg (drift_small hm hg)) ?_
    rw [mean_add, mean_add, h, Law.const, Nat.cast_succ]
    linarith [ih ht'.le]

private theorem live_or_large (e : Model D N m γ Ω) {t : ℕ} (ht : t < m^2)
    (ω : Ω) (u : Table D N m) :
    9 * (m : ℝ)^2 ≤ 9 * (m : ℝ)^2 * live (e.select t ω) u +
      (e.score t ω u - e.score 0 ω u)^2 := by
  unfold live
  split
  next hf =>
    have hf' : 4 * (m : ℝ) ≤ |e.score t ω u| := by
      exact le_of_not_gt fun hl => (e.active t ht ω u).mpr hl hf
    have hh : 3 * (m : ℝ) ≤ |e.score t ω u - e.score 0 ω u| := by
      linarith [abs_sub_abs_le_abs_sub (e.score t ω u) (e.score 0 ω u), e.start ω u]
    have hh' := pow_le_pow_left₀ (by positivity) hh 2
    rw [sq_abs] at hh'
    linarith
  next => simpa using sq_nonneg (e.score t ω u - e.score 0 ω u)

/-- The loss of live probability at layer t is at most t/(8L). -/
theorem Model.live_bound (e : Model D N m γ Ω)
    (hm : 2^20 ≤ m) (hg : γ ≤ 1 / (m : ℝ)^4) {t : ℕ} (ht : t < m^2)
    (u : Table D N m) :
    1 - (t : ℝ) / (8 * (m : ℝ)^2) ≤ e.seed.mean (fun ω => live (e.select t ω) u) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := e.seed.mono (fun ω => live_or_large e ht ω u)
  rw [Law.const, mean_add, mean_mul] at hl
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith [e.second_moment hm hg u ht.le]

def Model.liveAt (e : Model D N m γ Ω) (t : ℕ) : ℝ :=
  e.seed.mean (fun ω => (tableLaw D e.arms e.enough).mean (live (e.select t ω)))

private theorem liveAt_lower (e : Model D N m γ Ω)
    (hm : 2^20 ≤ m) (hg : γ ≤ 1 / (m : ℝ)^4) {t : ℕ} (ht : t < m^2) :
    1 - (t : ℝ) / (8 * (m : ℝ)^2) ≤ e.liveAt t := by
  unfold Model.liveAt
  rw [swap _ _ (fun ω => live (e.select t ω))]
  simpa only [Law.const] using
    (tableLaw D e.arms e.enough).mono (fun u => e.live_bound hm hg ht u)

private theorem sum_live (e : Model D N m γ Ω)
    (hm : 2^20 ≤ m) (hg : γ ≤ 1 / (m : ℝ)^4) :
    15/16 * (m : ℝ)^2 ≤ ∑ t ∈ range (m^2), e.liveAt t := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 1 ≤ m^2 := Nat.one_le_pow 2 m (by omega)
  have hr := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two (m^2))
  push_cast [Nat.cast_sub hp] at hr
  refine le_trans ?_ (sum_le_sum fun t ht => liveAt_lower e hm hg (mem_range.mp ht))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, ← sum_div]
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (m : ℝ)]

/-- Factorization for every layer is derived by resampling the selected
group's row. It does not require a bound on the number of earlier labels
that the informed policy inspects. -/
theorem Model.factorization (e : Model D N m γ Ω) :
    e.total = (∑ t ∈ range (m^2), e.liveAt t) * (1 - (1 - 1 / (N : ℝ))^N) := by
  let p := tableLaw D e.arms e.enough
  change p.mean (fun u => e.seed.mean (fun ω =>
    ∑ t ∈ range (m^2), success (e.select t ω) u)) = _
  rw [swap p e.seed (fun u ω => ∑ t ∈ range (m^2), success (e.select t ω) u)]
  simp_rw [p.sum_mean (range (m^2)) (fun t u => success (e.select t _) u)]
  rw [e.seed.sum_mean (range (m^2)) (fun t ω => p.mean (success (e.select t ω))), sum_mul]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  exact Availability.availability e.seed e.arms e.enough (e.select t)
    (fun ω => unseen_of_earlier (e.current t ht' ω) (e.history t ht' ω))

end Comparator

/-- An informed count witnessed by a finite score process and a selector
that can use arbitrarily many labels of earlier layers. -/
inductive Comparator (D N m : ℕ) (γ z : ℝ) : Prop
  | model {Ω : Type} [Fintype Ω] (e : Comparator.Model D N m γ Ω) (eq : z = e.total)

/-- Informed half of the single-episode proposition. -/
theorem Comparator.bound {D N m : ℕ} {γ z : ℝ} (h : Comparator D N m γ z)
    (hm : 2^20 ≤ m) (hg : γ ≤ 1 / (m : ℝ)^4) : 59/100 * (m : ℝ)^2 < z := by
  obtain ⟨e, rfl⟩ := h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [e.factorization]
  have hl := Comparator.sum_live e hm hg
  have hp := mul_le_mul hl (HorizonFree.availability e.arms) (by norm_num)
    (le_trans (by positivity) hl)
  linarith [sq_pos_of_pos hm']

end HorizonFree
end
