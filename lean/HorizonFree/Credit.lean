import HorizonFree.Oracle
import HorizonFree.Experiment
import HorizonFree.Trajectories

/-! Support inequalities for the query experiment. For every weighting of
labels, a deterministic query tree earns at least the claimed weighted payoff.
The tree can depend on the weights, never on the actual hidden label. -/
noncomputable section
namespace HorizonFree
open Query Kernel Finset
variable {D N m : ℕ} {γ fee : ℝ} {hg : γ ∈ Set.Icc (0:ℝ) 1}
  {X Y : Type} [Fintype X] [Fintype Y]
abbrev Tables := Availability.Table

theorem Law.plus (p : Law X) (f g : X → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp [Law.mean, mul_add, sum_add_distrib]

theorem Law.minus (p : Law X) (f g : X → ℝ) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp [Law.mean, mul_sub, sum_sub_distrib]

theorem Law.swap (p : Law X) (q : Law Y) (f : X → Y → ℝ) :
    p.mean (fun x => q.mean (f x)) = q.mean (fun y => p.mean fun x => f x y) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.push_mean (p : Law X) (g : X → Y) (f : Y → ℝ) :
    (push p g).mean f = p.mean (fun x => f (g x)) := by
  classical
  simp only [Law.mean, push, sum_mul]
  rw [sum_comm]
  simp [point]

theorem Law.exchange (p : Law X) (w : Y → ℝ) (f : Y → X → ℝ) :
    ∑ i, w i * p.mean (f i) = p.mean (fun x => ∑ i, w i * f i x) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Can (hg : γ ∈ Set.Icc (0:ℝ) 1) (fee : ℝ) (f : Tables D N m → ℝ) : Prop :=
  ∀ w : Tables D N m → ℝ, (∀ i, 0 ≤ w i) → ∃ t : Tree D N m,
    (∑ i, w i * f i) ≤ ∑ i, w i * Oracle.value γ fee hg i t

namespace Can
variable {f g : Tables D N m → ℝ}

theorem weaken (h : Can hg fee f) (le : ∀ i, g i ≤ f i) : Can hg fee g := by
  intro w hw
  obtain ⟨t,ht⟩ := h w hw
  exact ⟨t, (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)).trans ht⟩

theorem mix (p : Law X) (v : Tables D N m → X → ℝ) (h : ∀ x, Can hg fee fun i => v i x) :
    Can hg fee (fun i => p.mean (v i)) := by
  intro w hw
  rw [Law.exchange]
  let z (x : X) := ∑ i, w i * v i x
  have hp : univ.Nonempty (α := X) := nonempty_of_sum_ne_zero (p.norm.trans_ne one_ne_zero)
  obtain ⟨x,_,hx⟩ := exists_max_image _ z hp
  obtain ⟨t,ht⟩ := h x w hw
  exact ⟨t, (p.mono (fun a => hx a (mem_univ _))).trans ((p.const _).le.trans ht)⟩

theorem ask (a : Arm D N) (v : Tables D N m → States.Bits m → ℝ)
    (h : ∀ y, Can hg fee fun i => v i y) :
    Can hg fee (fun i => (signs hg (i a.1 a.2)).mean (v i) - fee) := by
  intro w hw
  choose t ht using fun y => h y (fun i => w i * (signs hg (i a.1 a.2)).p y)
    (fun i => mul_nonneg (hw i) ((signs _ _).nn _))
  refine ⟨.ask a t, ?_⟩
  simp only [Oracle.value, Law.mean, mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc]
  apply sub_le_sub _ le_rfl
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun y _ => ht y
end Can

/-- Either the transition law is known or one physical arm is queried.
Credit decreases in expectation by at least the cost incurred. -/
inductive Edge (hg : γ ∈ Set.Icc (0:ℝ) 1) (c : X → ℝ) (r : ℝ) :
    (Tables D N m → Law X) → Prop where
  | known (p : Law X) (h : p.mean c ≤ r) : Edge hg c r (fun _ => p)
  | pull (a : Arm D N) (g : States.Bits m → X)
      (h : ∀ y, c (g y) + 1 ≤ r) :
    Edge hg c r (fun i => push (signs hg (i a.1 a.2)) g)

theorem Edge.bind {c : X → ℝ} {r b : ℝ} {law : Tables D N m → Law X}
    (e : Edge hg c r law) (hf : 0 ≤ fee)
    (v : Tables D N m → X → ℝ)
    (h : ∀ x, Can hg fee (fun i => v i x - (b + fee * c x))) :
    Can hg fee (fun i => (law i).mean (v i) - (b + fee * r)) := by
  cases e with
  | known p hp =>
    apply (Can.mix p (fun i x => v i x - (b + fee * c x)) h).weaken
    intro i
    rw [Law.minus, Law.plus, Law.const, Law.factor]
    exact sub_le_sub le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hf))
  | pull a g hc =>
    apply (Can.ask a (fun i y => v i (g y) - (b + fee * c (g y))) (fun y => h (g y))).weaken
    intro i
    rw [Law.push_mean, Law.minus, Law.plus, Law.const, Law.factor]
    have hh := (signs hg (i a.1 a.2)).mono hc
    rw [Law.plus, Law.const, Law.const] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hf]

/-- Replaying an entire episode under any common policy costs at most the
initial credit. The payoff can depend on the exact trajectory. -/
theorem play_can {A : ℕ} {c : X → ℝ} (hc : ∀ s, 0 ≤ c s)
    (hf : 0 ≤ fee) (sink : X) (f : Tables D N m → X → Fin A → Move X)
    (edge : ∀ s a, Edge hg c (c s) (fun i => nextLaw sink (f i s a)))
    (π : Plan X A) (n : ℕ) (s : X) (hist : History X A) (b : ℝ)
    (v : Tables D N m → Path X A n → ℝ)
    (h : ∀ y, Can hg fee fun i => v i y - b) :
    Can hg fee (fun i => (law sink (f i) π n hist s).mean (v i) - (b + fee * c s)) := by
  induction n generalizing hist s with
  | zero =>
    apply (h Fin.elim0).weaken
    intro i
    simp only [Law.mean, law, Kernel.weight, one_mul, Fintype.sum_unique]
    have he : (default : Path X A 0) = Fin.elim0 := Subsingleton.elim _ _
    rw [he]
    linarith [mul_nonneg hf (hc s)]
  | succ n ih =>
    let g (a : Fin A) (i : Tables D N m) (t : X) :=
      (law sink (f i) π n ((s,a)::hist) t).mean (fun y => v i (Fin.cons (a,t) y))
    have hstep (a : Fin A) := (edge s a).bind (b := b) hf (g a) (fun t =>
      ih t ((s,a)::hist) (fun i y => v i (Fin.cons (a,t) y)) (fun y => h _))
    apply (Can.mix (π hist s) (fun i a =>
      (nextLaw sink (f i s a)).mean (g a i) - (b + fee * c s)) hstep).weaken
    intro i
    rw [Law.minus, Law.const]
    apply le_of_eq
    unfold Law.mean
    rw [path_sum]
    simp only [law, Kernel.weight, Fin.cons_zero, Fin.tail_cons, g, Law.mean, mul_assoc, mul_sum]

end HorizonFree
