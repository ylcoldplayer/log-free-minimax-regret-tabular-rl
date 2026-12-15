import HorizonFree.Credit
import HorizonFree.Paper

/-!
# Charging actual trajectories to the adaptive search experiment

At an arm-tree node in layer ℓ there are m²−ℓ draws left. The transition
to the report tree consumes the draw, so the entire rest of that layer
has one unit less. At the additional branch the initial credit is τm².
-/

namespace HorizonFree
noncomputable section
open Finset Kernel Size States
open scoped Classical

variable {m u A K : ℕ} {τ γ fee b : ℝ}
local instance stateFinite (m u : ℕ) : Fintype (State m u) := inferInstance

namespace Physical

private theorem eq_law {X : Type} [Fintype X] {p q : Law X} (h : ∀ x, p.p x = q.p x) :
    p = q := by
  have he := funext h
  cases p; cases q; congr

private theorem point_eval {X : Type} [Fintype X] (x : X) (c : X → ℝ) :
    (point x).mean c = c x := by simp [Law.mean, point]

private theorem push_comp {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (q : Law X)
    (f : X → Y) (g : Y → Z) : push (push q f) g = push q (fun x => g (f x)) := by
  apply eq_law
  intro z
  change (push q f).mean (fun y => (point (g y)).p z) = _
  rw [Law.push_mean]
  rfl

/-- Map an edge by any relabeling of states that does not increase credit. -/
private theorem map_edge {D N : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {hg : γ ∈ Set.Icc (0:ℝ) 1} {p : Tables D N m → Law X}
    {c : X → ℝ} {d : Y → ℝ} {r : ℝ} (h : Edge hg c r p)
    (f : X → Y) (le : ∀ x, d (f x) ≤ c x) :
    Edge hg d r (fun i => push (p i) f) := by
  cases h with
  | known q hq =>
    apply Edge.known
    rw [Law.push_mean]
    exact (q.mono le).trans hq
  | pull a g h =>
    simp only [push_comp]
    exact Edge.pull a _ (fun y => (add_le_add (le (g y)) le_rfl).trans (h y))

def credit : State m u → ℝ
  | .inl false => (m:ℝ)^2
  | .inl true => 0
  | .inr (.inl _) => (m:ℝ)^2
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr ⟨ℓ, _, ⟨_, .inl _⟩⟩)) => (m:ℝ)^2 - ℓ.val
  | .inr (.inr (.inr ⟨ℓ, _, ⟨_, .inr _⟩⟩)) => (m:ℝ)^2 - ℓ.val - 1

theorem credit_nonneg (s : State m u) : 0 ≤ credit s := by
  rcases s with (_|_)|v|w|⟨ℓ, k, i, v|v⟩
  · exact sq_nonneg _
  · exact le_rfl
  · exact sq_nonneg _
  · exact le_rfl
  · exact sub_nonneg.mpr (by exact_mod_cast ℓ.isLt.le : (ℓ.val:ℝ) ≤ (m:ℝ)^2)
  · have hl : (ℓ.val:ℝ) + 1 ≤ (m:ℝ)^2 := by exact_mod_cast ℓ.isLt
    change 0 ≤ (m:ℝ)^2 - ℓ.val - 1
    linarith

private theorem following_credit (hu : 0 < u) (ℓ : ℕ) (h : ℓ ≤ m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) :
    credit (following hu ℓ h k i) = (m:ℝ)^2 - ℓ := by
  by_cases he : ℓ < m^2
  · unfold following
    rw [dif_pos he]
    rfl
  · have e : ℓ = m^2 := by omega
    subst ℓ
    unfold following
    rw [dif_neg he, Nat.cast_pow, sub_self]
    rfl

private theorem reset_credit (hm : 1 ≤ m) (x : Reset m) :
    credit (resetStep (u := u) hm x) = (m:ℝ)^2 := by
  rcases x with ⟨k,i,j,t⟩
  dsimp [resetStep]
  split
  · rfl
  · change (m:ℝ)^2 - ((0 : ℕ):ℝ) = _
    simp

private theorem terminal_credit (hu : m = 2^u) (a : Fin A) (x : Final m u) :
    (nextLaw sink (terminalStep hu a x)).mean credit = 0 := by
  rcases x with ⟨k, i, node|⟨r,t⟩⟩
  · dsimp [terminalStep, nextLaw]
    rw [point_eval]
    unfold reportStep
    split <;> rfl
  · dsimp [terminalStep]
    split <;> rw [nextLaw, point_eval] <;> rfl

private theorem reset_mean (hm : 1 ≤ m) :
    (resetLaw (u := u) hm).mean credit = (m:ℝ)^2 := by
  unfold resetLaw
  rw [Law.push_mean]
  exact Law.const _ _


variable (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
  (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (hg : gamma m A K τ ∈ Set.Icc (0:ℝ) 1)

private theorem arm_edge (a : Fin A) (ℓ : Fin (m^2)) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ.val)) (v : Prefixes (d m u + 1)) :
    Edge hg credit ((m:ℝ)^2 - ℓ.val)
      (fun l : Labels m A => nextLaw sink (armStep (Paper.family hm hu ha hτ hk l) ℓ k i a v)) := by
  by_cases h : v.1.val < d m u
  · simp only [armStep, dif_pos h, nextLaw]
    apply Edge.known
    rw [point_eval]
    exact le_rfl
  · have he : v.1.val = d m u := by omega
    let g := Fintype.equivFinOfCardEq (group_card m) ⟨ℓ,i,k⟩
    let arm := Fintype.equivFinOfCardEq (arm_card hu A) (cast (congrArg Bits he) v.2, a)
    have hu' : 0 < u := by
      by_contra hzero
      have : u = 0 := by omega
      rw [this, pow_zero] at hu
      omega
    simp only [armStep, dif_neg h, nextLaw]
    refine Edge.pull (g, arm) (fun y => activeNode ℓ k i (.inr (y,.inl (reportRoot hu')))) ?_
    intro y
    change (m:ℝ)^2 - ℓ.val - 1 + 1 ≤ (m:ℝ)^2 - ℓ.val
    linarith

/-- All physical states are covered, including off-schedule and frozen ones. -/
theorem base_edges (s : State m u) (a : Fin A) :
    Edge hg credit (credit s)
      (fun l : Labels m A => nextLaw sink (step (Paper.family hm hu ha hτ hk l) s a)) := by
  have hm' : 1 ≤ m := by omega
  rcases s with (_|_)|v|w|⟨ℓ, k, i, z|⟨y,node|⟨r,t⟩⟩⟩
  · exact Edge.known (resetLaw hm') (reset_mean hm').le
  · exact Edge.known (point sink) (point_eval sink credit).le
  · apply Edge.known (point (resetStep hm' v))
    rw [point_eval, reset_credit]
    exact le_rfl
  · exact Edge.known (nextLaw sink (terminalStep hu a w)) (terminal_credit hu a w).le
  · exact arm_edge hm hu ha hτ hk hg a ℓ k i z
  · dsimp only [step, activeStep, nextLaw]
    apply Edge.known (point (reportStep hu a node
      (fun v => activeNode ℓ k i (.inr (y,.inl v)))
      (fun r => activeNode ℓ k i (.inr (y,.inr ⟨r,⟨0,(active_chain hu ℓ.isLt i r).1⟩⟩)))))
    rw [point_eval]
    unfold reportStep
    split <;> exact le_rfl
  · dsimp only [step, activeStep]
    by_cases h : t.val+1 < activeWait m u (spacing m ℓ.val) (modeAt m ℓ.val i.val) r.val
    · simp only [dif_pos h, nextLaw]
      apply Edge.known
      rw [point_eval]
      exact le_rfl
    · simp only [dif_neg h, nextLaw]
      have hu' : 0 < u := by
        by_contra hzero
        have : u = 0 := by omega
        rw [this, pow_zero] at hu
        omega
      apply Edge.known (point (following hu' (ℓ.val+1) ℓ.isLt
        (score_step k y r).exists.choose (next_mode hm' ℓ.isLt i r).exists.choose))
      rw [point_eval, following_credit, Nat.cast_add, Nat.cast_one]
      change (m:ℝ)^2 - ((ℓ.val:ℝ) + 1) ≤ (m:ℝ)^2 - ℓ.val - 1
      linarith

def extraCredit (τ : ℝ) : Option (State m u) → ℝ
  | none => 0
  | some (.inl false) => τ * (m:ℝ)^2
  | some s => credit s

theorem extra_nonneg (s : Option (State m u)) (hτ : 0 < τ) : 0 ≤ extraCredit τ s := by
  rcases s with _|((_ | _)|s)
  · exact le_rfl
  · exact mul_nonneg hτ.le (sq_nonneg _)
  · exact le_rfl
  · exact credit_nonneg _

private theorem extra_le (h₁ : τ ≤ 1) (s : State m u) : extraCredit τ (some s) ≤ credit s := by
  rcases s with (_|_)|s
  · exact mul_le_of_le_one_left (sq_nonneg _) h₁
  · exact le_rfl
  · exact le_rfl

private theorem push_some_mass {X : Type} [Fintype X] (p : Law X) (x : X) :
    (push p some).p (some x) = p.p x := by simp [push, point]

private theorem push_some (e : Setup m u A) (h₁ : τ ≤ 1) (s : State m u)
    (hs : s ≠ start) (a : Fin A) :
    nextLaw (some sink) (extraStep e hτ h₁ (some s) a) =
      push (nextLaw sink (step e s a)) some := by
  apply eq_law
  rintro (_|x)
  · rw [(active_branch e hτ h₁ s s hs a).2.2]
    simp [push, point]
  · rw [(active_branch e hτ h₁ s x hs a).2.1]
    exact (push_some_mass _ _).symm

private theorem extra_start (h₁ : τ ≤ 1) (hm' : 1 ≤ m) :
    ((resetLaw (u := u) hm').branch hτ h₁).mean (extraCredit τ) = τ * (m:ℝ)^2 := by
  have he (p : Law (State m u)) : (p.branch hτ h₁).mean (extraCredit τ) =
      τ * p.mean (fun x => extraCredit τ (some x)) := by
    unfold Law.mean
    rw [Fintype.sum_option]
    simp only [Law.branch, show extraCredit (u := u) (m := m) τ none = 0 from rfl,
      mul_zero, zero_add, mul_assoc, ← mul_sum]
  rw [he]
  unfold resetLaw
  rw [Law.push_mean]
  exact congrArg (τ * ·) (Law.const _ _)

theorem extra_edges (h₁ : τ ≤ 1) (s : Option (State m u)) (a : Fin A) :
    Edge hg (extraCredit τ) (extraCredit τ s)
      (fun l : Labels m A =>
        nextLaw (some sink) (extraStep (Paper.family hm hu ha hτ hk l) hτ h₁ s a)) := by
  rcases s with _|s
  · exact Edge.known (point (some sink)) (point_eval (some sink) (extraCredit τ)).le
  by_cases hs : s = start
  · subst s
    have hm' : 1 ≤ m := by omega
    exact Edge.known ((resetLaw hm').branch hτ h₁) (extra_start hτ h₁ hm').le
  have he : extraCredit τ (some s) = credit s := by
    rcases s with (_|_)|s
    · exact (hs rfl).elim
    · rfl
    · rfl
  rw [he]
  simp only [push_some hτ _ h₁ s hs a]
  exact map_edge (base_edges hm hu ha hτ hk hg s a) some (extra_le h₁)

end Physical

/-- Any trajectory-dependent continuation under the actual kernel can be
implemented for a charge of at most m² queries per episode. -/
theorem physical_base (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (hg : gamma m A K τ ∈ Set.Icc (0:ℝ) 1)
    (hf : 0 ≤ fee) (π : Paper.Base m u A)
    (v : Labels m A → Path (State m u) A (H m) → ℝ)
    (h : ∀ y, Can hg fee (fun i => v i y - b)) :
    Can hg fee (fun i => (baseLaw (Paper.family hm hu ha hτ hk i) π).mean (v i) -
      (b + fee * ((m:ℝ)^2))) :=
  play_can Physical.credit_nonneg hf sink (fun i => step (Paper.family hm hu ha hτ hk i))
    (Physical.base_edges hm hu ha hτ hk hg) π (H m) start [] b v h

/-- In the extra-state kernel the initial known coin reduces the expected
query charge to τm². -/
theorem physical_extra (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (hk : burnIn m A / τ ≤ K)
    (hg : gamma m A K τ ∈ Set.Icc (0:ℝ) 1)
    (hf : 0 ≤ fee) (π : Paper.Extra m u A)
    (v : Labels m A → Path (Option (State m u)) A (H m) → ℝ)
    (h : ∀ y, Can hg fee (fun i => v i y - b)) :
    Can hg fee (fun i => (extraLaw (Paper.family hm hu ha hτ hk i) hτ h₁ π).mean (v i) -
      (b + fee * (τ * (m:ℝ)^2))) :=
  play_can (fun s => Physical.extra_nonneg s hτ) hf (some sink)
    (fun i => extraStep (Paper.family hm hu ha hτ hk i) hτ h₁)
    (Physical.extra_edges hm hu ha hτ hk hg h₁) π (H m) (some start) [] b v h

end
end HorizonFree
