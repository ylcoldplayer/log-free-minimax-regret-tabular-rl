import HorizonFree.PlanMeas
import HorizonFree.Interaction

/-!
# Policies and learners with explicit reward observations

The action at a step sees the current state separately from the preceding
(state, action, reward) triples. Completed episodes also retain each successor,
including the final one. The reverse history lists agree with the convention
in Kernel and Run. Steps inside a completed episode use chronological indices.
-/

noncomputable section
namespace HorizonFree
open Kernel Size States

abbrev ObsHistory (X : Type) (A : ℕ) := List (X × Fin A × ℝ)
abbrev ObsPath (X : Type) (A n : ℕ) := Fin n → X × Fin A × ℝ × X
abbrev ObsPlan (X : Type) (A : ℕ) := ObsHistory X A → X → Law (Fin A)
abbrev ObsLearner (X : Type) (A n : ℕ) := List (ObsPath X A n) → ObsPlan X A

variable {X : Type} {A n m u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {τ : ℝ}

/-- Pointwise seed measurability at fixed full observable histories. -/
def ObsMeas (L : Ω → ObsLearner X A n) : Prop :=
  ∀ past h s a, Measurable fun ω => (L ω past h s).p a

namespace Observed

def history (r : X → Fin A → ℝ) (h : History X A) : ObsHistory X A :=
  h.map fun z => (z.1, z.2, r z.1 z.2)

theorem history_cons (r : X → Fin A → ℝ) (h : History X A) (s : X) (a : Fin A) :
    history r ((s,a)::h) = (s,a,r s a)::history r h := rfl

/-- Record the pre-action state, action, reward and successor at each step. -/
def record (s₀ : X) (r : X → Fin A → ℝ) : {n : ℕ} → Path X A n → ObsPath X A n
  | 0, _ => Fin.elim0
  | _+1, y => Fin.cons (s₀, (y 0).1, r s₀ (y 0).1, (y 0).2)
      (record (y 0).2 r (Fin.tail y))

/-- A comparator policy receives the same deterministic reward feedback. -/
def compilePlan (r : X → Fin A → ℝ) (π : ObsPlan X A) : Plan X A :=
  fun h s => π (history r h) s

/-- Every policy on reduced histories has a realization on full histories
that simply ignores the recorded rewards. -/
theorem compilePlan_surjective (r : X → Fin A → ℝ) : Function.Surjective (compilePlan r) := by
  intro π
  refine ⟨fun h s => π (h.map fun z => (z.1,z.2.1)) s, ?_⟩
  funext h s
  simp [compilePlan, history, List.map_map, Function.comp_def]

theorem iSup_comp {β : Type*} [SupSet β] (r : X → Fin A → ℝ) (V : Plan X A → β) :
    (⨆ π : ObsPlan X A, V (compilePlan r π)) = ⨆ π : Plan X A, V π :=
  (compilePlan_surjective r).iSup_comp V

def compile (s₀ : X) (r : X → Fin A → ℝ) (L : ObsLearner X A n) :
    Run.Learner (Path X A n) (Plan X A) :=
  fun past h s => L (past.map (record s₀ r)) (history r h) s

theorem compile_eq (s₀ : X) (r : X → Fin A → ℝ) (L : ObsLearner X A n)
    (past : List (Path X A n)) :
    compile s₀ r L past = compilePlan r (L (past.map (record s₀ r))) := rfl

theorem action (s₀ : X) (r : X → Fin A → ℝ) (L : ObsLearner X A n)
    (past : List (Path X A n)) (h : History X A) (s : X) :
    compile s₀ r L past h s = L (past.map (record s₀ r)) (history r h) s := rfl

theorem meas (s₀ : X) (r : X → Fin A → ℝ) {L : Ω → ObsLearner X A n}
    (h : ObsMeas L) (past : List (Path X A n)) :
    PlanMeas (fun ω => compile s₀ r (L ω) past) :=
  fun hist s a => h (past.map (record s₀ r)) (history r hist) s a

/-- Sum of the displayed rewards, in chronological order. -/
def obsReturn (y : ObsPath X A n) : ℝ :=
  ((List.ofFn y).map (fun z => z.2.2.1)).sum

section Actual

variable [Fintype X]

def rewardFn (f : X → Fin A → Move X) : X → Fin A → ℝ := fun s a => reward (f s a)

/-- The displayed rewards sum to the exact return, before any clipping. -/
theorem obs_return (f : X → Fin A → Move X) (s : X) (y : Path X A n) :
    obsReturn (record s (rewardFn f) y) = (rewards f n s y).sum := by
  induction n generalizing s with
  | zero => simp [obsReturn, rewards]
  | succ n ih =>
    rw [record, obsReturn, List.ofFn_cons, List.map_cons, List.sum_cons,
      rewards, List.sum_cons, ← ih]
    rfl

/-- One path evaluated directly using the rewards shown to the policy. -/
def obsWeight (z : X) (f : X → Fin A → Move X) (π : ObsPlan X A) :
    (k : ℕ) → ObsHistory X A → X → Path X A k → ℝ
  | 0, _, _, _ => 1
  | k+1, h, s, y =>
    (π h s).p (y 0).1 * ((nextLaw z (f s (y 0).1)).p (y 0).2 *
      obsWeight z f π k ((s, (y 0).1, reward (f s (y 0).1))::h) (y 0).2 (Fin.tail y))

theorem plan_weight (z : X) (f : X → Fin A → Move X) (π : ObsPlan X A)
    (k : ℕ) (h : History X A) (s : X) (y : Path X A k) :
    (law z f (compilePlan (rewardFn f) π) k h s).p y =
      obsWeight z f π k (history (rewardFn f) h) s y := by
  change Kernel.weight _ _ _ _ _ _ _ = _
  induction k generalizing h s with
  | zero => rfl
  | succ k ih =>
    rw [Kernel.weight, obsWeight, ih]
    rfl

theorem path_weight (z s₀ : X) (f : X → Fin A → Move X) (L : ObsLearner X A n)
    (past : List (Path X A n)) (k : ℕ) (h : History X A) (s : X) (y : Path X A k) :
    (law z f (compile s₀ (rewardFn f) L past) k h s).p y =
      obsWeight z f (L (past.map (record s₀ (rewardFn f)))) k (history (rewardFn f) h) s y :=
  plan_weight z f _ k h s y

/-- The recursively weighted product of fully observed episodes. -/
def obsRun (z s₀ : X) (f : X → Fin A → Move X) (L : ObsLearner X A n) :
    (k : ℕ) → List (ObsPath X A n) → Run.Plays (Path X A n) k → ℝ
  | 0, _, _ => 1
  | k+1, past, plays =>
    obsWeight z f (L past) n [] s₀ (plays 0) *
      obsRun z s₀ f L k (record s₀ (rewardFn f) (plays 0) :: past) (Fin.tail plays)

/-- Compiling reproduces the law on complete plays at every horizon and seed. -/
theorem run_weight (z s₀ : X) (f : X → Fin A → Move X) (L : ObsLearner X A n)
    (k : ℕ) (past : List (Path X A n)) (plays : Run.Plays (Path X A n) k) :
    (Run.law (fun π => law z f π n [] s₀) (compile s₀ (rewardFn f) L) k past).p plays =
      obsRun z s₀ f L k (past.map (record s₀ (rewardFn f))) plays := by
  change Run.weight _ _ _ _ _ = _
  induction k generalizing past with
  | zero => rfl
  | succ k ih =>
    rw [Run.weight, obsRun, path_weight, ih]
    rfl

end Actual

local instance stateFinite (m u : ℕ) : Fintype (State m u) := inferInstance

/-- On supported trajectories the bounded representative agrees with the
reward sum actually shown to the learner. -/
theorem base_return (e : Setup m u A) (π : Paper.Base m u A)
    (y : Path (State m u) A (H m)) (hy : 0 < (baseLaw e π).p y) :
    obsReturn (record start (rewardFn (step e)) y) = baseReward e y := by
  have hb := return_bound e (supported sink (step e) π (h := []) (s := start) (y := y) hy)
  rw [obs_return, baseReward, clipped, min_eq_right hb.2.1, max_eq_right hb.1]

theorem extra_return (e : Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1) (π : Paper.Extra m u A)
    (y : Path (Option (State m u)) A (H m)) (hy : 0 < (extraLaw e hτ h₁ π).p y) :
    obsReturn (record (some start) (rewardFn (extraStep e hτ h₁)) y) = extraReward e hτ h₁ y := by
  have hb := extra_return_bound e hτ h₁ (supported (some sink) (extraStep e hτ h₁) π
      (h := []) (s := some start) (y := y) hy)
  rw [obs_return, extraReward, clipped, min_eq_right hb.2.1, max_eq_right hb.1]

def base (e : Setup m u A) (L : ObsLearner (State m u) A (H m)) :
    Run.Learner (Path (State m u) A (H m)) (Paper.Base m u A) :=
  compile start (rewardFn (step e)) L

def extra (e : Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    (L : ObsLearner (Option (State m u)) A (H m)) :
    Run.Learner (Path (Option (State m u)) A (H m)) (Paper.Extra m u A) :=
  compile (some start) (rewardFn (extraStep e hτ h₁)) L

/-- The compiler can use any reference label table. -/
theorem base_known (e e' : Setup m u A) (L : ObsLearner (State m u) A (H m)) :
    base e L = base e' L := by
  have h : rewardFn (step e) = rewardFn (step e') :=
    funext fun s => funext fun a => reward_known e e' s a a
  unfold base
  rw [h]

theorem extra_known (e e' : Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    (L : ObsLearner (Option (State m u)) A (H m)) :
    extra e hτ h₁ L = extra e' hτ h₁ L := by
  have h : rewardFn (extraStep e hτ h₁) = rewardFn (extraStep e' hτ h₁) :=
    funext fun s => funext fun a => extra_reward_known e e' hτ h₁ s a a
  unfold extra
  rw [h]

theorem base_meas (e : Setup m u A) {L : Ω → ObsLearner (State m u) A (H m)}
    (h : ObsMeas L) (past : List (Path (State m u) A (H m))) :
    PlanMeas (fun ω => base e (L ω) past) :=
  meas start (rewardFn (step e)) h past

theorem extra_meas (e : Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    {L : Ω → ObsLearner (Option (State m u)) A (H m)} (h : ObsMeas L)
    (past : List (Path (Option (State m u)) A (H m))) :
    PlanMeas (fun ω => extra e hτ h₁ (L ω) past) :=
  meas (some start) (rewardFn (extraStep e hτ h₁)) h past

end Observed
end HorizonFree
