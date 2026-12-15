import HorizonFree.Paper

/-! Measurability of the finite trajectory and policy values as the
learner's private random seed varies over an arbitrary measurable space. -/
namespace HorizonFree
open Kernel Size States

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type} {m u A : ℕ} {τ : ℝ}

/-- Each probability of an action at a fixed history and current state
is a measurable function of the private random seed. -/
def PlanMeas (L : Ω → Kernel.Plan X A) : Prop :=
  ∀ hist s a, Measurable fun ω => (L ω hist s).p a

local instance stateFinitePlanMeas (m u : ℕ) : Fintype (State m u) := inferInstance

namespace PlanMeas

theorem law [Fintype X] {L : Ω → Plan X A} (h : PlanMeas L)
    (z : X) (f : X → Fin A → Move X) (n : ℕ) (hist : History X A) (s : X)
    (y : Path X A n) :
    Measurable fun ω => (Kernel.law z f (L ω) n hist s).p y := by
  change Measurable fun ω => Kernel.weight z f (L ω) n hist s y
  induction n generalizing hist s with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Kernel.weight]
    exact (h hist s (y 0).1).mul
      (measurable_const.mul (ih ((s,(y 0).1)::hist) (y 0).2 (Fin.tail y)))

theorem restrict {L : Ω → Plan (Option X) A} (h : PlanMeas L) :
    PlanMeas (fun ω => Kernel.restrict (L ω)) :=
  fun hist s a => h (embedHist hist) (some s) a

theorem base {L : Ω → Paper.Base m u A} (h : PlanMeas L)
    (c : Labels m A → Setup m u A) (i : Labels m A) (y : Path (State m u) A (H m)) :
    Measurable fun ω => (baseLaw (c i) (L ω)).p y :=
  h.law sink (step (c i)) (H m) [] start y

theorem extra {L : Ω → Paper.Extra m u A} (h : PlanMeas L)
    (c : Labels m A → Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1)
    (i : Labels m A) (y : Path (Option (State m u)) A (H m)) :
    Measurable fun ω => (extraLaw (c i) hτ h₁ (L ω)).p y :=
  h.law (some sink) (extraStep (c i) hτ h₁) (H m) [] (some start) y

theorem value {L : Ω → Paper.Base m u A} (h : PlanMeas L)
    (c : Labels m A → Setup m u A) (i : Labels m A) :
    Measurable fun ω => (Paper.values c).value i (L ω) := by
  change Measurable fun ω => ∑ y, (baseLaw (c i) (L ω)).p y * baseReward (c i) y
  exact Finset.measurable_fun_sum _ (fun y _ => (h.base c i y).mul measurable_const)

theorem risk {L : Ω → Paper.Extra m u A} (h : PlanMeas L)
    (c : Labels m A → Setup m u A) (hτ : 0 < τ) (h₁ : τ ≤ 1) (i : Labels m A) :
    Measurable fun ω => Paper.riskValue c hτ h₁ i (L ω) := by
  simp only [Paper.active_value]
  exact h.restrict.value c i

end PlanMeas

namespace Paper
variable (c : Labels m A → Setup m u A)

theorem base_mean (i : Labels m A) (π : Base m u A) :
    (baseLaw (c i) π).mean (baseReward (c i)) = (values c).value i π := rfl

theorem base_unit (i : Labels m A) (y : Path (State m u) A (H m)) :
    baseReward (c i) y ∈ Set.Icc (0:ℝ) 1 :=
  clipped_unit _ _ y

theorem extra_unit (hτ : 0 < τ) (h₁ : τ ≤ 1) (i : Labels m A)
    (y : Path (Option (State m u)) A (H m)) :
    extraReward (c i) hτ h₁ y ∈ Set.Icc (0:ℝ) 1 :=
  clipped_unit _ _ y

end Paper
end HorizonFree
