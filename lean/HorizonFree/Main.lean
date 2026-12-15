import HorizonFree.Bounds
import HorizonFree.Comparator

/-! # Conditional main results

The probability space of learner runs can be arbitrary. Label tables and
individual episode outcomes are finite. The interface "Represented" lists
the remaining obligations for any implementation of an MDP and learner.
Neither an existence proof of that representation nor a universal theorem
over learners is asserted here. -/
noncomputable section
namespace HorizonFree
open MeasureTheory Finset

abbrev Labels (m A : ℕ) := Availability.Table (Size.D m) (A * Size.N m) m

/-- A family of return laws on the active branch, indexed by the labeling i
and the selected policy π. -/
structure Values (I U J : Type) [Fintype J] where
  law : I → U → Law J
  reward : I → U → J → ℝ
  unit : ∀ i π x, reward i π x ∈ Set.Icc (0:ℝ) 1

namespace Values
variable {I U J Ω : Type} [Fintype J]

def value (v : Values I U J) (i : I) (π : U) := (v.law i π).mean (v.reward i π)
def best (v : Values I U J) (i : I) := ⨆ π, v.value i π
def gap (v : Values I U J) (π : I → ℕ → Ω → U) (i : I) (t : ℕ) (w : Ω) :=
  v.best i - v.value i (π i t w)

theorem bounded (v : Values I U J) (i : I) (π : U) : v.value i π ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact ((v.law i π).const 0).symm.le.trans ((v.law i π).mono (fun j => (v.unit i π j).1))
  · exact ((v.law i π).mono (fun j => (v.unit i π j).2)).trans ((v.law i π).const 1).le

def risk {V : Type} {τ : ℝ} (v : Values I U J) (r : V → U)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (i : I) (π : V) :=
  ((v.law i (r π)).branch hτ h₁).cvar (Law.payoff (v.reward i (r π))) τ

def riskGap {V : Type} {τ : ℝ} (v : Values I U J) (r : V → U)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (π : I → ℕ → Ω → V) (i : I) (t : ℕ) (w : Ω) :=
  (⨆ a, v.risk r hτ h₁ i a) - v.risk r hτ h₁ i (π i t w)

theorem transfer {V : Type} {τ : ℝ} (v : Values I U J) (r : V → U)
    (hs : Function.Surjective r) (hτ : 0 < τ) (h₁ : τ ≤ 1) (π : I → ℕ → Ω → V) :
    v.riskGap r hτ h₁ π = v.gap (fun i t w => r (π i t w)) := by
  funext i t w
  exact cvar_gap (v.law i) (v.reward i) (fun a j => (v.unit i a j).2) r hs hτ h₁ (π i t w)
end Values

variable {m A u K : ℕ} {τ : ℝ}
  {U V J Ω Seed : Type} [Fintype J] [Fintype Seed] [mΩ : MeasurableSpace Ω]
  {μ : Labels m A → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {v : Values (Labels m A) U J} {π : Labels m A → ℕ → Ω → U}
  {X : Labels m A → ℕ → Ω → ℝ}

abbrev InformedModel (m A K : ℕ) (τ : ℝ) (Seed : Type) [Fintype Seed] :=
  Comparator.Model (Size.D m) (A * Size.N m) m (gamma m A K τ) Seed

/-- Conditional on a labeling, each X is a fresh expected stopped count.
The same X occurs both in the comparison trees and the prior replay.
These fields are the precise boundary of the learner reduction. -/
structure Represented (K : ℕ) (τ : ℝ) (μ : Labels m A → Measure Ω)
    (v : Values (Labels m A) U J) (π : Labels m A → ℕ → Ω → U)
    (e : InformedModel m A K τ Seed) (X : Labels m A → ℕ → Ω → ℝ) : Prop where
  countInt : ∀ i t, t < K → Integrable (X i t) (μ i)
  gapInt : ∀ i t, t < K → Integrable (v.gap π i t) (μ i)
  trees : ∀ i t, t < K → ∀ w, Matchup m (gamma m A K τ) (e.count i) (X i t w) (v.gap π i t w)
  replay : ∀ t < K, Replay (Size.B m) (Size.D m) (A * Size.N m) m K τ (gamma m A K τ)
    (averageCount (Availability.tableLaw _ e.arms e.enough) μ X t)

variable {e : InformedModel m A K τ Seed}

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Represented.comparison (h : Represented K τ μ v π e X) (hm : 2^20 ≤ m)
    (ha : 2 ≤ A) (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) :
    Comparison (Availability.tableLaw _ e.arms e.enough) μ m ((m:ℝ)^2) K
      (gamma m A K τ) e.count (fun i => total (X i) K) (fun i => total (v.gap π i) K) := by
  obtain ⟨hK, _, hg⟩ := large_K hm ha hτ hk
  have hm₀ : 1 ≤ m := by omega
  have hcom : Comparator _ _ _ _ e.total := Comparator.model e rfl
  exact assemble hm hK hτ (Size.B_pos hm₀) (Size.arms hm ha) (Size.D_bounds hm₀).1
    (Size.D_bounds hm₀).2 (by rw [mul_comm τ]; exact (div_le_iff₀ hτ).mp hk) rfl
    h.countInt h.gapInt h.trees h.replay (hcom.bound hm hg)

/-- The history σ-field at t includes the choice of policy at t. The
return is observed by t+1, and the conditional return equals the policy value. -/
structure Returns (K : ℕ) (μ : Labels m A → Measure Ω)
    (v : Values (Labels m A) U J) (π : Labels m A → ℕ → Ω → U)
    (G : Labels m A → ℕ → Ω → ℝ) (F : Labels m A → Filtration ℕ mΩ) : Prop where
  before : ∀ i t, t < K → StronglyMeasurable[F i t] (fun w => v.value i (π i t w))
  after : ∀ i t, t < K → StronglyMeasurable[F i (t+1)] (G i t)
  unit : ∀ i t, t < K → ∀ᵐ w ∂μ i, G i t w ∈ Set.Icc (0:ℝ) 1
  mean : ∀ i t, t < K → (μ i)[G i t | F i t] =ᵐ[μ i] fun w => v.value i (π i t w)

variable {G : Labels m A → ℕ → Ω → ℝ} {F : Labels m A → Filtration ℕ mΩ}

def errorTerm (v : Values (Labels m A) U J) (π : Labels m A → ℕ → Ω → U)
    (G : Labels m A → ℕ → Ω → ℝ) (i : Labels m A) (t : ℕ) (w : Ω) :=
  v.value i (π i t w) - G i t w

theorem Returns.noise (h : Returns K μ v π G F) (i : Labels m A) :
    Centered (μ i) (errorTerm v π G i) K ∧
      ∀ t < K, ∀ᵐ w ∂μ i, |errorTerm v π G i t w| ≤ 1 := by
  have hb : ∀ t < K, ∀ᵐ w ∂μ i, |errorTerm v π G i t w| ≤ 1 := by
    intro t ht
    filter_upwards [h.unit i t ht] with w hw
    obtain ⟨h₁, h₂⟩ := v.bounded i (π i t w)
    unfold errorTerm
    exact abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
  refine ⟨Centered.of_adapted (F := F i) ?_ ?_ hb, hb⟩
  · intro t ht
    exact ((h.before i t ht).mono ((F i).mono (Nat.le_succ _))).sub (h.after i t ht)
  · intro t ht
    have hv := Integrable.of_mem_Icc 0 1
      ((h.before i t ht).mono ((F i).le t)).aemeasurable
      (Filter.Eventually.of_forall fun w => v.bounded i (π i t w)) (μ := μ i)
    have hg := Integrable.of_mem_Icc 0 1
      ((h.after i t ht).mono ((F i).le _)).aemeasurable (h.unit i t ht)
    refine (condExp_sub hv hg (F i t)).trans ?_
    rw [condExp_of_stronglyMeasurable ((F i).le t) (h.before i t ht) hv]
    exact (Filter.EventuallyEq.rfl.sub (h.mean i t ht)).trans (by simp)

/-- Conditional form of (thm:main). Both regret variables use one label table. -/
theorem main_bound {e : InformedModel m A K 1 Seed}
    (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A) (hk : burnIn m A ≤ K)
    (h : Represented K 1 μ v π e X) (ret : Returns K μ v π G F) :
    let r := fun i => total (v.gap π i) K
    let g := fun i => total (fun t w => v.best i - G i t w) K
    let b := meanBound m u A K
    ∃ i, b ≤ (∫ w, r i w ∂μ i) ∧ b ≤ (∫ w, g i w ∂μ i) ∧
      0.9 ≤ (μ i).real {w | b ≤ r i w ∧ b ≤ g i w} := by
  intro r g b
  have hc := h.comparison hm ha zero_lt_one (by simpa)
  have he : g = fun i w => r i w + total (errorTerm v π G i) K w := by
    funext i w
    unfold g r total
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => by unfold Values.gap errorTerm; ring
  rw [he]
  exact mean_conclusion hm hu ha hk hc (fun i => (ret.noise i).1) (fun i => (ret.noise i).2)

/-- Conditional form of (cor:cvar). The bound uses S+1 states. -/
theorem cvar_bound (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (hk : burnIn m A / τ ≤ K)
    (r : V → U) (hs : Function.Surjective r) (π' : Labels m A → ℕ → Ω → V)
    (h : Represented K τ μ v (fun i t w => r (π' i t w)) e X) :
    let b := riskBound m u A K τ
    let reg := fun i => total (v.riskGap r hτ h₁ π' i) K
    ∃ i, b ≤ (∫ w, reg i w ∂μ i) ∧ 0.9 ≤ (μ i).real {w | b ≤ reg i w} := by
  rw [v.transfer r hs hτ h₁ π']
  exact risk_conclusion hm hu ha hτ hk (h.comparison hm ha hτ hk)

end HorizonFree
