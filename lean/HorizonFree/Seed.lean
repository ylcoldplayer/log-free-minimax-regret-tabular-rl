import HorizonFree.RunNoise

/-!
# Integration over the private seed

The auxiliary random seed can have any probability law. For a fixed
seed the finite episode law still samples actions from the policies
selected by the learner. All measurability hypotheses are pointwise
in the observable history and episode outcome.
-/

noncomputable section
namespace HorizonFree.Run

open MeasureTheory Finset
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {U Y : Type} [Fintype Y]
    (ν : Measure Ω)

/-- Average a path statistic first under the conditional interaction law,
then over the private seed. -/
def avg (p : U → Law Y) (L : Ω → Learner Y U) (K : ℕ) (f : Ω → Plays Y K → ℝ) : ℝ :=
  ∫ ω, (law p (L ω) K []).mean (f ω) ∂ν

def chance (p : U → Law Y) (L : Ω → Learner Y U) (K : ℕ)
    (E : Ω → Plays Y K → Prop) : ℝ :=
  avg ν p L K (fun ω y => if E ω y then 1 else 0)

variable [IsProbabilityMeasure ν] {C B : ℝ}

theorem integrable_mean (p : U → Law Y) (L : Ω → Learner Y U) (K : ℕ)
    (f : Ω → Plays Y K → ℝ)
    (hp : ∀ h y, Measurable fun ω => (p (L ω h)).p y)
    (hm : ∀ y, Measurable fun ω => f ω y) (hb : ∀ ω y, |f ω y| ≤ C) :
    Integrable (fun ω => (law p (L ω) K []).mean (f ω)) ν := by
  have hmeas : Measurable (fun ω => (law p (L ω) K []).mean (f ω)) :=
    Finset.measurable_fun_sum _ (fun y _ => (meas_weight p L hp K [] y).mul (hm y))
  refine (integrable_const C).mono' hmeas.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs]
  let q := law p (L ω) K []
  apply abs_le.mpr
  exact ⟨(q.const (-C)).symm.le.trans (q.mono fun y => (abs_le.mp (hb ω y)).1),
    (q.mono fun y => (abs_le.mp (hb ω y)).2).trans (q.const C).le⟩

omit [Fintype Y] in
theorem abs_total_le (L : Learner Y U) (g : U → Y → ℝ) (hb : ∀ u y, |g u y| ≤ C)
    (K : ℕ) (h : List Y) (y : Plays Y K) :
    |total L g K h y| ≤ K * C := by
  induction K generalizing h with
  | zero => simp [total]
  | succ k ih =>
    rw [total, Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * C)]
    exact (abs_add_le _ _).trans (add_le_add (hb _ _) (ih _ _))

theorem integrable_total (p : U → Law Y) (L : Ω → Learner Y U) (K : ℕ)
    (g : U → Y → ℝ)
    (hp : ∀ h y, Measurable fun ω => (p (L ω h)).p y)
    (hm : ∀ h y, Measurable fun ω => g (L ω h) y) (hb : ∀ u y, |g u y| ≤ C) :
    Integrable (fun ω => (law p (L ω) K []).mean (total (L ω) g K [])) ν :=
  integrable_mean ν p L K (fun ω => total (L ω) g K []) hp (meas_total L g hm K [])
    (fun ω => abs_total_le (L ω) g hb K [])

/-- The simultaneous success indicator of two total statistics is
integrable even at atoms of either threshold event. -/
theorem integrable_success (p : U → Law Y) (L : Ω → Learner Y U) (K : ℕ)
    (r g : U → Y → ℝ) (b : ℝ)
    (hp : ∀ h y, Measurable fun ω => (p (L ω h)).p y)
    (hr : ∀ h y, Measurable fun ω => r (L ω h) y)
    (hg : ∀ h y, Measurable fun ω => g (L ω h) y) :
    Integrable (fun ω => (law p (L ω) K []).mean
      (fun y => if b ≤ total (L ω) r K [] y ∧ b ≤ total (L ω) g K [] y then 1 else 0)) ν := by
  refine integrable_mean ν p L K (C := 1) _ hp ?_ ?_
  · intro y
    exact Measurable.ite ((measurableSet_le measurable_const (meas_total L r hr K [] y)).inter
      (measurableSet_le measurable_const (meas_total L g hg K [] y))) measurable_const measurable_const
  · intro ω y
    split <;> norm_num

/-- A per-seed bound under a common prior is preserved after averaging
over an arbitrary private seed. -/
theorem prior_avg {I : Type} [Fintype I] (P : Law I) (p : I → U → Law Y)
    (L : Ω → Learner Y U) (K : ℕ) (g : I → U → Y → ℝ)
    (hp : ∀ i h y, Measurable fun ω => (p i (L ω h)).p y)
    (hm : ∀ i h y, Measurable fun ω => g i (L ω h) y)
    (hb : ∀ i u y, |g i u y| ≤ C)
    (h : ∀ ω, P.mean (fun i => (law (p i) (L ω) K []).mean (total (L ω) (g i) K [])) ≤ B) :
    P.mean (fun i => avg ν (p i) L K (fun ω => total (L ω) (g i) K [])) ≤ B := by
  let F (i : I) (ω : Ω) := (law (p i) (L ω) K []).mean (total (L ω) (g i) K [])
  have hi (i : I) : Integrable (fun ω => P.p i * F i ω) ν :=
    (integrable_total ν (p i) L K (g i) (hp i) (hm i) (hb i)).const_mul _
  change (∑ i, P.p i * ∫ ω, F i ω ∂ν) ≤ B
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const B) h).trans ?_
  simp

end HorizonFree.Run
end
