import HorizonFree.Schedule

/-! The physical policy can be arbitrary and can depend on the entire
within-episode history. The tables share the same policy, not the same
probability of reaching a particular history. -/
noncomputable section
namespace HorizonFree.Envelope
open States Kernel Size Flow InformedDP Finset

variable {m u A K : ℕ} {τ : ℝ}
local instance stateFinite (m u : ℕ) : Fintype (State m u) := inferInstance

theorem layer (hm : 2^20 ≤ m) (hu : m = 2^u) (hu' : 0 < u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (hg : gamma m A K τ ∈ Set.Icc (0:ℝ) 1)
    (π : Blocks.Agent m u A) (ℓ : ℕ) (h : ℓ ≤ m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) (T : ℕ) (hist : Blocks.Hist m u A)
    (w : Labels m A → ℝ) (hw : ∀ l, 0 ≤ w l) :
    Bound (gamma m A K τ) w ℓ h k i T
      (Blocks.WVal (Paper.family hm hu ha hτ hk) w π T hist (following hu' ℓ h k i)) := by
  let c := Paper.family hm hu ha hτ hk
  induction h using Nat.decreasingInduction generalizing k T hist w with
  | self =>
    obtain ⟨r,hr⟩ := Blocks.terminal_upper hu hu' ha c w π T hist k i
    exact terminal (by omega) hw k i r hr
  | of_succ ℓ h ih =>
    obtain ⟨a,f,ha'⟩ := Blocks.active_upper hu hu' ha c w π T hist ℓ h k i
    let wy := update hg w (group h k i) a
    have hy (y l) : 0 ≤ wy y l := mul_nonneg (hw l) (Law.nn _ _)
    have cont (y : Bits m) :
        ∃ (r : Fin m) (V : ℝ),
          Blocks.WVal c (wy y) π (T-(d m u+1)) f (Blocks.reports hu' ℓ h k i y) ≤ V ∧
          Bound (gamma m A K τ) (wy y) (ℓ+1) h (nextK k y r) (nextI h i r)
            (after u T i r) V := by
      obtain ⟨r,g,hr⟩ := Blocks.report_upper hu hu' ha c (wy y) π (T-(d m u+1)) f ℓ h k i y
      exact ⟨r,_,hr,ih _ _ _ g _ (hy y)⟩
    constructor
    · intro ht
      apply ha'.trans
      refine sum_nonpos fun y _ => ?_
      obtain ⟨r,V,hv,hb⟩ := cont y
      exact hv.trans (hb.late (late_step hu h i r ht))
    intro j θ ht v hp hv
    refine ha'.trans (le_trans ?_ (combined hg h k i j hv hp a))
    refine sum_le_sum fun y _ => ?_
    obtain ⟨r,V,hv',hb⟩ := cont y
    exact hv'.trans (report hm hu hg (large_K hm ha hτ hk).2.2 h k i j r ht hw hp hv a y hb)

/-- The physical policy's positive excess can always be charged to a
terminal guess in the adaptive-query experiment. -/
theorem policy_guess (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (hg : gamma m A K τ ∈ Set.Icc (0:ℝ) 1)
    (π : Paper.Base m u A) {fee : ℝ} :
    Can hg fee (fun l => max ((Paper.values (Paper.family hm hu ha hτ hk)).value l π -
      baseline m) 0 / price m (gamma m A K τ)) := by
  let c := Paper.family hm hu ha hτ hk
  obtain ⟨_,hg₀,hs⟩ := large_K hm ha hτ hk
  have hn : 0 < A * N m := by have := Size.arms hm ha; omega
  have hu' : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega, pow_zero] at hu
    omega
  apply as_guess hm hn hg hg₀ hs (fun i => (Paper.values c).value i π)
  intro w v hw hp hv
  have he (l : Labels m A) : (Paper.values c).value l π = Blocks.V (c l) π (H m) [] start :=
    eval_clipped sink (step (c l)) π id (fun _ h =>
      ⟨(return_bound (c l) h).1, (return_bound (c l) h).2.1⟩)
  simp_rw [he]
  obtain ⟨f,hf⟩ := Blocks.reset_upper hu hu' ha c w π
  refine hf.trans ?_
  rw [baseline, resetPot, ← Information.avg_mul, ← Information.avg_mul, ← Information.avg_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  rw [initial_time, Blocks.initial_following hu']
  exact (layer hm hu hu' ha hτ hk hg π 0 (Nat.zero_le _) (resetK x) (resetI x)
    _ (f x) w hw).gain x.2.1 0 ⟨Nat.zero_le _,by simp⟩ v hp hv

end HorizonFree.Envelope
