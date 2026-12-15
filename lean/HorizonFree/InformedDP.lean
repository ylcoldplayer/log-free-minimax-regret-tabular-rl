import HorizonFree.FlowBounds
import HorizonFree.BlockLower
import HorizonFree.Potential
import HorizonFree.Paper

/-!
# Lower bound on the optimal value of the physical kernel

Follow the truthful branch of the clock and, when possible, select an
arm labelled with the current context. The payment increment is exact.
The continuation is nonnegative in excess of the new baseline, so it
can be compared from below to its fair-row average with factor 1−γ.
The resulting potential is linear in the availability indicators.
-/

noncomputable section
namespace HorizonFree

namespace InformedDP
open Size States Kernel Flow Finset

variable {m A u ℓ K : ℕ} {γ τ : ℝ}
local instance stateFinite (m u : ℕ) : Fintype (State m u) := inferInstance

def gain (e : Setup m u A) : Weights m :=
  fun x => Availability.hasGood x.2 (fun b => e.labels (x.1,b))

theorem gain_nonneg (e : Setup m u A) (x : Query.Pair (D m) m) : 0 ≤ gain e x := by
  unfold gain Availability.hasGood
  split <;> norm_num

private theorem exists_arm (e : Setup m u A) (ha : 2 ≤ A)
    (g : Fin (D m)) (j : Fin m) :
    ∃ b : Fin (A * N m), gain e (g,j) = if e.labels (g,b) = some j then 1 else 0 := by
  unfold gain Availability.hasGood
  by_cases h : ∃ b, e.labels (g,b) = some j
  · obtain ⟨b,hb⟩ := h
    exact ⟨b, by simp [hb, show ∃ b, e.labels (g,b) = some j from ⟨b,hb⟩]⟩
  · push Not at h
    exact ⟨⟨0, Nat.mul_pos (by omega) (N_pos e.positive)⟩, by simp [h]⟩

def timeLeft (ℓ : ℕ) (i : Fin (modeCount m ℓ)) (j : Fin m) : ℕ :=
  2 * W m * (m^2-ℓ+1) + Clock.offset m (spacing m ℓ) (modeAt m ℓ i.val) (j.val+1)

/-- A truthful report leaves exactly the target time in the next group. -/
theorem time_step (hu : m = 2^u) (hlt : ℓ < m^2) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    timeLeft ℓ i j - (d m u + 1) -
      (Clock.duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (j.val+1) - (d m u + 1)) =
    timeLeft (ℓ+1) (nextI hlt i j) j := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  have he : spacing m (ℓ+1) = Clock.advance m (spacing m ℓ) := by
    unfold spacing Clock.advance
    rw [Nat.pow_succ]
    ring
  have hd := (active_chain hu hlt i j).2.2
  have ht := (active_mode hm hlt i).shorter (valid_report j)
  unfold timeLeft
  rw [nextI, (next_mode hm hlt i j).exists.choose_spec, he]
  rw [Nat.sub_sub, Nat.add_sub_of_le (show d m u + 1 ≤
    Clock.duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (j.val+1) by omega)]
  unfold Clock.duration
  change 2 * W m * _ + _ - (2 * W m + _ - _) = _
  rw [show m^2 - ℓ = m^2 - (ℓ+1) + 1 by omega, Nat.mul_add _ _ 1, Nat.mul_one]
  omega

theorem initial_time (x : Resets m) : Blocks.initialTime x = timeLeft 0 (resetI x) x.2.1 := by
  simp [Blocks.initialTime, timeLeft, resetI_mode, spacing]

private theorem transfer (hg : γ ∈ Set.Icc (0:ℝ) 1) (l : Option (Fin m))
    {f : Bits m → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (1-γ) * (uniform (Bits m)).mean f ≤ (signs hg l).mean f := by
  unfold Law.mean
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sign_compare hg l y).1 (hf y)

def slope (e : Setup m u A) := e.bias / (32 * (m:ℝ))

def targetValue (e : Setup m u A) (ℓ : ℕ) (h : ℓ ≤ m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) : ℝ :=
  payAt k j + slope e * (1 - e.bias)^(m^2-ℓ) * pot (gain e) ℓ h k i j

private theorem arithmetic {x y s : ℝ} {n : ℕ}
    (hg : γ ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hs : 0 ≤ s)
    {z : ℝ} (hz : (1-γ)*y ≤ z) :
    s * (1-γ)^(n+1) * (x + y) ≤ s * x + s * (1-γ)^n * z := by
  have h₀ := sub_nonneg.mpr hg.2
  have hu : (1-γ)^(n+1) ≤ 1 := pow_le_one₀ h₀ (by linarith [hg.1])
  have hy := mul_le_mul_of_nonneg_left hz (show 0 ≤ s * (1-γ)^n by positivity)
  have ha := mul_le_mul_of_nonneg_left hu (mul_nonneg hs hx)
  rw [pow_succ] at ha ⊢
  linarith only [ha,hy]

/-- Conditional on the selected good arm (or any arm when none is good). -/
theorem choose_arm (e : Setup m u A) (ha : 2 ≤ A) (hlt : ℓ < m^2)
    (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    ∃ b : Fin (A * N m), targetValue e ℓ hlt.le k i j ≤
      (signs e.hg (e.labels (group hlt k i,b))).mean
       (fun y => targetValue e (ℓ+1) hlt (nextK k y j) (nextI hlt i j) j) := by
  obtain ⟨b,hb⟩ := exists_arm e ha (group hlt k i) j
  refine ⟨b, ?_⟩
  unfold targetValue
  rw [Law.plus, Law.factor, payment_mean, pot_step _ hlt,
    show m^2-ℓ = m^2-(ℓ+1)+1 by omega, ← hb, add_assoc]
  refine add_le_add le_rfl (arithmetic e.hg ?_ ?_ ?_)
  · split
    · exact gain_nonneg _ _
    · exact le_rfl
  · exact div_nonneg e.hg.1 (by positivity)
  · exact transfer e.hg _ (fun y => pot_nonneg (gain_nonneg e) _ _ _ _ _)


theorem best_le_values (c : Labels m A → Setup m u A) (ha : 2 ≤ A) (l : Labels m A) :
    Blocks.best (c l) (H m) start ≤ (Paper.values c).best l := by
  obtain ⟨π,hπ⟩ := Blocks.attain (c l) ha (H m) start
  have he : (Paper.values c).value l π = Blocks.V (c l) π (H m) [] start :=
    eval_clipped sink (step (c l)) π id (fun _ h =>
      ⟨(return_bound (c l) h).1, (return_bound (c l) h).2.1⟩)
  rw [← hπ, ← he]
  apply le_ciSup _ π
  refine ⟨1, ?_⟩
  rintro _ ⟨σ,rfl⟩
  exact ((Paper.values c).bounded l σ).2

private theorem damping (hm : 2^20 ≤ m) (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (hsmall : γ ≤ 1 / (m:ℝ)^4) :
    99999/100000 ≤ (1-γ)^(m^2) := by
  have hm' : 1000 ≤ (m:ℝ) := by exact_mod_cast (show 1000 ≤ m by omega)
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hb := one_add_mul_le_pow (a := -γ) (by linarith [hg.2]) (m^2)
  rw [← sub_eq_add_neg, Nat.cast_pow] at hb
  have hc : (m:ℝ)^2 * γ ≤ 1 / 100000 := by
    apply (mul_le_mul_of_nonneg_left hsmall (sq_nonneg (m:ℝ))).trans
    field_simp
    nlinarith
  linarith

/-- The average of each weight is the probability of at least one good
arm in the specified row of the prior. No labels occur in the recursion
for the fair-row potential other than in the weights themselves. -/
theorem prior_gain (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (hpos : 0 < A * N m) (hN : m ≤ A * N m)
    (x : Query.Pair (D m) m) :
    (Availability.tableLaw (D m) hpos hN).mean
      (fun l => gain (Paper.family hm hu ha hτ hk l) x) =
        1 - (1 - 1 / ((A * N m : ℕ) : ℝ))^(A * N m) := by
  change (Query.iid (Fin (D m)) (Availability.rowLaw hpos hN)).mean
    (fun l => Availability.hasGood x.2 (l x.1)) = _
  rw [← Query.resample x.1]
  simp only [Function.update_self, Availability.row_probability, Law.const]

theorem prior_potential (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (hk : burnIn m A / τ ≤ K) (hpos : 0 < A * N m) (hN : m ≤ A * N m) :
    (63/100) * (15 / 16 * (m:ℝ)^2) ≤ (Availability.tableLaw (D m) hpos hN).mean
      (fun l => resetPot (gain (Paper.family hm hu ha hτ hk l))) := by
  rw [reset_mean _ (fun l => gain (Paper.family hm hu ha hτ hk l))]
  simp_rw [prior_gain hm hu ha hτ hk hpos hN]
  refine (mul_le_mul_of_nonneg_left (reset_lower (m := m) (by omega))
    (by norm_num : (0:ℝ) ≤ 63/100)).trans ?_
  rw [← reset_mul]
  exact reset_mono fun _ => by simpa only [mul_one] using HorizonFree.availability hpos

private theorem numeric (hm : 2^20 ≤ m) (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (hγ : 0 < γ) (hsmall : γ ≤ 1 / (m:ℝ)^4) {z : ℝ}
    (hz : (63/100) * (15 / 16 * (m:ℝ)^2) ≤ z) :
    59/100 * (m:ℝ)^2 * (γ / (32*(m:ℝ))) + baseline m <
    baseline m + (γ / (32*(m:ℝ))) * (1-γ)^(m^2) * z := by
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := mul_le_mul (damping hm hg hsmall) hz (by positivity)
    (pow_nonneg (sub_nonneg.mpr hg.2) _)
  have hp : 59/100 * (m:ℝ)^2 < (1-γ)^(m^2) * z := by
    linarith only [hs, sq_pos_of_pos hm₀]
  linarith only [mul_lt_mul_of_pos_left hp (show 0 < γ / (32*(m:ℝ)) by positivity)]

/-- Bellman lower bound at every truthful on-time entry of the actual MDP. -/
theorem layer_value (e : Setup m u A) (ha : 2 ≤ A)
    (ℓ : ℕ) (h : ℓ ≤ m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m) :
    targetValue e ℓ h k i j ≤ Blocks.best e (timeLeft ℓ i j) (following e.hu' ℓ h k i) := by
  induction h using Nat.decreasingInduction generalizing k with
  | self =>
    have ht : 2 * W m + Clock.offset m (C m) (modeAt m (m^2) i.val) (j.val+1) =
        timeLeft (m^2) i j := by
      simp only [timeLeft, Nat.sub_self, zero_add, mul_one]
      rfl
    have hl := Blocks.terminal_lower e ha (timeLeft (m^2) i j) k i j
    rw [if_pos ht.le] at hl
    rw [targetValue, pot_end, mul_zero, add_zero]
    exact hl
  | of_succ ℓ h ih =>
    obtain ⟨b,hb⟩ := choose_arm e ha h k i j
    refine le_trans hb (le_trans ?_ (Blocks.active_lower e ha (timeLeft ℓ i j) ℓ h k i b))
    apply Law.mono
    intro y
    have hr := Blocks.report_lower e ha (timeLeft ℓ i j - (d m u + 1)) ℓ h k i y j
    rw [time_step e.hu h i j] at hr
    exact le_trans (ih _ _) hr

/-- The initial transition gives the uniform average over resets. -/
private theorem start_value (e : Setup m u A)
    (ha : 2 ≤ A) :
    baseline m + slope e * (1-e.bias)^(m^2) * resetPot (gain e) ≤ Blocks.best e (H m) start := by
  apply le_trans _ (Blocks.reset_lower e ha)
  rw [baseline, resetPot, ← Information.avg_mul, ← Information.avg_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  rw [initial_time, Blocks.initial_following e.hu']
  have hx := layer_value e ha 0 (Nat.zero_le _) (resetK x) (resetI x) x.2.1
  rw [targetValue, Nat.sub_zero] at hx
  exact hx

end InformedDP

open Size States Kernel InformedDP
local instance stateFiniteDP (m u : ℕ) : Fintype (State m u) := inferInstance

/-- Average optimal value of the actual hard family. The comparator is
implemented by the Bellman optimum using the actual state and action spaces. -/
theorem informed_dp {m u A K : ℕ} {τ : ℝ}
    (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A) (hτ : 0 < τ)
    (hk : burnIn m A / τ ≤ K) (hpos : 0 < A * Size.N m) (hN : m ≤ A * Size.N m) :
    59/100 * (m : ℝ)^2 * (gamma m A K τ / (32*(m:ℝ))) + baseline m <
      (Availability.tableLaw (Size.D m) hpos hN).mean (Paper.values (Paper.family hm hu ha hτ hk)).best := by
  let c := Paper.family hm hu ha hτ hk
  let p := Availability.tableLaw (Size.D m) hpos hN
  let s := gamma m A K τ / (32*(m:ℝ))
  let a := s * (1-gamma m A K τ)^(m^2)
  have hl : p.mean (fun l => baseline m + a * Flow.resetPot (gain (c l))) ≤
      p.mean (Paper.values c).best := by
    exact p.mono fun l => le_trans (start_value (c l) ha) (best_le_values c ha l)
  rw [Law.plus, Law.const, Law.factor] at hl
  obtain ⟨_, hg, hγ⟩ := large_K hm ha hτ hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hi : gamma m A K τ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hg.le, hγ.trans (div_le_self zero_le_one (one_le_pow₀ hm'))⟩
  exact lt_of_lt_of_le (numeric hm hi hg hγ (prior_potential hm hu ha hτ hk hpos hN)) hl

end HorizonFree
end
