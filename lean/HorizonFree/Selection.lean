import HorizonFree.InformedDP
import HorizonFree.Guesses

/-! Choosing one label table before drawing the run. The learner's
quantity X is measured in return units above the common baseline. -/
noncomputable section
namespace HorizonFree
open Size States
local instance stateFiniteSelection (m u : ℕ) : Fintype (State m u) := inferInstance

variable {m u A K : ℕ} {τ : ℝ}

theorem select_table (hm : 2^20 ≤ m) (hu : m = 2^u) (ha : 2 ≤ A) (hτ : 0 < τ)
    (hk : burnIn m A / τ ≤ K) (hpos : 0 < A * N m) (hN : m ≤ A * N m)
    (X : Labels m A → ℝ)
    (hx : (Availability.tableLaw (D m) hpos hN).mean X ≤
      0.006*K*(m:ℝ)^2*Envelope.unit m (gamma m A K τ)) :
    ∃ i, 1.02 * riskBound m u A K τ + 12 * X i <
      K * ((Paper.values (Paper.family hm hu ha hτ hk)).best i - baseline m) := by
  obtain ⟨hK,hγ,_⟩ := large_K hm ha hτ hk
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hm' : (2:ℝ)^20 ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hb : 0 < (B m : ℝ) := Nat.cast_pos.mpr (B_pos (by omega))
  have hn : 0 < ((A * N m : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  have hs : ((S m u : ℝ) + 1) * A ≤
      100 * (m:ℝ)^2 * B m * m * (↑(A * N m : ℕ) : ℝ) := by
    exact_mod_cast count_actions (m := m) (u := u) (A := A) (by omega)
  let s := Envelope.unit m (gamma m A K τ)
  have hscale : riskBound m u A K τ ≤ K * (m:ℝ)^2 * s / 2 := by
    refine (scale hm' hb hn (by positivity) (by positivity) hτ hK' hs).trans_eq ?_
    unfold s Envelope.unit gamma
    ring
  have hp : 0 < K * (m:ℝ)^2 * s := by unfold s Envelope.unit; positivity
  let p := Availability.tableLaw (D m) hpos hN
  let v := Paper.values (Paper.family hm hu ha hτ hk)
  have hi : K * (59/100 * (m:ℝ)^2 * s + baseline m) < K * p.mean v.best :=
    mul_lt_mul_of_pos_left (informed_dp hm hu ha hτ hk hpos hN) hK'
  change p.mean X ≤ 0.006*K*(m:ℝ)^2*s at hx
  by_contra! h
  have hc : p.mean (fun i => K * (v.best i - baseline m)) ≤
      p.mean (fun i => 1.02 * riskBound m u A K τ + 12 * X i) := p.mono h
  rw [Law.factor, Law.minus, Law.const, Law.plus, Law.const, Law.factor] at hc
  linarith only [hscale,hp,hi,hx,hc]

theorem risk_room (hm : 2^20 ≤ m) (_hu : m = 2^u) (ha : 2 ≤ A)
    (hτ : 0 < τ) (h₁ : τ ≤ 1) (hk : burnIn m A / τ ≤ K) :
    10 * Real.sqrt K ≤ riskBound m u A K τ / 50 := by
  have ht : 10 * Real.sqrt K ≤ meanBound m u A K / 50 :=
    fluctuation_room (by exact_mod_cast hm) (enough_states hm) (by exact_mod_cast ha)
      (Nat.cast_pos.mpr (large_K hm ha hτ hk).1)
  have hl : 0 < Real.log m := by linarith [log_large (m := m) (by exact_mod_cast hm)]
  apply ht.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (base_le_risk hm).trans
  unfold riskBound target
  apply mul_le_mul_of_nonneg_left _ (by unfold κ; positivity)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hτ h₁)

end HorizonFree
