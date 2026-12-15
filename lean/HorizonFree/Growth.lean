import HorizonFree.Size
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
The asymptotic part of the size lemma. The state count estimate is uniform
in the report depth. It applies in particular along the powers of two.
-/
namespace HorizonFree.Size
open HorizonFree.Clock Filter Real
open scoped Topology

variable {m u : ℕ}

theorem N_le_S (hm : 1 ≤ m) : N m ≤ S m u := by
  have h := (B_pos hm).trans (B_le_D hm)
  exact (Nat.le_mul_of_pos_left _ h).trans (state_bounds hm).1

theorem B_le_W (hm : 1 ≤ m) : B m ≤ W m := by
  have he : B m ≤ 2 * modes m (C m) + m * C m + 2 := by unfold B; omega
  exact Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (show 2 ≤ base m by have := base_ge hm; omega) _).trans
    (Nat.pow_le_pow_right (by have := base_ge hm; omega) he))

theorem S_le_sq (hm : 4 ≤ m) : S m u ≤ N m ^ 2 := by
  have hm' : 1 ≤ m := by omega
  have hW : 64 ≤ W m := by have := base_le m; unfold base at this; omega
  have h1 : 33 * m^2 + 12 ≤ 45 * W m ^ 2 := by
    have h2 := Nat.pow_le_pow_left (m_le hm') 2
    have h3 := Nat.one_le_pow 2 (W m) (W_pos hm')
    omega
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul h1 (B_le_W hm')) (m_le hm')
  have h3 : (33 * m^2 + 12) * B m * m + 2 ≤ N m := by
    change _ ≤ W m ^ 8
    have ha := Nat.mul_le_mul_right (W m ^ 4) hW
    have hb := Nat.one_le_pow 4 (W m) (W_pos hm')
    have hc := Nat.pow_le_pow_right (W_pos hm') (show 5 ≤ 8 by decide)
    linarith only [ha,hb,hc,h2]
  have h4 := Nat.mul_le_mul_right (N m) h3
  linarith only [h4, N_pos hm', (state_bounds (u := u) hm').2]

theorem B_formula (m : ℕ) : B m = (20*m)*(4*m)^(m^2) := by
  unfold B C modes lastSpacing
  ring

theorem B_lb (hm : 1 ≤ m) : 20*m ≤ B m := by
  rw [B_formula]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem log_N (m : ℕ) :
    log (N m) = 8 * (2 * (B m : ℝ) + m * (C m : ℝ) + 2) * log (16*(m:ℝ)) := by
  have h : N m = ((16*m) ^ (2 * B m + m * C m + 2)) ^ 8 := rfl
  rw [h]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_B (hm : 1 ≤ m) :
    log (B m) = log (20*(m:ℝ)) + (m:ℝ)^2 * log (4*(m:ℝ)) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [B_formula]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  rfl



theorem log_m_lb (hm : 20 ≤ m) : 1 ≤ log (m:ℝ) := by
  have h : (20:ℝ) ≤ m := by exact_mod_cast hm
  have hx : exp 1 ≤ m := by linarith [Real.exp_one_lt_three]
  simpa using Real.log_le_log (Real.exp_pos 1) hx

theorem log_S_bounds (hm : 20 ≤ m) :
    (B m : ℝ) ≤ log (S m u) ∧ log (S m u) ≤ (B m : ℝ)^3 := by
  have hm' : 1 ≤ m := by omega
  have hmR : (20:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hb : (20:ℝ)*m ≤ B m := by exact_mod_cast B_lb hm'
  have hb' : (64:ℝ) ≤ B m := by linarith
  have hC : (B m : ℝ) = 10*m*(C m : ℝ) := by
    unfold B modes
    push_cast
    rfl
  have hleft : (B m : ℝ) ≤ 8 * (2 * (B m : ℝ) + m * (C m : ℝ) + 2) := by linarith
  have hright : 2 * (8 * (2 * (B m : ℝ) + m * (C m : ℝ) + 2)) ≤ (B m : ℝ)^2 := by
    nlinarith only [hC,hb']
  have hl : 1 ≤ log (16*(m:ℝ)) :=
    (log_m_lb hm).trans (Real.log_le_log hp (by linarith))
  have hu : log (16*(m:ℝ)) ≤ B m :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have hN : (0:ℝ) < N m := by exact_mod_cast N_pos hm'
  have hsn : (N m : ℝ) ≤ S m u := by exact_mod_cast N_le_S hm'
  have hns : (S m u : ℝ) ≤ (N m : ℝ)^2 := by
    exact_mod_cast S_le_sq (m := m) (by omega)
  constructor
  · apply le_trans _ (Real.log_le_log hN hsn)
    rw [log_N]
    simpa only [mul_one] using mul_le_mul hleft hl zero_le_one (by positivity)
  · apply (Real.log_le_log (hN.trans_le hsn) hns).trans
    rw [Real.log_pow, log_N]
    push_cast
    rw [← mul_assoc, pow_succ (B m:ℝ) 2]
    exact mul_le_mul hright hu (by linarith) (by positivity)

theorem log_B_bounds (hm : 20 ≤ m) :
    (m:ℝ)^2 ≤ log (B m) ∧ log (B m) ≤ 4*(m:ℝ)^2 * log m := by
  have hmR : (20:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hx := log_m_lb hm
  have h1 : 1 ≤ log (4*(m:ℝ)) := hx.trans (Real.log_le_log hp (by linarith))
  have h2 : log (4*(m:ℝ)) ≤ log ((m:ℝ)^2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h3 : log (20*(m:ℝ)) ≤ log ((m:ℝ)^2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h4 : 0 ≤ log (20*(m:ℝ)) := Real.log_nonneg (by linarith)
  rw [Real.log_pow] at h2 h3
  push_cast at h2 h3
  rw [log_B (by omega : 1 ≤ m)]
  constructor
  · linarith only [h4, mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m:ℝ)^2 by positivity)]
  · have h5 : 1 ≤ (m:ℝ)^2 := by nlinarith
    linarith only [h3,mul_le_mul_of_nonneg_left h2 (show 0 ≤ (m:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right h5 (show 0 ≤ log (m:ℝ) by linarith)]

theorem loglog_S_bounds (hm : 20 ≤ m) :
    (m:ℝ)^2 ≤ log (log (S m u)) ∧ log (log (S m u)) ≤ 12*(m:ℝ)^2 * log m := by
  have hb : (0:ℝ) < B m := by exact_mod_cast B_pos (m := m) (by omega)
  obtain ⟨hl,hu⟩ := log_S_bounds (u := u) hm
  obtain ⟨h1,h2⟩ := log_B_bounds hm
  refine ⟨h1.trans (Real.log_le_log hb hl), (Real.log_le_log (hb.trans_le hl) hu).trans ?_⟩
  rw [Real.log_pow]
  push_cast
  linarith only [h2]

/-- Explicit sandwich for the term hidden by the little-o notation. -/
theorem triple_log_bounds (hm : 20 ≤ m) :
    2 ≤ log (log (log (S m u))) / log m ∧
    log (log (log (S m u))) / log m ≤
      2 + log 12 / log m + log (log m) / log m := by
  have hmR : (20:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hx : 0 < log (m:ℝ) := by linarith [log_m_lb hm]
  obtain ⟨hl,hu⟩ := loglog_S_bounds (u := u) hm
  have hp2 : 0 < (m:ℝ)^2 := by positivity
  have h1 := Real.log_le_log hp2 hl
  have h2 := Real.log_le_log (hp2.trans_le hl) hu
  rw [Real.log_pow] at h1
  rw [Real.log_mul (by positivity) hx.ne',
      Real.log_mul (by positivity) hp2.ne', Real.log_pow] at h2
  push_cast at h1 h2
  refine ⟨(le_div_iff₀ hx).mpr h1, (div_le_iff₀ hx).mpr ?_⟩
  rw [add_mul, add_mul, div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne']
  linarith only [h2]

/-- The limit is uniform in u, so one may use any choice of report depth.
For m a power of two the paper takes u = log₂ m. -/
theorem triple_log_limit (u : ℕ → ℕ) :
    Tendsto (fun m : ℕ => log (log (log (S m (u m)))) / log m) atTop (𝓝 2) := by
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => log 12 / log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun m : ℕ => log (log m) / log m) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have h3 : Tendsto (fun m : ℕ => 2 + log 12 / log m + log (log m) / log m)
      atTop (𝓝 2) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (2:ℝ))).add h1).add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
  · filter_upwards [eventually_ge_atTop 20] with m hm
    exact (triple_log_bounds hm).1
  · filter_upwards [eventually_ge_atTop 20] with m hm
    exact (triple_log_bounds hm).2

theorem triple_log_powers :
    Tendsto (fun u : ℕ => log (log (log (S (2^u) u))) / log ((2:ℝ)^u)) atTop (𝓝 2) := by
  have ht : Tendsto (fun u : ℕ => 2^u) atTop (atTop : Filter ℕ) :=
    tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) tendsto_id
  have hl := (triple_log_limit (fun m => Nat.log 2 m)).comp ht
  simpa only [Function.comp_def, Nat.log_pow (by decide : 1 < 2), Nat.cast_pow,
    Nat.cast_ofNat] using hl
end HorizonFree.Size
