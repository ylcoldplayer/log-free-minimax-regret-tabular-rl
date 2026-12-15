import HorizonFree.InformedDP
import HorizonFree.Guesses

/-! Backward induction with a slack allowance on the physical clock. -/
noncomputable section
namespace HorizonFree.Envelope
open States Kernel Size Clock Flow InformedDP Finset

variable {m u A ℓ T θ : ℕ} {γ V : ℝ}

def minimum (m ℓ : ℕ) := 2 * W m * (m^2-ℓ+1)
def Ready (i : Fin (modeCount m ℓ)) (j : Fin m) (θ T : ℕ) :=
  4*θ ≤ gap m (spacing m ℓ) (modeAt m ℓ i.val) (j.val+1+1) ∧
    T ≤ timeLeft ℓ i j + θ
def after (u T : ℕ) (i : Fin (modeCount m ℓ)) (r : Fin m) :=
  T - (d m u + 1) -
    (duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) - (d m u + 1))

private theorem min_step (h : ℓ < m^2) :
    minimum m ℓ = minimum m (ℓ+1) + 2*W m := by
  unfold minimum
  rw [show m^2-ℓ=m^2-(ℓ+1)+1 by omega, Nat.mul_succ]

private theorem after_eq (hu : m = 2^u) (h : ℓ < m^2) (i : Fin (modeCount m ℓ)) (r : Fin m) :
    after u T i r =
      T - duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) := by
  have hd := (active_chain hu h i r).2.2
  unfold after
  rw [Nat.sub_sub, Nat.add_sub_of_le (by omega)]

theorem late_step (hu : m = 2^u) (h : ℓ < m^2) (i : Fin (modeCount m ℓ)) (r : Fin m)
    (ht : T < minimum m ℓ) : after u T i r < minimum m (ℓ+1) := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  have hd : 2 * W m ≤ duration m (C m) (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1) :=
    ((active_mode hm h i).duration_bounds (valid_report r)).1
  have hp : 0 < minimum m (ℓ+1) := by have := W_pos hm; unfold minimum; positivity
  rw [min_step h] at ht
  rw [after_eq hu h]
  omega

theorem too_high (hu : m = 2^u) (h : ℓ < m^2) {i : Fin (modeCount m ℓ)} {j r : Fin m}
    (ht : Ready i j θ T) (hr : j < r) : after u T i r < minimum m (ℓ+1) := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  have hb := (active_mode hm h i).up (valid_report j) (valid_report r) ht.1
    (Nat.succ_lt_succ hr)
  have ht' : T ≤ minimum m ℓ + offset m (spacing m ℓ) (modeAt m ℓ i.val) (j.val+1) + θ := ht.2
  have hp : 0 < minimum m (ℓ+1) := by have := W_pos hm; unfold minimum; positivity
  rw [min_step h] at ht'
  rw [after_eq hu h]
  unfold duration
  unfold W at ht'
  omega

theorem on_time (hu : m = 2^u) (h : ℓ < m^2) {i : Fin (modeCount m ℓ)} {j r : Fin m}
    (ht : Ready i j θ T) (hr : r ≤ j) :
    ∃ θ', Ready (nextI h i r) r θ' (after u T i r) := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  have hb := (active_mode hm h i).down (valid_report j) (valid_report r) ht.1
    (Nat.succ_le_succ hr)
  have he : spacing m (ℓ+1) = advance m (spacing m ℓ) := by
    unfold spacing advance
    rw [Nat.pow_succ]
    ring
  refine ⟨offset m (spacing m ℓ) (modeAt m ℓ i.val) (j.val+1) + θ -
    offset m (spacing m ℓ) (modeAt m ℓ i.val) (r.val+1), ?_, ?_⟩
  · rw [nextI, (next_mode hm h i r).exists.choose_spec, he]
    exact hb.2
  · rw [← time_step hu h i r]
    have ha := ht.2
    unfold timeLeft at ha ⊢
    unfold after
    omega

structure Bound (γ : ℝ) (w : Labels m A → ℝ) (ℓ : ℕ) (h : ℓ ≤ m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) (T : ℕ) (V : ℝ) : Prop where
  late : T < minimum m ℓ → V ≤ 0
  gain : ∀ (j : Fin m) (θ : ℕ), Ready i j θ T → ∀ v : Weights m,
    (∀ x, 0 ≤ v x) → Covers w v →
    V ≤ mass w * payAt k j + unit m γ * inflation m ℓ γ * pot v ℓ h k i j

private theorem pay_nn (k : Fin (scores m)) (j : Fin m) : 0 ≤ payAt k j :=
  le_trans (by norm_num : (0:ℝ) ≤ 3/8) (payment_bounds k j).1

theorem terminal (hm : 1 ≤ m) {w : Labels m A → ℝ} (hw : ∀ l, 0 ≤ w l)
    (k : Fin (scores m)) (i : Fin (modeCount m (m^2))) (r : Fin m)
    (hb : V ≤ ∑ l, w l * (if 2*W m + offset m (C m) (modeAt m (m^2) i.val) (r.val+1) ≤ T
        then Policy.pay m (r.val+1) (score m k) else 0)) :
    Bound γ w (m^2) le_rfl k i T V := by
  rw [← sum_mul] at hb
  have hw' : 0 ≤ ∑ l, w l := sum_nonneg fun l _ => hw l
  constructor
  · intro h
    simp only [minimum, Nat.sub_self, zero_add, mul_one] at h
    rw [if_neg (by omega), mul_zero] at hb
    exact hb
  intro j θ ht v _ _
  rw [pot_end, mul_zero, add_zero]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hw'
  split
  · next he =>
    have hl := mode_layer hm (le_refl (m^2)) i.isLt
    rw [Nat.sub_self] at hl
    have ht' := ht.2
    simp only [timeLeft, Nat.sub_self, zero_add, mul_one] at ht'
    change 2*W m + offset m (spacing m (m^2)) (modeAt m (m^2) i.val) (r.val+1) ≤ T at he
    have hr := (terminal_iff (z := r.val+1) hl (valid_report j) ht.1).mp (by omega)
    exact pay_mono k (r := r) (by omega)
  · exact pay_nn _ _

private theorem bonus_le (hm : 2^20 ≤ m) (hg : 0 ≤ γ) (hs : γ ≤ 1/(m:ℝ)^4)
    (h : ℓ ≤ m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j : Fin m)
    {M : ℝ} (hp : 0 ≤ M) :
    unit m γ * inflation m ℓ γ * pot (fun _ => M) ℓ h k i j ≤ M * (1/(32*(m:ℝ))) := by
  have hi : 0 ≤ inflation m ℓ γ := zero_le_one.trans (inf_bound hm hg hs ℓ).1
  have he := pot_mul M (fun _ => 1) ℓ h k i j
  simp only [mul_one] at he
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pot_const_le ℓ h k i j) hp)
    (mul_nonneg (div_nonneg hg (by positivity)) hi)).trans
  have hh := mul_le_mul_of_nonneg_left (inf_bound hm hg hs ℓ).2.2
    (show 0 ≤ M * (1/(32*(m:ℝ))) by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem report (hm : 2^20 ≤ m) (hu : m = 2^u) (hg : γ ∈ Set.Icc (0:ℝ) 1) (hs : γ ≤ 1/(m:ℝ)^4)
    (h : ℓ < m^2) (k : Fin (scores m)) (i : Fin (modeCount m ℓ)) (j r : Fin m)
    (ht : Ready i j θ T) {w : Labels m A → ℝ} (hw : ∀ l, 0 ≤ w l)
    {v : Weights m} (hp : ∀ x, 0 ≤ v x) (hv : Covers w v) (a : Fin (A*N m)) (y : Bits m)
    (hb : Bound γ (update hg w (group h k i) a y) (ℓ+1) h (nextK k y r) (nextI h i r)
      (after u T i r) V) :
    V ≤ mass (update hg w (group h k i) a y) * payAt (nextK k y j) j +
      unit m γ * inflation m (ℓ+1) γ * (factor γ y *
        pot v (ℓ+1) h (nextK k y j) (nextI h i j) j) := by
  have hw' (l) : 0 ≤ update hg w (group h k i) a y l := mul_nonneg (hw l) (Law.nn _ _)
  have hm' : 0 ≤ mass (update hg w (group h k i) a y) := sum_nonneg fun l _ => hw' l
  have hf : 0 ≤ factor γ y := mul_nonneg (by linarith [hg.1]) (Law.nn _ _)
  have hn := mul_nonneg (mul_nonneg (show 0 ≤ unit m γ from div_nonneg hg.1 (by positivity))
    (zero_le_one.trans (inf_bound hm hg.1 hs (ℓ+1)).1))
    (mul_nonneg hf (pot_nonneg hp (ℓ+1) h (nextK k y j) (nextI h i j) j))
  by_cases hi : j < r
  · exact (hb.late (too_high hu h ht hi)).trans (add_nonneg (mul_nonneg hm' (pay_nn _ _)) hn)
  obtain ⟨θ',ht'⟩ := on_time hu h ht (le_of_not_gt hi)
  rcases (le_of_not_gt hi).eq_or_lt with he|hr
  · subst r
    have hq := hb.gain j θ' ht' _ (fun x => mul_nonneg hf (hp x))
      (cover_update hg hw hv (group h k i) a y)
    rwa [pot_mul] at hq
  · apply (hb.gain r θ' ht' _ (fun _ => hm') (trivial_cover hw')).trans
    apply le_add_of_le_of_nonneg _ hn
    have he := mul_le_mul_of_nonneg_left (underpay k j r y hr) hm'
    rw [mul_add] at he
    exact (add_le_add le_rfl (bonus_le hm hg.1 hs h _ _ _ hm')).trans he

end HorizonFree.Envelope
