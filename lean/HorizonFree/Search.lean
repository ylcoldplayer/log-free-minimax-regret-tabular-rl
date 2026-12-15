import HorizonFree.Query
import HorizonFree.CVaR
import HorizonFree.Parameters

noncomputable section
namespace HorizonFree
open Finset
namespace Query

variable {Ω : Type*} [Fintype Ω] {D N m n : ℕ}

/-- Lemma (lem:search) with the uniform worst-case TV allowance 1/1024.
The premise for each arm is supplied by Query.per_arm in the product model. -/
theorem search (hm : 0 < m) (hN : 0 < N) (hD : 0 < D) (p : Law Ω)
    (lab : Ω → Label D N m) (r : Ω → Result D N m)
    (test : ∀ a : Arm D N,
      p.mean (fun w => if a ∈ events n (r w) ∧ lab w a ≠ none then 1 else 0) ≤
        (m : ℝ) / N * (p.mean (fun w => if a ∈ events n (r w) then 1 else 0) + 1 / 1024)) :
    p.mean (fun w => ((correct (lab w) (r w)).card : ℝ)) / (D * (m : ℝ)) ≤
      p.mean (fun w => (queries (r w) : ℝ)) / (D * (N : ℝ) * (n + 1)) +
        (m : ℝ) / N + 1 / 1024 := by
  let E (a : Arm D N) (w : Ω) : ℝ := if a ∈ events n (r w) then 1 else 0
  let H (a : Arm D N) (w : Ω) : ℝ :=
    if a ∈ events n (r w) ∧ lab w a ≠ none then 1 else 0
  have h₁ : p.mean (fun w => ((correct (lab w) (r w)).card : ℝ)) ≤
      (m : ℝ) / N * ((∑ a, p.mean (E a)) + D * (N : ℝ) / 1024) := by
    apply (p.mono (fun w => correct_bound n (lab w) (r w))).trans
    rw [p.sum_mean univ H]
    apply (sum_le_sum (s := univ) (fun a _ => test a)).trans
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp only [Arm, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, E]
    exact le_of_eq (by ring)
  have h₂ : (∑ a, p.mean (E a)) ≤ p.mean (fun w => (queries (r w) : ℝ)) /
      (n + 1 : ℝ) + D * (m : ℝ) := by
    rw [← p.sum_mean]
    apply (p.mono (fun w => events_bound n (r w))).trans
    simp only [Law.mean, mul_add, sum_add_distrib, div_eq_mul_inv, ← mul_assoc,
      ← sum_mul, p.norm, one_mul, le_refl]
  refine (div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left h₂ _) (by positivity))) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

end Query

/-- The final constants in Proposition (prop:one-episode). J and q are
expectations. The inequalities apply to random query counts. -/
theorem learner {m B Nₐ D q K₀ J ref z : ℝ} {n : ℕ} (hm : 2^20 ≤ m)
    (hB : 0 < B) (hN : 0 < Nₐ) (hsmall : m / Nₐ ≤ 1 / 1000000)
    (hk : threshold m B Nₐ ≤ K₀) (hd : 8 * m^2 * B * m ≤ D)
    (hd' : D ≤ 11 * m^2 * B * m) (hq : q ≤ m^2 * K₀)
    (hn : Real.log m / 10 / bias m B Nₐ K₀ ^ 2 < (n : ℝ) + 1)
    (guess : J / (D * m) ≤ q / (D * Nₐ * (n + 1 : ℝ)) + m / Nₐ + 1 / 1024)
    (rare : ref ≤ J / (B * m * (2 * m + 1)))
    (change : z ≤ Real.exp (1 / m^2) * ref) :
    z < 6 / 1000 * m^2 := by
  have h : 0 < m := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hq' := query_fraction hm hB hN hk hd hq hn
  have hJ : J < 1 / 1000 * (D * m) := (div_lt_iff₀ (by positivity)).mp (by linarith)
  have hr : ref ≤ 55 / 10000 * m^2 := by
    apply rare.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [hJ, mul_le_mul_of_nonneg_right hd' h.le,
      show 0 ≤ B * m ^ 3 by positivity]
  have h₀ : 1 / m^2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have he : Real.exp (1 / m^2) ≤ 100 / 99 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine (change.trans (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)).trans_lt ?_
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg m), sq_pos_of_pos h]

end HorizonFree
