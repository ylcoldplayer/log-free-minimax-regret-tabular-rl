import HorizonFree.Flow
import HorizonFree.Blocks
import HorizonFree.Credit

noncomputable section
namespace HorizonFree
open Kernel States Size

def payAt {m : ℕ} (k : Fin (scores m)) (j : Fin m) :=
  Policy.pay m (j.val + 1) (score m k)

def baseline (m : ℕ) :=
  Information.avg fun x : Flow.Resets m => payAt (Flow.resetK x) x.2.1

variable {m : ℕ} {γ : ℝ}

theorem payment_mean (hg : γ ∈ Set.Icc (0:ℝ) 1) (l : Option (Fin m))
    (k : Fin (scores m)) (j : Fin m) :
    (signs hg l).mean (fun y => payAt (Flow.nextK k y j) j) =
      payAt k j + γ / (32 * (m:ℝ)) *
        (if Policy.live m (score m k) then (if l = some j then 1 else 0) else 0) := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  by_cases h : Policy.live m (score m k)
  · have he (y : Bits m) : payAt (Flow.nextK k y j) j =
        payAt k j + (1 / (32 * (m:ℝ))) * Information.sign y j := by
      unfold payAt
      rw [Flow.nextK_score, Policy.step, if_pos h, Policy.pay_formula _ _ _ hm,
        Policy.pay_formula _ _ _ hm]
      unfold Information.sign
      split <;> push_cast <;> ring
    simp_rw [he]
    rw [Law.plus, Law.const, Law.factor, signs_mean, if_pos h]
    split <;> ring
  · simp only [payAt, Flow.nextK_score, Policy.step, if_neg h, add_zero, Law.const, mul_zero]

theorem sign_compare (hg : γ ∈ Set.Icc (0:ℝ) 1) (l : Option (Fin m)) (y : Bits m) :
    (1-γ) * (uniform (Bits m)).p y ≤ (signs hg l).p y ∧
    (signs hg l).p y ≤ (1+γ) * (uniform (Bits m)).p y := by
  cases l with
  | none =>
    simp only [signs]
    constructor <;> nlinarith [mul_nonneg hg.1 ((uniform (Bits m)).nn y)]
  | some j =>
    simp only [signs, uniform, Information.tilt, Information.sign, ← mul_div_assoc, mul_one]
    constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
      split <;> linarith [hg.1]

end HorizonFree
