import HarnackFlows.Curvature.Examples
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# The determinant in Example 2.2

The reverse characteristic polynomial is $\det(I-tW)$.
Replacing $t$ by $-t$ cancels the factor $(-1)^k$ in
`elementarySymmOp_val`. The elementary symmetric function in
Example 2.2 is the coefficient of $t^k$ in $\det(I+tW)$.
-/

open Polynomial
open scoped Nat

noncomputable section

namespace HarnackFlows

variable {n : ℕ}

private theorem iteratedDeriv_at_zero (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun t => p.eval t) 0 = (k ! : ℝ) * p.coeff k := by
  have he : iteratedDeriv k (fun t => p.eval t) = fun t => (derivative^[k] p).eval t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext t
      exact (derivative^[k] p).deriv
  simp only [he]
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul]

/-- The sign for the reverse characteristic polynomial. -/
theorem iteratedDeriv_det_one_sub_smul (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    iteratedDeriv k (fun t : ℝ => (1 - t • W).det) 0 =
      (k ! : ℝ) * W.charpolyRev.coeff k := by
  simp_rw [← Matrix.eval_charpolyRev_eq_det_one_sub_smul]
  exact iteratedDeriv_at_zero W.charpolyRev k

/-- For an arbitrary real matrix the derivative at zero is $k!H_k(W)$. -/
theorem iteratedDeriv_det_one_add_smul (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    iteratedDeriv k (fun t : ℝ => (1 + t • W).det) 0 =
      (k ! : ℝ) * (elementarySymmOp n k).val W := by
  have he := iteratedDeriv_comp_neg k (fun t : ℝ => (1 - t • W).det) 0
  simp only [neg_smul,sub_neg_eq_add,neg_zero,smul_eq_mul,iteratedDeriv_det_one_sub_smul] at he
  rw [he,elementarySymmOp_val,mul_left_comm]

/-- Example 2.2 in the journal version, including the factor $1/k!$. -/
theorem example_2_2_det (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    (elementarySymmOp n k).val W =
      1 / (k ! : ℝ) * iteratedDeriv k (fun t : ℝ => (1 + t • W).det) 0 := by
  rw [iteratedDeriv_det_one_add_smul,one_div,inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr k.factorial_ne_zero

/-- The corresponding identity for the elementary symmetric polynomial. -/
theorem example_2_2_det_diagonal (k : ℕ) (κ : Fin n → ℝ) :
    elementarySymm k κ =
      1 / (k ! : ℝ) * iteratedDeriv k (fun t : ℝ => ∏ i, (1 + t * κ i)) 0 := by
  have he (t : ℝ) : (1 + t • Matrix.diagonal κ).det = ∏ i, (1 + t * κ i) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add,
      Matrix.det_diagonal]
    rfl
  simpa only [OperatorCurvatureFn.val_diagonal,elementarySymmOp_Φ,he] using
    example_2_2_det k (Matrix.diagonal κ)

/-- Example 2.2 on an abstract finite-dimensional vector space, in any basis. -/
theorem example_2_2_det_endomorphism {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : Module.Basis (Fin n) ℝ E) (k : ℕ) (W : Module.End ℝ E) :
    (elementarySymmOp n k).val (LinearMap.toMatrix e e W) =
      1 / (k ! : ℝ) * iteratedDeriv k (fun t : ℝ => LinearMap.det (1 + t • W)) 0 := by
  have he (t : ℝ) : LinearMap.det (1 + t • W) =
      (1 + t • LinearMap.toMatrix e e W).det := by
    rw [← LinearMap.det_toMatrix e (1 + t • W),map_add,map_smul,LinearMap.toMatrix_one]
  simp_rw [he]
  exact example_2_2_det k _

end HarnackFlows
