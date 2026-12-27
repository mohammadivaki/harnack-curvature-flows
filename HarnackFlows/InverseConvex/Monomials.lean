import HarnackFlows.InverseConvex.Contraction
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives and summable bounds for the scaled monomials
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def basis (n j : ℕ) (y : ℝ) : ℝ := n.descFactorial j * y^(n-j) / 8^n

theorem basis_deriv (n j : ℕ) (y : ℝ) :
    HasDerivAt (basis n j) (basis n (j+1) y) y := by
  convert! ((hasDerivAt_pow (n-j) y).const_mul (n.descFactorial j : ℝ)).div_const (8^n)
    using 1
  unfold basis
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_add_eq]
  ring

theorem basis_continuous (n j : ℕ) : Continuous (basis n j) :=
  continuous_iff_continuousAt.mpr fun y => (basis_deriv n j y).continuousAt

theorem basis_zero (n : ℕ) (y : ℝ) : basis n 0 y = (y/8)^n := by
  simp [basis, div_pow]

theorem basis_first (n : ℕ) (y : ℝ) :
    y * basis n 1 y = (n:ℝ) * basis n 0 y := by
  cases n with
  | zero => simp [basis]
  | succ n =>
    simp [basis, pow_succ]
    ring

theorem basis_next (n : ℕ) (y : ℝ) :
    basis (n+1) 1 y = (n+1 : ℝ) / 8 * basis n 0 y := by
  simp [basis, pow_succ]
  ring

theorem basis_second (n : ℕ) (y : ℝ) :
    y * basis n 2 y = ((n:ℝ)-1) * basis n 1 y := by
  cases n with
  | zero => norm_num [basis]
  | succ n =>
    have e : basis (n+1) 2 y = ((n:ℝ)+1) / 8 * basis n 1 y := by
      simp [basis, Nat.descFactorial_succ, pow_succ]
      ring
    rw [e, basis_next, mul_left_comm, basis_first, Nat.cast_add, Nat.cast_one]
    ring

def majorant (j n : ℕ) : ℝ := (n:ℝ)^j * (1/4:ℝ)^n

theorem majorant_summable (j : ℕ) : Summable (majorant j) :=
  summable_pow_mul_geometric_of_norm_lt_one j (by norm_num)

theorem majorant_nonneg (j n : ℕ) : 0 ≤ majorant j n := by unfold majorant; positivity

theorem basis_le (n j : ℕ) {y : ℝ} (hy : |y| < 2) :
    ‖basis n j y‖ ≤ majorant j n := by
  have hh : (n.descFactorial j : ℝ) ≤ (n:ℝ)^j := by
    exact_mod_cast n.descFactorial_le_pow j
  have hp : |y| ^ (n-j) ≤ (2:ℝ)^n :=
    (pow_le_pow_left₀ (abs_nonneg _) hy.le _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  rw [basis, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (8:ℝ)^n),
    abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hh hp (by positivity) (by positivity)) (by positivity : 0 ≤ (8:ℝ)^n)).trans ?_
  rw [mul_div_assoc, ← div_pow, show (2:ℝ)/8 = 1/4 by norm_num]
  exact le_rfl

end HarnackFlows.InverseConvex
