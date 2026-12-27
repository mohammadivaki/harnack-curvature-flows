import HarnackFlows.Intrinsic.Commutation

/-!
# The scalar evolution for Gauss curvature

The speed is the determinant of the shape operator. The logarithmic
derivative in (1.1) is therefore minus the trace of `B`. Differentiating a
second time gives the square of the trace, the trace of the square and the
spatial terms. This is the flat Gauss curvature specialization of Lemma 3.7.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Jacobi's determinant formula. No invertibility is needed. -/
lemma DiffOp.det_deriv (D : DiffOp R) (A : Mat3 R) :
    D A.det = (A.adjugate * DiffOp.mat D A).trace := by
  simp only [Matrix.det_fin_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_three, DiffOp.mat, Matrix.map_apply]
  simp
  ring

namespace ChartFlow

variable (m : ChartFlow R) (X : Vec3 R)

/-- Coordinate version of the variation of the shape operator. -/
lemma T_A : DiffOp.mat m.T m.A = m.A * m.d.jac m.V - m.C * m.A := by
  apply Matrix.mulVec_injective
  funext X
  have h := m.δ_shape X
  rw [δ_matrix, DiffOp.vec_mulVec, J, Directions.transport, ← Directions.jac_apply,
    Matrix.mulVec_add, ← show m.T = m.d.material m.V from rfl, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at h
  rw [Matrix.sub_mulVec]
  exact eq_sub_iff_add_eq.mpr (add_right_cancel
    (b := m.A *ᵥ DiffOp.vec m.T X) (by
      rw [add_right_comm, h, add_comm]))

/-- The logarithmic speed derivative in (1.1). -/
def u : R := -m.B.trace

theorem T_speed : m.T m.f = m.u * m.f := by
  rw [f, DiffOp.det_deriv, T_A, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm _ m.A, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, C, Matrix.trace_add, u]
  simp only [smul_eq_mul]
  ring

/-- The part of the variation of the tangential velocity containing the
spatial gradient of `u`. -/
def W : Vec3 R := m.δ m.V - m.u • m.V

lemma W_grad : m.h X m.W = m.f * m.d.along X m.u := by
  have h := m.h_variation X m.V
  rw [grad, grad, T_along, ← f, T_speed, Derivation.leibniz] at h
  rw [W, map_sub, map_smul, grad, ← f]
  simp only [smul_eq_mul] at h ⊢
  linear_combination -h

/-- The terms involving spatial derivatives of the logarithmic speed. -/
def P : Mat3 R :=
  m.u • m.B - m.B * m.B - (DiffOp.mat m.T m.B + m.C * m.B - m.B * m.C)

lemma δ_B : m.δ (m.B *ᵥ X) =
    m.B *ᵥ m.J X + m.u • (m.B *ᵥ X) -
      m.d.along X m.u • m.V - m.cov X m.W := by
  have hw : m.δ m.V = m.W + m.u • m.V := (sub_add_cancel _ _).symm
  rw [B_apply, δ_sub, δ_smul, δ_shape, δ_cov, T_speed,
    B_apply, hw, cov_add_right, leibniz, smul_sub, mul_smul]
  abel

lemma P_apply :
    m.P *ᵥ X = m.d.along X m.u • m.V + m.cov X m.W := by
  have h := m.δ_B X
  rw [δ_matrix, DiffOp.vec_mulVec, J, Directions.transport, ← Directions.jac_apply,
    Matrix.mulVec_add, ← show m.T = m.d.material m.V from rfl] at h
  rw [P, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hc : m.B *ᵥ m.C *ᵥ X = m.B *ᵥ m.d.jac m.V *ᵥ X + m.B *ᵥ m.B *ᵥ X := by
    rw [C, Matrix.add_mulVec, Matrix.mulVec_add]
  rw [hc, eq_sub_of_add_eq (eq_sub_of_add_eq h)]
  abel

/-- Flat evolution of `u`. At a spatial minimum the last term is nonnegative. -/
theorem T_u : m.T m.u = m.u ^ 2 + (m.B * m.B).trace + m.P.trace := by
  rw [u, map_neg, DiffOp.trace_deriv, P, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm m.C, u,
    smul_eq_mul]
  ring

end ChartFlow

end HarnackFlows.CrossCurvature
