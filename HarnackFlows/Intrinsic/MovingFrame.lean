import HarnackFlows.Intrinsic.Directions

/-!
# The change of labels for cross curvature flow

Let `A` be the shape operator of a local spacelike hypersurface in Minkowski
space. In the notation of §6 the speed is `f = det A` and the cross curvature
tensor is `f h`. The time derivative of the induced metric in (1.2) is
therefore `2 f h`. We pass to (1.1) using `V` with `h(V,·) = df`.

In these files `B X = f A X - ∇_X V` denotes the tangential derivative of
the velocity in (1.1), with the opposite sign to the endomorphism in §3.
The Gauss and Codazzi equations imply that `B` is Codazzi and self-adjoint
with respect to the second fundamental form.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Intrinsic data on a space-time coordinate patch. The equations for the
spatial connection are torsion freeness, metric compatibility, Gauss and
Codazzi. The only time derivative in these data is that of the metric. -/
structure ChartFlow (R : Type*) [CommRing R] [Algebra ℝ R] where
  d : Directions R
  g : LinearMap.BilinForm R (Vec3 R)
  h : LinearMap.BilinForm R (Vec3 R)
  A : Mat3 R
  V : Vec3 R
  cov : Vec3 R → Vec3 R → Vec3 R
  g_symm : ∀ X Y, g X Y = g Y X
  g_sep : ∀ X, (∀ Y, g X Y = 0) → X = 0
  h_symm : ∀ X Y, h X Y = h Y X
  h_dual : ∀ i, ∃ Z, ∀ X, h X Z = X i
  shape : ∀ X Y, g (A *ᵥ X) Y = h X Y
  grad : ∀ X, h X V = d.along X A.det
  cov_sub : ∀ X Y Z, cov (X-Y) Z = cov X Z - cov Y Z
  cov_smul : ∀ a : R, ∀ X Y, cov (a • X) Y = a • cov X Y
  cov_sub_right : ∀ X Y Z, cov X (Y-Z) = cov X Y - cov X Z
  leibniz : ∀ X (a : R) Y, cov X (a • Y) = d.along X a • Y + a • cov X Y
  torsion : ∀ X Y, cov X Y - cov Y X = d.bracket X Y
  metric : ∀ X Y Z, d.along X (g Y Z) = g (cov X Y) Z + g Y (cov X Z)
  gauss : ∀ X Y Z, cov X (cov Y Z) - cov Y (cov X Z) - cov (d.bracket X Y) Z =
    h X Z • (A *ᵥ Y) - h Y Z • (A *ᵥ X)
  codazzi : ∀ X Y, cov X (A *ᵥ Y) - cov Y (A *ᵥ X) = A *ᵥ d.bracket X Y
  xcf : ∀ X Y, d.time (g X Y) =
    g (DiffOp.vec d.time X) Y + g X (DiffOp.vec d.time Y) + 2 * A.det * h X Y

namespace ChartFlow

variable (m : ChartFlow R) (X Y Z V : Vec3 R)

def f := m.A.det

lemma g_ext {X Y : Vec3 R} (e : ∀ Z, m.g X Z = m.g Y Z) : X = Y := by
  apply sub_eq_zero.mp
  apply m.g_sep
  intro Z
  simp only [map_sub, LinearMap.sub_apply, e Z, sub_self]

lemma cov_zero : m.cov 0 X = 0 := by
  simpa using m.cov_smul 0 X X

lemma cov_add : m.cov (X+Y) Z = m.cov X Z + m.cov Y Z := by
  have h := m.cov_sub (X+Y) Y Z
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma cov_add_right : m.cov X (Y+Z) = m.cov X Y + m.cov X Z := by
  have h := m.cov_sub_right X (Y+Z) Z
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- Spatial differential of the velocity, using the normal-static labels. -/
def B : Mat3 R := LinearMap.toMatrix'
  ({ toFun := fun X => m.f • (m.A *ᵥ X) - m.cov X m.V
     map_add' := by
       intro X Y
       rw [Matrix.mulVec_add, smul_add, cov_add]
       abel
     map_smul' := by
       intro a X
       simp only [RingHom.id_apply, Matrix.mulVec_smul, cov_smul, smul_sub, smul_comm a m.f] } :
     Vec3 R →ₗ[R] Vec3 R)

lemma B_apply : m.B *ᵥ X = m.f • (m.A *ᵥ X) - m.cov X m.V :=
  LinearMap.toMatrix'_mulVec _ _

/-- The two terms containing derivatives of the speed cancel the curvature
commutator on the tangential part of the velocity. -/
lemma B_codazzi :
    m.cov X (m.B *ᵥ Y) - m.cov Y (m.B *ᵥ X) = m.B *ᵥ m.d.bracket X Y := by
  have h := m.gauss X Y m.V
  rw [m.grad, m.grad] at h
  simp only [B_apply, cov_sub_right, leibniz]
  rw [← m.codazzi, smul_sub]
  unfold f
  rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h)]
  abel

lemma codazzi_h :
    m.d.along X (m.h Y Z) - m.h Y (m.cov X Z) -
      (m.d.along Y (m.h X Z) - m.h X (m.cov Y Z)) = m.h (m.d.bracket X Y) Z := by
  simp only [← m.shape, metric, add_sub_cancel_right]
  rw [← m.codazzi, map_sub, LinearMap.sub_apply]

lemma cov_V_symm : m.h X (m.cov Y m.V) = m.h Y (m.cov X m.V) := by
  have h := m.codazzi_h X Y m.V
  rw [grad, grad, grad, Directions.bracket_apply] at h
  linear_combination h

lemma B_selfAdjoint : m.h (m.B *ᵥ X) Y = m.h X (m.B *ᵥ Y) := by
  rw [B_apply, B_apply, m.h_symm _ Y]
  simp only [map_sub, map_smul, smul_eq_mul]
  rw [m.cov_V_symm, ← m.shape Y (m.A *ᵥ X), ← m.shape X (m.A *ᵥ Y), m.g_symm]

/-- Material derivative on scalar functions. -/
def T : DiffOp R := m.d.material m.V

/-- Transport by the label flow. -/
def J (X : Vec3 R) := m.d.transport m.V X

/-- The derivative in the moving tangent frame. -/
def δ (X : Vec3 R) := m.J X + m.B *ᵥ X

lemma δ_standard : m.δ X = DiffOp.vec m.d.time X - m.cov m.V X + m.f • (m.A *ᵥ X) := by
  rw [δ, J, Directions.transport_time, B_apply, ← torsion]
  abel

lemma J_sub : m.J (X-Y) = m.J X - m.J Y := m.d.transport_sub _ _ _

lemma δ_sub : m.δ (X-Y) = m.δ X - m.δ Y := by
  simp only [δ, J_sub, Matrix.mulVec_sub]
  abel

lemma δ_smul (a : R) : m.δ (a • X) = m.T a • X + a • m.δ X := by
  simp only [δ_standard, DiffOp.vec_smul, leibniz, Matrix.mulVec_smul, T,
    Directions.material_apply, smul_add, smul_sub, sub_smul]
  rw [smul_comm m.f a]
  abel

lemma T_along (a : R) :
    m.T (m.d.along X a) = m.d.along (m.J X) a + m.d.along X (m.T a) :=
  m.d.material_along X m.V a

lemma J_bracket :
    m.J (m.d.bracket X Y) = m.d.bracket (m.J X) Y + m.d.bracket X (m.J Y) :=
  m.d.transport_bracket X Y m.V

/-- Metric compatibility in the moving frame follows from the cross
curvature flow equation in the original labels. -/
lemma T_metric : m.T (m.g X Y) = m.g (m.δ X) Y + m.g X (m.δ Y) := by
  rw [T, Directions.material_apply, xcf, metric, δ_standard, δ_standard]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, f]
  rw [m.g_symm X (m.A *ᵥ Y), shape, shape, m.h_symm Y X]
  ring

/-- Matrix part of the time derivative in a coordinate frame. -/
def C : Mat3 R := m.d.jac m.V + m.B

lemma δ_matrix : m.δ X = DiffOp.vec m.T X + m.C *ᵥ X := by
  rw [δ, J, Directions.transport, C, Matrix.add_mulVec, Directions.jac_apply, add_assoc]
  rfl

end ChartFlow

end HarnackFlows.CrossCurvature
