import HarnackFlows.Intrinsic.SpeedEvolution
import HarnackFlows.Intrinsic.TraceEstimate

/-!
# The scalar inequality at a spatial minimum

Evaluate the identities in a chart at a point. The first differential of
the logarithmic speed derivative vanishes there. Its second derivatives
give the sign of the trace of the spatial terms.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

namespace Evaluation

variable (q : R →ₐ[ℝ] ℝ)

def vec (X : Vec3 R) : Vec3 ℝ := q ∘ X

def mat (A : Mat3 R) : Mat3 ℝ := A.map q

def form (g : LinearMap.BilinForm R (Vec3 R)) : LinearMap.BilinForm ℝ (Vec3 ℝ) :=
  Matrix.toBilin' (mat q (LinearMap.BilinForm.toMatrix' g))

def constant (R : Type*) [CommRing R] [Algebra ℝ R] (X : Vec3 ℝ) : Vec3 R :=
  algebraMap ℝ R ∘ X

lemma vec_constant (X : Vec3 ℝ) : vec q (constant R X) = X := by
  ext i
  simp [vec, constant]

lemma mat_mul (A B : Mat3 R) : mat q (A * B) = mat q A * mat q B := by
  ext i j
  simp only [mat, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

lemma vec_mulVec (A : Mat3 R) (X : Vec3 R) : vec q (A *ᵥ X) = mat q A *ᵥ vec q X := by
  ext i
  exact q.toRingHom.map_mulVec _ _ _

lemma mat_trace (A : Mat3 R) : q A.trace = (mat q A).trace := by
  simp only [mat, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

lemma mat_det (A : Mat3 R) : q A.det = (mat q A).det :=
  q.toRingHom.map_det _

lemma form_apply (g : LinearMap.BilinForm R (Vec3 R)) (X Y : Vec3 R) :
    q (g X Y) = form q g (vec q X) (vec q Y) := by
  obtain ⟨G,rfl⟩ := (Matrix.toBilin' (n := Fin 3) (R₁ := R)).surjective g
  have he : LinearMap.BilinForm.toMatrix' (Matrix.toBilin' G) = G :=
    Matrix.toBilin'.symm_apply_apply _
  simp only [form, he, Matrix.toBilin'_apply, map_sum, map_mul, mat, Matrix.map_apply,
    vec, Function.comp_apply]

lemma form_constant (g : LinearMap.BilinForm R (Vec3 R)) (X Y : Vec3 ℝ) :
    q (g (constant R X) (constant R Y)) = form q g X Y := by
  rw [form_apply, vec_constant, vec_constant]

lemma form_symm (g : LinearMap.BilinForm R (Vec3 R)) (hg : ∀ X Y, g X Y = g Y X) :
    ∀ x y, form q g x y = form q g y x := by
  intro x y
  rw [← form_constant, ← form_constant, hg]

end Evaluation

open Evaluation

namespace ChartFlow

variable (m : ChartFlow R) (q : R →ₐ[ℝ] ℝ)

lemma B_symm_at : ∀ x y,
    form q m.h (mat q m.B *ᵥ x) y = form q m.h x (mat q m.B *ᵥ y) := by
  intro x y
  have h := congrArg q (m.B_selfAdjoint (constant R x) (constant R y))
  simpa only [form_apply, vec_mulVec, vec_constant] using h

/-- At a critical point the vector field proportional to the gradient
vanishes, with no derivative of a chosen frame entering the result. -/
lemma W_at (hd : ∀ X, q (m.d.along X m.u) = 0) : vec q m.W = 0 := by
  ext i
  obtain ⟨Z,hZ⟩ := m.h_dual i
  change q (m.W i) = 0
  rw [← hZ m.W, m.h_symm, W_grad, map_mul, hd, mul_zero]

lemma P_at (hd : ∀ X, q (m.d.along X m.u) = 0) (X : Vec3 R) :
    q (m.h X (m.P *ᵥ X)) = q m.f * q (m.d.along X (m.d.along X m.u)) := by
  have h := m.metric X (m.A *ᵥ X) m.W
  rw [shape, shape, W_grad, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have hz : q (m.g (m.cov X (m.A *ᵥ X)) m.W) = 0 := by
    rw [form_apply, m.W_at q hd, map_zero]
  have h' := congrArg q h
  rw [map_add, map_add, map_mul, map_mul, hz, hd, zero_mul, zero_add, add_zero] at h'
  rw [P_apply, map_add, map_smul, smul_eq_mul, map_add, map_mul, hd, zero_mul, zero_add]
  exact h'.symm

/-- The factor 4/3 is `(p+1)/p` for `p=3`. -/
theorem time_ineq (hp : ∀ x, x ≠ 0 → 0 < form q m.h x x) (hf : 0 < q m.f)
    (hd : ∀ X, q (m.d.along X m.u) = 0)
    (h₂ : ∀ X, 0 ≤ q (m.d.along X (m.d.along X m.u))) :
    4 / 3 * q m.u ^ 2 ≤ q (m.d.time m.u) := by
  have hP (x : Vec3 ℝ) : 0 ≤ form q m.h x (mat q m.P *ᵥ x) := by
    have h := m.P_at q hd (constant R x)
    rw [form_apply, vec_mulVec, vec_constant] at h
    rw [h]
    exact mul_nonneg hf.le (h₂ _)
  have he := trace_estimate _ (form_symm q _ m.h_symm) hp (m.B_symm_at q) hP
  have ht := congrArg q m.T_u
  rw [T, Directions.material_apply, map_sub, hd, sub_zero, map_add, map_add, map_pow,
    mat_trace, mat_mul, mat_trace] at ht
  have hu : q m.u = -(mat q m.B).trace := by rw [u, map_neg, mat_trace]
  rw [ht, hu, neg_sq]
  linarith

end ChartFlow

end HarnackFlows.CrossCurvature
