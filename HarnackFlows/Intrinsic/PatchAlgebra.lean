import HarnackFlows.Intrinsic.PatchField

/-!
# Matrix operations in a coordinate patch

A nowhere zero smooth function is invertible. This gives smooth inverses
of nonsingular matrices and a smooth positive fourth root for the speed
obtained from the determinant of the metric variation.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open Evaluation

namespace Patch

variable (c : Patch I M) (T : ℝ)

/-- Evaluation at points of the patch detects units. -/
theorem unit_of_ne_zero (a : c.Ring T) (h : ∀ p, c.atPoint T p a ≠ 0) : IsUnit a := by
  have hn {p : M × ℝ} (hp : p ∈ c.domain T) : c.raw T a p ≠ 0 := by
    rw [raw_eq _ _ _ hp]
    exact h _
  let b := c.ofFun T (fun p => (c.raw T a p)⁻¹)
    (fun p hp => (c.raw_smooth T a hp).inv₀ (hn hp))
  have he : a*b = 1 := by
    apply c.ring_ext T
    rintro ⟨p,hp⟩
    rw [map_mul, map_one]
    change c.atPoint T ⟨p,hp⟩ a * (c.raw T a p)⁻¹ = 1
    rw [raw_eq _ _ _ hp, mul_inv_cancel₀ (h _)]
  exact ⟨⟨a,b,he,(mul_comm _ _).trans he⟩,rfl⟩

/-- Smooth positive fourth root. -/
def fourthRoot (a : c.Ring T) (h : ∀ p, 0 < c.atPoint T p a) : c.Ring T :=
  c.ofFun T (fun p => √(√(c.raw T a p))) (by
    intro p hp
    have hn : 0 < c.raw T a p := by rw [raw_eq _ _ _ hp]; exact h _
    have hs : ContDiffAt ℝ ∞ (fun r : ℝ => √(√r)) (c.raw T a p) :=
      (Real.contDiffAt_sqrt hn.ne').sqrt (Real.sqrt_pos.mpr hn).ne'
    exact (contMDiffAt_iff_contDiffAt.mpr hs).comp p (c.raw_smooth T a hp))

lemma fourthRoot_value (a : c.Ring T) (h : ∀ p, 0 < c.atPoint T p a) (p : c.domain T)
    {r : ℝ} (hr : 0 < r) (he : c.atPoint T p a = r^4) :
    c.atPoint T p (c.fourthRoot T a h) = r := by
  change √(√(c.raw T a p.val)) = r
  rw [raw_eq _ _ _ p.2, he, show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq hr.le]

lemma matrix_ext {A B : Mat3 (c.Ring T)} (h : ∀ p, mat (c.atPoint T p) A = mat (c.atPoint T p) B) :
    A = B := by
  ext i j
  apply c.ring_ext T
  intro p
  exact congrArg (fun m => m i j) (h p)

lemma matrix_unit (A : Mat3 (c.Ring T)) (h : ∀ p, (mat (c.atPoint T p) A).det ≠ 0) :
    IsUnit A.det :=
  c.unit_of_ne_zero T _ fun p => by rw [mat_det]; exact h p

end Patch

namespace Evaluation

variable {R : Type*} [CommRing R] [Algebra ℝ R] (q : R →ₐ[ℝ] ℝ)

lemma mat_one : mat q 1 = 1 := by
  ext i j
  simp [mat, Matrix.one_apply, apply_ite q]

lemma mat_inv {A : Mat3 R} (ha : IsUnit A.det) : mat q A⁻¹ = (mat q A)⁻¹ := by
  have hu : IsUnit (mat q A).det := by rw [← mat_det]; exact ha.map q
  have hi : mat q A⁻¹ * mat q A = 1 := by rw [← mat_mul, Matrix.nonsing_inv_mul _ ha, mat_one]
  calc
    mat q A⁻¹ = mat q A⁻¹ * (mat q A * (mat q A)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]

lemma mat_smul (r : R) (A : Mat3 R) : mat q (r • A) = q r • mat q A := by
  ext i j
  simp [mat]

lemma form_mat (A : Mat3 R) : form q (Matrix.toBilin' A) = Matrix.toBilin' (mat q A) := by
  have he : LinearMap.BilinForm.toMatrix' (Matrix.toBilin' A) = A :=
    Matrix.toBilin'.symm_apply_apply _
  simp only [form, he]

end Evaluation

end HarnackFlows.CrossCurvature
