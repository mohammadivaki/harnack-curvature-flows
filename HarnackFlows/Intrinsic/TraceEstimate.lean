import HarnackFlows.Intrinsic.Directions
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The trace inequality for the three-dimensional Gauss curvature speed

At a spatial minimum we work in a frame orthonormal for the second
fundamental form. The tangential derivative of the velocity is self-adjoint
in this frame. The trace of its square is at least one third of the square
of its trace, the contribution in Lemma 5.2 for this speed.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

section Basis

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- Diagonalize a self-adjoint endomorphism with respect to a given
positive definite symmetric bilinear form. -/
theorem principal_basis {n : ℕ} (hn : Module.finrank ℝ F = n)
    (b : LinearMap.BilinForm ℝ F) (hs : ∀ X Y, b X Y = b Y X)
    (hp : ∀ X, X ≠ 0 → 0 < b X X) (A : F →ₗ[ℝ] F)
    (ha : ∀ X Y, b (A X) Y = b X (A Y)) :
    ∃ (e : Module.Basis (Fin n) ℝ F) (κ : Fin n → ℝ),
      (∀ i j, b (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ i, A (e i) = κ i • e i := by
  let c : InnerProductSpace.Core ℝ F :=
    { inner := fun X Y => b X Y
      conj_inner_symm := fun X Y => by simpa using hs Y X
      re_inner_nonneg := fun X => by
        by_cases hx : X = 0
        · simp [hx]
        exact le_of_lt (hp X hx)
      add_left := fun X Y Z => by rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y a => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]
      definite := fun X hx => by
        by_contra h
        exact (hp X h).ne' hx }
  let : NormedAddCommGroup F := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ F := InnerProductSpace.ofCore c.toCore
  have hA : A.IsSymmetric := ha
  let e := hA.eigenvectorBasis hn
  refine ⟨e.toBasis,hA.eigenvalues hn,?_,hA.apply_eigenvectorBasis hn⟩
  intro i j
  exact (orthonormal_iff_ite (v := e)).mp e.orthonormal i j

omit [FiniteDimensional ℝ F] in
lemma repr_orthonormal {n : ℕ} (b : LinearMap.BilinForm ℝ F)
    (e : Module.Basis (Fin n) ℝ F)
    (he : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (X : F) (i : Fin n) : e.repr X i = b X (e i) := by
  conv_rhs => rw [← e.sum_repr X]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, he]
  simp

end Basis

/-- The diagonal entries of an endomorphism in an orthonormal frame. -/
lemma trace_orthonormal (b : LinearMap.BilinForm ℝ (Vec3 ℝ))
    (e : Module.Basis (Fin 3) ℝ (Vec3 ℝ))
    (he : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (A : Mat3 ℝ) : A.trace = ∑ i, b (A *ᵥ e i) (e i) := by
  have h : LinearMap.trace ℝ _ (A.mulVecLin) = A.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
    exact congrArg Matrix.trace (Matrix.toMatrix'_mulVecLin A)
  rw [← h, LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply,
    repr_orthonormal b e he]

theorem trace_estimate (b : LinearMap.BilinForm ℝ (Vec3 ℝ))
    (hs : ∀ X Y, b X Y = b Y X) (hp : ∀ X, X ≠ 0 → 0 < b X X)
    {B P : Mat3 ℝ} (hb : ∀ X Y, b (B *ᵥ X) Y = b X (B *ᵥ Y))
    (hP : ∀ X, 0 ≤ b X (P *ᵥ X)) :
    B.trace ^ 2 ≤ 3 * ((B * B).trace + P.trace) := by
  obtain ⟨e,κ,he,hek⟩ := principal_basis (F := Vec3 ℝ) (n := 3)
    (by simp [Vec3]) b hs hp (B.mulVecLin) hb
  have hd : ∀ i, B *ᵥ e i = κ i • e i := hek
  have h₁ : B.trace = ∑ i, κ i := by
    rw [trace_orthonormal b e he]
    simp [hd, he]
  have h₂ : (B*B).trace = ∑ i, κ i ^ 2 := by
    rw [trace_orthonormal b e he]
    simp [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, he, sq]
  have h₃ : 0 ≤ P.trace := by
    rw [trace_orthonormal b e he]
    exact Finset.sum_nonneg fun i _ => (hs _ _).symm ▸ hP (e i)
  rw [h₁, h₂, Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [sq_nonneg (κ 0 - κ 1), sq_nonneg (κ 1 - κ 2), sq_nonneg (κ 2 - κ 0)]

end HarnackFlows.CrossCurvature
