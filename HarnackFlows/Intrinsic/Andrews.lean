import HarnackFlows.Intrinsic.CrossCurvature

/-!
# The observation of Andrews in Section 6

Compute the Einstein and cross curvature tensors in any orthonormal frame.
The formula in the paper follows by taking a principal frame.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix


variable [T2Space M] {b : Metric I M} {x : M} {t : ℝ}

lemma adjugate_pos {A : Mat3 ℝ} (ha : A.PosDef) : A.adjugate.PosDef := by
  have he : A.adjugate = A.det • A⁻¹ := by
    conv_lhs => rw [← Matrix.one_mul A.adjugate,
      ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [he]
  exact ha.inv.smul ha.det_pos

namespace Shape

variable (s : Shape b) {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

lemma matrix_pos (ht : t ∈ Ioo 0 b.T) (ho : IsOrthonormal (b.g t) e) :
    (LinearMap.toMatrix e e (s.A t x)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial, matrix_entry ho, matrix_entry ho, s.adjoint t ht, (b.g t).apply_comm]
  intro v hv
  obtain ⟨w,rfl⟩ := e.equivFun.surjective v
  have hw : w ≠ 0 := by
    intro hh
    simp [hh] at hv
  have h := s.positive t ht x w hw
  change 0 < star (⇑(e.repr w) : Vec3 ℝ) ⬝ᵥ (LinearMap.toMatrix e e (s.A t x) *ᵥ ⇑(e.repr w))
  rw [LinearMap.toMatrix_mulVec_repr, star_trivial]
  conv_rhs at h => rhs; rw [← e.sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [dotProduct, repr_orthonormal (b.g t x).toBilinForm e ho (s.A t x w)]
  exact h

include s in
theorem einstein_pos (ht : t ∈ Ioo 0 b.T) (ho : IsOrthonormal (b.g t) e) :
    (einstein (b.g t) e).PosDef := by
  rw [s.einstein_eq ht ho]
  exact adjugate_pos (s.matrix_pos ht ho)

theorem cross_eq (ht : t ∈ Ioo 0 b.T) (ho : IsOrthonormal (b.g t) e) :
    cross (einstein (b.g t) e) = s.speed x t • LinearMap.toMatrix e e (s.A t x) := by
  rw [s.einstein_eq ht ho, cross_adjugate _ (s.matrix_pos ht ho).det_pos.ne',
    LinearMap.det_toMatrix]
  rfl

theorem cross_principal (ht : t ∈ Ioo 0 b.T) (ho : IsOrthonormal (b.g t) e)
    {κ : Fin 3 → ℝ} (he : ∀ i, s.A t x (e i) = κ i • e i) :
    cross (einstein (b.g t) e) =
      Matrix.diagonal (fun i => (κ 0 * κ 1 * κ 2) * κ i) := by
  have hh : LinearMap.toMatrix e e (s.A t x) = Matrix.diagonal κ := by
    ext i j
    rw [LinearMap.toMatrix_apply, he, map_smul, Module.Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp
    simp [h]
  rw [s.cross_eq ht ho, speed, ← LinearMap.det_toMatrix e, hh, Matrix.det_diagonal,
    Fin.prod_univ_three]
  ext i j
  by_cases h : i = j
  · subst j
    simp [mul_assoc]
  simp [h]

end Shape

end HarnackFlows.CrossCurvature
