import HarnackFlows.Intrinsic.PatchAlgebra
import HarnackFlows.Intrinsic.PatchBracket

/-!
# Smooth spatial metrics on the cylinder

The metric, its spatial connection and the cross curvature tensor will be
read in one fixed coordinate frame. The first variation of the metric is
taken on vectors independent of time.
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

/-- A positive definite metric family, smooth at interior times. -/
structure Metric (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  T : ℝ
  g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)
  pos : ∀ t ∈ Ioo 0 T, ∀ (x : M) (X : TangentSpace I x), X ≠ 0 → 0 < g t x X X
  smooth : ∀ X Y : ∀ x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    ∀ x, ∀ t ∈ Ioo 0 T, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => g p.2 p.1 (X p.1) (Y p.1)) (x,t)

omit [FiniteDimensional ℝ E] in
lemma Patch.bilin (c : Patch I M) {x : M} (hx : x ∈ c.U)
    (b : LinearMap.BilinForm ℝ (TangentSpace I x)) (X Y : Vec3 ℝ) :
    b (c.frame x hx X) (c.frame x hx Y) =
      ∑ i, ∑ j, X i * b (c.e i x) (c.e j x) * Y j := by
  rw [Patch.frame_apply, Patch.frame_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℝ E] in
/-- Turn the components of an endomorphism back into tangent vectors. -/
lemma Patch.frame_mul {x : M} (c : Patch I M) (hx : x ∈ c.U)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (v : Vec3 ℝ) :
    c.frame x hx (LinearMap.toMatrix (c.basis x hx) (c.basis x hx) A *ᵥ v) =
      A (c.frame x hx v) := by
  let e := c.basis x hx
  have hh (X : TangentSpace I x) : c.frame x hx (e.repr X) = X :=
    e.equivFun.symm_apply_apply _
  obtain ⟨X,rfl⟩ := e.equivFun.surjective v
  change c.frame x hx (LinearMap.toMatrix e e A *ᵥ ⇑(e.repr X)) = A (c.frame x hx (e.repr X))
  rw [LinearMap.toMatrix_mulVec_repr, hh, hh]

namespace Metric

variable (b : Metric I M) (c : Patch I M)

/-- Matrix of the first fundamental form. -/
def G : Mat3 (c.Ring b.T) := fun i j =>
  c.ofFun b.T (fun p => b.g p.2 p.1 (c.e i p.1) (c.e j p.1)) fun p hp =>
    b.smooth _ _ (c.smooth i) (c.smooth j) p.1 p.2 hp.2

def pairing : LinearMap.BilinForm (c.Ring b.T) (Vec3 (c.Ring b.T)) :=
  Matrix.toBilin' (b.G c)

omit [FiniteDimensional ℝ E] in
lemma G_apply (i j : Fin 3) {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (b.G c i j) = b.g t x (c.e i x) (c.e j x) := rfl

omit [FiniteDimensional ℝ E] in
lemma G_form {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) (v w : Vec3 ℝ) :
    form (c.atPoint b.T ⟨(x,t),hx,ht⟩) (b.pairing c) v w =
      b.g t x (c.frame x hx v) (c.frame x hx w) := by
  rw [pairing, form_mat, Matrix.toBilin'_apply]
  exact (c.bilin hx (b.g t x).toBilinForm _ _).symm

omit [FiniteDimensional ℝ E] in
lemma G_eval (X Y : Vec3 (c.Ring b.T)) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (b.pairing c X Y) =
      b.g t x (c.field b.T X t x) (c.field b.T Y t x) := by
  rw [form_apply, G_form _ _ hx ht, c.field_eval _ X hx ht, c.field_eval _ Y hx ht]

omit [FiniteDimensional ℝ E] in
lemma G_pos {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    (mat (c.atPoint b.T ⟨(x,t),hx,ht⟩) (b.G c)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.ext fun i j => by
      rw [star_trivial]
      exact (b.g t).apply_comm x (c.e j x) (c.e i x)
  · intro v hv
    have h := b.pos t ht x (c.frame x hx v) ((map_ne_zero_iff _ (c.frame x hx).injective).mpr hv)
    rw [← b.G_form c hx ht, pairing, form_mat, Matrix.toBilin'_apply'] at h
    simpa using h

omit [FiniteDimensional ℝ E] in
lemma G_unit : IsUnit (b.G c).det := by
  apply c.matrix_unit
  rintro ⟨⟨x,t⟩,hx,ht⟩
  exact (b.G_pos c hx ht).det_pos.ne'

omit [FiniteDimensional ℝ E] in
lemma G_symm (X Y : Vec3 (c.Ring b.T)) : b.pairing c X Y = b.pairing c Y X := by
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  rw [b.G_eval c X Y hx ht, b.G_eval c Y X hx ht, (b.g t).apply_comm]

omit [FiniteDimensional ℝ E] in
lemma G_sep (X : Vec3 (c.Ring b.T)) (h : ∀ Y, b.pairing c X Y = 0) : X = 0 := by
  have hz : b.G c *ᵥ X = 0 := by
    ext i
    have hi := h (Pi.single i 1)
    rw [b.G_symm, pairing, Matrix.toBilin'_apply', single_one_dotProduct] at hi
    exact hi
  have hh := congrArg (fun v => (b.G c)⁻¹ *ᵥ v) hz
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (b.G_unit c),
    Matrix.one_mulVec, Matrix.mulVec_zero] using hh

end Metric

end HarnackFlows.CrossCurvature
