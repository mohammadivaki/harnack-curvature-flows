import HarnackFlows.Intrinsic.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# The intrinsic Einstein endomorphism

We use the trace definition of the Ricci tensor. Its contraction in an
orthonormal frame agrees with the matrix used in §6. The operator O is
defined by (3.7) in Bryan, Ivaki and Scheuer, *Negatively Curved
Three-Manifolds*, pp. 82–83.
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


variable [T2Space M] {b : Metric I M} {x : M} {t : ℝ} {y : M}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

variable (g) in
/-- Raise the second index of the Ricci tensor. -/
def ricciOp (x : M) : Module.End ℝ (TangentSpace I x) := by
  have := nondegLCContMDiff g
  let R := g.leviCivitaConnection.ricciTensor x
  let L : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let dual : TangentSpace I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    { toFun := fun v => L (R v)
      map_add' := by intro v w; ext z; exact LinearMap.congr_fun (map_add R v w) z
      map_smul' := by intro r v; ext z; exact LinearMap.congr_fun (map_smul R r v) z }
  exact (g x).inverse.toLinearMap.comp dual

variable (g) in
/-- The Einstein tensor, as an endomorphism. -/
def einsteinOp (x : M) : Module.End ℝ (TangentSpace I x) :=
  ricciOp g x - (LinearMap.trace ℝ (TangentSpace I x) (ricciOp g x) / 2) • LinearMap.id

variable (g) in
/-- The operator O of §3.3, defined intrinsically even in the absence
of a specified embedding. -/
def O (x : M) : Module.End ℝ (TangentSpace I x) :=
  Real.sqrt (LinearMap.det (einsteinOp g x)) • Ring.inverse (einsteinOp g x)

lemma ricci_pair (v w : TangentSpace I x) :
    letI := nondegLCContMDiff g
    g x (ricciOp g x v) w = g.leviCivitaConnection.ricciTensor x v w := by
  have := nondegLCContMDiff g
  let L : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  exact g.isStrong.apply_inverse_apply x (L (g.leviCivitaConnection.ricciTensor x v)) w

theorem matrix_ricci (ho : IsOrthonormal g e) :
    LinearMap.toMatrix e e (ricciOp g x) = ricci g e := by
  have := nondegLCContMDiff g
  ext i j
  rw [matrix_entry ho, ricci_pair, g.leviCivitaConnection.ricciTensor_eq_sum x e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [repr_orthonormal (g x).toBilinForm e ho]
  exact nondegRm_pair_symm g x (e k) (e j) (e i) (e k)

theorem matrix_einstein (ho : IsOrthonormal g e) :
    LinearMap.toMatrix e e (einsteinOp g x) = einstein g e := by
  rw [einsteinOp, map_sub, map_smul, LinearMap.trace_eq_matrix_trace ℝ e, matrix_ricci ho,
    LinearMap.toMatrix_id]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, einstein, ho i j]

theorem matrix_O (ho : IsOrthonormal g e) :
    LinearMap.toMatrix e e (O g x) =
      Real.sqrt (einstein g e).det • (einstein g e)⁻¹ := by
  rw [O, map_smul, LinearMap.toMatrix_ringInverse, ← LinearMap.det_toMatrix e,
    matrix_einstein ho]

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma adjoint_of_matrix {A : Module.End ℝ (TangentSpace I x)}
    (ho : IsOrthonormal g e)
    (hs : ∀ i j, LinearMap.toMatrix e e A i j = LinearMap.toMatrix e e A j i)
    (v w : TangentSpace I x) : g x (A v) w = g x v (A w) := by
  have he (i j) : g x (A (e i)) (e j) = g x (e i) (A (e j)) := by
    rw [g.apply_comm x (e i), ← matrix_entry ho A, ← matrix_entry ho A, hs]
  rw [← e.sum_repr v, ← e.sum_repr w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, he]


end HarnackFlows.CrossCurvature
