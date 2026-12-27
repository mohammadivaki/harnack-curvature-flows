import HarnackFlows.Intrinsic.IntrinsicShape

/-!
# Integrable solutions and the Harnack inequality

In Bryan, Ivaki and Scheuer, *Negatively Curved Three-Manifolds*,
Theorem 3.3.4 identifies the Codazzi condition on O with isometric
embeddability of the universal cover. Theorem 3.4.13 records (6.1) for
integrable solutions. Here the Codazzi condition alone suffices at each
positive time. We also prove this condition from local isometric immersions.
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

theorem O_variation (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T) (x : M) :
    b.VariesBy t x (O (b.g t) x) := by
  obtain ⟨e,ho⟩ := Metric.orthonormal hd ht x
  exact variation_of_adjugate ht hf ho _ (einstein_O hd hf ht ho) (O_det_pos hd hf ht x)

/-- Formula (3.7) for any realization of the shape operator. -/
theorem Shape.eq_O (s : Shape b) (hd : Module.finrank ℝ E = 3)
    (ht : t ∈ Ioo 0 b.T) : s.A t = O (b.g t) := by
  funext z
  obtain ⟨e,ho⟩ := Metric.orthonormal hd ht z
  exact eq_O_of_adjugate ho _ (s.det_pos t ht z) (s.einstein_eq ht ho)

/-- The local isometries suffice for the forward implication of the
integrability criterion in Theorem 3.3.4, at any fixed interior time. -/
theorem integrable_of_embeddings {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {η : Minkowski L}
    (hd : Module.finrank ℝ E = 3) (hf : IsCrossCurvatureFlow b.g b.T)
    (hi : LocallyEmbeddable b η) (ht : t ∈ Ioo 0 b.T) : IsIntegrable (b.g t) := by
  exact integrable_slice hd ht (hf.negative t ht) (hi t ht)

def Metric.shapeOfCodazzi (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (hc : ∀ t ∈ Ioo 0 b.T, IsIntegrable (b.g t)) :
    Shape b where
  A t := O (b.g t)
  positive _ ht _ := O_positive hd hf ht
  det_pos _ ht := O_det_pos hd hf ht
  adjoint _ ht _ := O_adjoint hd hf ht
  variation _ ht := O_variation hd hf ht
  gauss _ ht _ := O_gauss hd hf ht
  codazzi t ht := hc t ht

variable {T : ℝ} {a : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}

/-- Theorem 3.4.13 of the chapter. The assumption is the integrability
of the solution on `(0,T)`. The conclusion is equation (6.1) of the
Harnack paper in any orthonormal frame. -/
theorem eq_6_1_integrable_open [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hf : IsCrossCurvatureFlow b.g b.T)
    (hc : ∀ t ∈ Ioo 0 b.T, IsIntegrable (b.g t)) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 b.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (ho : IsOrthonormal (b.g t) e) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * contract (einstein (b.g t) e)
        (fun i => mvfderiv I (rootDet (b.g t)) x (e i)) +
      3 / (4 * t) * rootDet (b.g t) x :=
  Shape.harnack_einstein (b := b) (x := x) (t := t) (e := e) hd ht ho
    (Metric.shapeOfCodazzi hd hf hc)

/-- Specialization to metrics smooth through the initial time. -/
theorem eq_6_1_integrable [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hg : RegularMetric a T) (hf : IsCrossCurvatureFlow a T)
    (hc : ∀ t ∈ Ioo 0 T, IsIntegrable (a t)) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (ho : IsOrthonormal (a t) e) :
    0 ≤ deriv (fun r => rootDet (a r) x) t -
      1 / rootDet (a t) x * contract (einstein (a t) e)
        (fun i => mvfderiv I (rootDet (a t)) x (e i)) +
      3 / (4 * t) * rootDet (a t) x :=
  eq_6_1_integrable_open (b := hg.interior) hd hf hc x ht e ho

/-- The squared length of the gradient measured by the Einstein tensor. -/
def normGradient (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : ℝ :=
  let V := (g x).inverse (mvfderiv I (rootDet g) x)
  g x (einsteinOp g x V) V

theorem contract_gradient (ho : IsOrthonormal g e) :
    contract (einstein g e) (fun i => mvfderiv I (rootDet g) x (e i)) = normGradient g x := by
  let V := (g x).inverse (mvfderiv I (rootDet g) x)
  have he : (fun i => mvfderiv I (rootDet g) x (e i)) = ⇑(e.repr V) := by
    funext i
    rw [repr_orthonormal (g x).toBilinForm e ho]
    exact (g.isStrong.apply_inverse_apply x (mvfderiv I (rootDet g) x) (e i)).symm
  rw [contract_eq, he, ← matrix_einstein ho, LinearMap.toMatrix_mulVec_repr]
  change _ = g x (einsteinOp g x V) V
  conv_rhs => rhs; rw [← e.sum_repr V]
  simp only [map_sum, map_smul, smul_eq_mul, repr_orthonormal (g x).toBilinForm e ho
    (einsteinOp g x V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : mvfderiv I (rootDet g) x (e i) = e.repr V i := congrFun he i
  rw [hi]
  exact mul_comm _ _

/-- Theorem 3.4.13, written intrinsically, without choosing a frame. -/
theorem theorem_3_4_13_open [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hf : IsCrossCurvatureFlow b.g b.T)
    (hc : ∀ t ∈ Ioo 0 b.T, IsIntegrable (b.g t)) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * normGradient (b.g t) x +
      3 / (4 * t) * rootDet (b.g t) x := by
  obtain ⟨e,ho⟩ := Metric.orthonormal (b := b) hd ht x
  rw [← contract_gradient (g := b.g t) ho]
  exact eq_6_1_integrable_open hd hf hc x ht e ho

/-- Specialization to metrics smooth through the initial time. -/
theorem theorem_3_4_13 [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hg : RegularMetric a T) (hf : IsCrossCurvatureFlow a T)
    (hc : ∀ t ∈ Ioo 0 T, IsIntegrable (a t)) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 ≤ deriv (fun r => rootDet (a r) x) t -
      1 / rootDet (a t) x * normGradient (a t) x +
      3 / (4 * t) * rootDet (a t) x :=
  theorem_3_4_13_open (b := hg.interior) hd hf hc x ht

set_option maxHeartbeats 600000 in
/-- Equation (6.1), deduced via (3.7) and the integrability criterion. -/
theorem eq_6_1_via_codazzi_open [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hf : IsCrossCurvatureFlow b.g b.T)
    (hi : LocallyEmbeddable b η) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * normGradient (b.g t) x +
      3 / (4 * t) * rootDet (b.g t) x :=
  theorem_3_4_13_open hd hf (fun _ hr => integrable_of_embeddings (b := b) (t := _) (η := η) hd hf hi hr) x ht

/-- Specialization to metrics smooth through the initial time. -/
theorem eq_6_1_via_codazzi [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (hg : RegularMetric a T) (hf : IsCrossCurvatureFlow a T)
    (hi : LocallyEmbeddable hg.interior minkowski) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 ≤ deriv (fun r => rootDet (a r) x) t -
      1 / rootDet (a t) x * normGradient (a t) x +
      3 / (4 * t) * rootDet (a t) x :=
  eq_6_1_via_codazzi_open (b := hg.interior) hd hf hi x ht

end HarnackFlows.CrossCurvature
