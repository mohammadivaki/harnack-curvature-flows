import HarnackFlows.Geometry.Hypersurface
import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Induced distance and smooth embeddings on the time slices
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : Hypersurface I M gN) {t : ℝ}

/-- Riemannian metric on a slice, in the form used to express completeness. -/
def riemannian (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) where
  inner := (x.inducedMetric t ht)
  symm := (x.inducedMetric t ht).apply_comm
  pos y := x.spacelike (y,t) ht
  isVonNBounded y :=
    ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := E)
      ((x.inducedMetric t ht) y) (x.spacelike (y,t) ht)
  contMDiff := (x.inducedMetric t ht).contMDiff

/-- Completeness for the distance defined by the induced metric. -/
def CompleteAt (t : ℝ) (ht : t ∈ Ioo 0 x.T) : Prop :=
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : EMetricSpace (WithMetric (x.riemannian t ht)) := .ofRiemannianMetric I _
  CompleteSpace (WithMetric (x.riemannian t ht))

/-- The paper assumes completeness for the induced metrics. -/
def Complete : Prop := ∀ t, ∀ ht : t ∈ Ioo 0 x.T, x.CompleteAt t ht

omit [I.Boundaryless] [T2Space N] [IN.Boundaryless] in
/-- Compactness gives completeness for the induced distance at every time. -/
theorem complete_of_compact [CompactSpace M] : x.Complete := by
  intro t ht
  unfold CompleteAt
  dsimp only
  infer_instance

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N] [IN.Boundaryless] in
theorem slice_smooth (ht : t ∈ Ioo 0 x.T) :
    ContMDiff I IN ∞ (fun y => x.x (y,t)) :=
  fun y => (x.hx_sm (y,t) ht).comp y (contMDiffAt_id.prodMk contMDiffAt_const)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N] [IN.Boundaryless] in
theorem slice_derivative (ht : t ∈ Ioo 0 x.T) (y : M) (u : TangentSpace I y) :
    mfderiv I IN (fun z => x.x (z,t)) y u = x.dx (y,t) u := by
  let c := fun z : M => (z,t)
  have hc : MDifferentiableAt I (I.prod 𝓘(ℝ)) c y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mfderiv I (I.prod 𝓘(ℝ)) c y u = (u,(0:ℝ)) := by
    have h₁ : MDifferentiableAt I I id y := mdifferentiableAt_id
    have h₂ : MDifferentiableAt I 𝓘(ℝ) (fun _ => t) y := mdifferentiableAt_const
    erw [mfderiv_prodMk h₁ h₂, mfderiv_id, mfderiv_const]
    rfl
  have hx := (x.hx_sm (y,t) ht).mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply y hx hc u).trans (congrArg (mfderiv (I.prod 𝓘(ℝ)) IN x.x (y,t)) hd)

omit [T2Space M] [T2Space N] in
theorem smoothEmbedding (ht : t ∈ Ioo 0 x.T) (he : IsEmbedding (fun y => x.x (y,t))) :
    Manifold.IsSmoothEmbedding I IN ∞ (fun y => x.x (y,t)) := by
  refine ⟨(x.slice_smooth ht).isImmersion_of_injective_mfderiv (by simp) ?_,he⟩
  intro y u v huv
  rw [x.slice_derivative ht, x.slice_derivative ht] at huv
  exact (x.projection_dx (q := (y,t)) ht u).symm.trans <|
    (congrArg (x.projection (y,t)) huv).trans (x.projection_dx (q := (y,t)) ht v)

end HarnackFlows.Hypersurface
