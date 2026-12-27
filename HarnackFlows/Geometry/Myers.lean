import HarnackFlows.Geometry.MyersGauss
import PaperLib.Geometry.Riemannian.BonnetMyers
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Compactness in a Riemannian space form of curvature one

The Gauss equation and convexity give a lower bound of one for the
sectional curvature of the induced metric. Bonnet–Myers then gives
compactness from completeness of any one connected time slice.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : Hypersurface I M gN) {t : ℝ} {y : M}

omit [T2Space N] in
lemma second_det_nonneg (ht : t ∈ Ioo 0 x.T) (u v : TangentSpace I y) :
    0 ≤ x.second (y,t) u u * x.second (y,t) v v -
        x.second (y,t) v u * x.second (y,t) u v := by
  let h := x.second (y,t)
  have hn (a : TangentSpace I y) : 0 ≤ h a a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (x.second_pos (q := (y,t)) ht a ha).le
  by_cases hv : v = 0
  · simp [hv]
  have hs : h v u = h u v := x.second_symm (p := (y,t)) ht v u
  have hp := hn (h v v • u - h u v • v)
  simp only [map_sub,map_smul,FunLike.coe_sub,FunLike.coe_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,hs] at hp
  change 0 ≤ h u u * h v v - h v u * h u v
  rw [hs]
  apply nonneg_of_mul_nonneg_right _ (show 0 < h v v from x.second_pos (q := (y,t)) ht v hv)
  linarith

theorem sectional_ge_one [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (ht : t ∈ Ioo 0 x.T) (hcurv : HasConstSectCurv gN 1) (hσ : x.σ = 1)
    (hg : ∀ y (v w : TangentSpace I y), x.inducedMetric t ht y v w = inner ℝ v w)
    (y : M) (u v : TangentSpace I y) (hi : LinearIndependent ℝ ![u,v]) :
    1 ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) y u v := by
  have hc : (x.inducedMetric t ht).IsLeviCivitaConnection (leviCivitaConnection I M) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner hg).mpr
      (isLeviCivitaConnection_leviCivitaConnection I)
  refine ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
    (isMetricCompatible_leviCivitaConnection I) y v 1).mpr ?_ u hi
  intro a
  have hm (r s : TangentSpace I y) :
      gN (x.x (y,t)) (x.dx (y,t) r) (x.dx (y,t) s) = inner ℝ r s := hg y r s
  rw [← hg,x.gauss_equation ht hc,hcurv,hσ,Matrix.real_det_gram_fin_two,
    hm,hm,hm,hm,real_inner_comm v a]
  linarith [x.second_det_nonneg ht a v]

/-- A single complete time slice suffices. -/
theorem compactSpace_of_completeAt [I.Boundaryless] [PreconnectedSpace M]
    (hd : 2 ≤ Module.finrank ℝ E) (hcurv : HasConstSectCurv gN 1) (hσ : x.σ = 1)
    (ht : t ∈ Ioo 0 x.T) (hc : x.CompleteAt t ht) : CompactSpace M := by
  let g := x.riemannian t ht
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let _ : IsRiemannianManifold I (WithMetric g) := ⟨fun _ _ => rfl⟩
  let e : WithMetric g ≃ᵢ M := WithMetric.riemannianIsometry g
  let _ : CompleteSpace M := e.completeSpace_iff.mp hc
  have hg (z : M) (a b : TangentSpace I z) :
      x.inducedMetric t ht z a b = inner ℝ a b := (g.inner_riemannianBundle z a b).symm
  exact (compactSpace_of_completeSpace_of_sectionalCurvature_ge (I := I) (M := M)
    hd one_pos (x.sectional_ge_one ht hcurv hσ hg)).1

theorem compactSpace_of_complete [I.Boundaryless] [PreconnectedSpace M]
    (hd : 2 ≤ Module.finrank ℝ E) (hcurv : HasConstSectCurv gN 1) (hσ : x.σ = 1)
    (hc : x.Complete) : CompactSpace M := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr x.hT
  exact x.compactSpace_of_completeAt hd hcurv hσ ht (hc t ht)

end HarnackFlows.Hypersurface
