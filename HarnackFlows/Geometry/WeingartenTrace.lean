import HarnackFlows.Harnack.InteriorMean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism

/-!
# Covariant differentiation of the Weingarten operator

The trace of the covariant derivative is the differential of the mean
curvature. Codazzi interchanges the first two arguments of this derivative
in a space form. These are the spatial identities needed for (5.8).
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.NormalStaticFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : NormalStaticFlow I M gN) {y : M} {t : ℝ} {n : ℕ}

/-- The Weingarten operator as a continuous bundle endomorphism. -/
def shapeCLM (t : ℝ) (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y :=
  { toFun := x.W (y,t)
    map_add' := x.W_add (y,t)
    map_smul' := x.W_smul (y,t)
    cont := by
      let F : E →ₗ[ℝ] E :=
        { toFun := x.W (y,t), map_add' := x.W_add (y,t), map_smul' := x.W_smul (y,t) }
      exact F.continuous_of_finiteDimensional }

omit [BoundarylessManifold I M] [T2Space M] in
lemma shapeCLM_smooth (ht : t ∈ Ioo 0 x.T) (y : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun z => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun q : M => TangentSpace I q →L[ℝ] TangentSpace I q)
        z (x.shapeCLM t z)) y := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_clm_apply.2 fun w => ?_⟩
  let e := trivializationAt E (TangentSpace I : M → Type _) y
  have he := mem_baseSet_trivializationAt E (TangentSpace I) y
  have hs : ContMDiffAt I I.tangent ∞ (fun z => TotalSpace.mk' E z (e.symm z w)) y := by
    rw [contMDiffAt_section_iff]
    refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds he] with z hz
    exact congrArg Prod.snd (e.apply_mk_symm hz w)
  have hc : ContMDiffAt I I.tangent ∞
      (fun z => TotalSpace.mk' E (E := TangentSpace I) z (x.W (z,t) (e.symm z w))) y :=
    (x.contMDiffAt_W (p := (y,t)) ht hs).comp y (contMDiffAt_id.prodMk contMDiffAt_const)
  rw [contMDiffAt_section_iff] at hc
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds he] with z hz
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [e.symmL_apply hz, e.continuousLinearMapAt_apply_of_mem ℝ hz]
  rfl

omit [T2Space M] [BoundarylessManifold I M] in
/-- At fixed time, `dH(v) = tr (∇_v W)`. -/
theorem derivative_mean (ht : t ∈ Ioo 0 x.T) (v : TangentSpace I y) :
    mvfderiv I (fun z => x.meanCurvature z t) y v =
      LinearMap.trace ℝ (TangentSpace I y)
        (((x.cov t ht).hom (x.cov t ht) (x.shapeCLM t) y v).toLinearMap) :=
  (x.cov t ht).mvfderiv_trace_eq_trace_hom
    ((x.shapeCLM_smooth ht y).mdifferentiableAt (by simp)) v

omit [BoundarylessManifold I M] [T2Space M] in
lemma cov_h (ht : t ∈ Ioo 0 x.T) {Y Z : ∀ z : M, TangentSpace I z}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (v : TangentSpace I y) :
    mvfderiv I (fun z => x.h (z,t) (Y z) (Z z)) y v -
      x.h (y,t) (x.cov t ht Y y v) (Z y) -
      x.h (y,t) (Y y) (x.cov t ht Z y v) =
    x.gMetric t ht y ((x.cov t ht).hom (x.cov t ht) (x.shapeCLM t) y v (Y y)) (Z y) := by
  have hm := (x.shapeCLM_smooth ht y).mdifferentiableAt (by simp)
  have hy := hY.mdifferentiable (by simp) y
  have hz := hZ.mdifferentiable (by simp) y
  have hh (z : M) (a b : TangentSpace I z) :
      x.h (z,t) a b = x.gMetric t ht z (x.shapeCLM t z a) b :=
    (x.g_W_eq_h (p := (z,t)) ht a b).symm
  simp only [hh]
  rw [(x.cov t ht).hom_apply (x.cov t ht) hm hy, map_sub, FunLike.coe_sub, Pi.sub_apply]
  have hc := (x.gMetric t ht).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  rw [hc.mvfderiv_eq (hm.clm_bundle_apply hy) hz]
  unfold cov
  ring

omit [BoundarylessManifold I M] in
/-- Codazzi for the shape operator in a space form. -/
theorem codazzi_shape {K : ℝ} (hc : HasConstSectCurv gN K) (ht : t ∈ Ioo 0 x.T)
    (v w : TangentSpace I y) :
    (x.cov t ht).hom (x.cov t ht) (x.shapeCLM t) y v w =
      (x.cov t ht).hom (x.cov t ht) (x.shapeCLM t) y w v := by
  apply sub_eq_zero.mp
  apply ((x.gMetric t ht).nondegenerate y).1
  intro z
  change x.gMetric t ht y (_ - _) z = 0
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y,hY,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z,hZ,rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  rw [← x.cov_h ht hY hZ, ← x.cov_h ht hX hZ, x.codazzi_eq (p := (y,t)) ht hX hY hZ, hc]
  have h (u : TangentSpace I y) :
      gN (x.x (y,t)) (x.dx (y,t) u) (x.ν (y,t)) = 0 :=
    (gN.apply_comm _ _ _).trans (x.hν_orth _ ht u)
  rw [h, h]
  ring

omit [BoundarylessManifold I M] [T2Space M] [T2Space N] in
lemma shape_gradient (ht : t ∈ Ioo 0 x.T) (v : TangentSpace I y) :
    x.gMetric t ht y (x.shapeCLM t y (x.V_field y t)) v =
      mvfderiv I (fun z => x.f z t) y v :=
  (x.g_W_eq_h (p := (y,t)) ht _ _).trans (x.hV_grad (y,t) ht v)

omit [BoundarylessManifold I M] [T2Space M] [T2Space N] [FiniteDimensional ℝ E] in
lemma V_spatial (y : M) (t : ℝ) :
    ContMDiffAt I I.tangent ∞ (fun z => TotalSpace.mk' E z (x.V_field z t)) y :=
  (x.hV_sm (y,t)).comp y (contMDiffAt_id.prodMk contMDiffAt_const)

omit [BoundarylessManifold I M] [T2Space M] in
lemma hessian_f (ht : t ∈ Ioo 0 x.T) (v w : TangentSpace I y) :
    connHessian I (x.cov t ht) (fun z => x.f z t) y v w =
      x.gMetric t ht y
        (x.cov t ht (fun z => x.shapeCLM t z (x.V_field z t)) y v) w := by
  let Z := FiberBundle.extend E w
  have hm := (x.shapeCLM_smooth ht y).mdifferentiableAt (by simp)
  have hv := (x.V_spatial y t).mdifferentiableAt (by simp)
  have hz : MDiffAt (T% Z) y := FiberBundle.mdifferentiableAt_extend I E w
  have hc := (x.gMetric t ht).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hh := hc.mvfderiv_eq (hm.clm_bundle_apply hv) hz v
  have he (z : M) := x.shape_gradient ht (Z z)
  rw [funext he, show Z y = w from FiberBundle.extend_apply_self E w, x.shape_gradient ht] at hh
  exact sub_eq_of_eq_add hh

omit [BoundarylessManifold I M] in
lemma hessian_spaceform {K : ℝ} (hc : HasConstSectCurv gN K)
    (ht : t ∈ Ioo 0 x.T) (v w : TangentSpace I y) :
    connHessian I (x.cov t ht) (fun z => x.f z t) y v w =
      x.gMetric t ht y ((x.cov t ht).hom (x.cov t ht)
        (x.shapeCLM t) y (x.V_field y t) v) w +
      x.gMetric t ht y (x.W (y,t) (x.cov t ht (fun z => x.V_field z t) y v)) w := by
  have hm := (x.shapeCLM_smooth ht y).mdifferentiableAt (by simp)
  have hv := (x.V_spatial y t).mdifferentiableAt (by simp)
  rw [x.hessian_f ht, x.codazzi_shape hc ht (x.V_field y t) v,
    (x.cov t ht).hom_apply (x.cov t ht) hm hv, map_sub, FunLike.coe_sub, Pi.sub_apply]
  exact (sub_add_cancel _ _).symm

end HarnackFlows.NormalStaticFlow
