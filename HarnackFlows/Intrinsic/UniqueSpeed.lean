import HarnackFlows.Intrinsic.UniqueSlice
import HarnackFlows.Intrinsic.Variation

/-!
# Recovering the speed from the cross curvature flow

At an interior time the lifted Einstein tensor is the adjugate of
the Weingarten matrix. Thus the cross curvature equals the second
fundamental form multiplied by the Gauss curvature. By the first
variation of the metric, the normal speed equals the Gauss curvature.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

variable {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {w w' : SpacelikeFamily I M b.metric}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}
  {a c : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B)}

namespace Slice

variable (w : SpacelikeFamily I M b.metric) (ht : t ∈ Ioo 0 w.T)
  (hσ : w.σ = -1) (hd : Module.finrank ℝ E = 3) {z : M}

include hσ hd ht in
omit [BoundarylessManifold I M] in
theorem det_pos (z : M) : 0 < LinearMap.det (w.shapeEnd (z,t)) := by
  let n := unit w ht hσ hd z
  have hp : n.Positive z := by
    intro u hu
    exact (second w ht hσ hd u u).trans_gt (w.hh_pos (z,t) ht u hu)
  rw [← shape_eq w ht hσ hd z]
  exact n.det_pos hd ht (mem_univ _) hp

include hσ hd in
omit [BoundarylessManifold I M] in
theorem einstein_shape {e : Module.Basis (Fin 3) ℝ (TangentSpace I z)}
    (ho : IsOrthonormal (w.gMetric t ht) e) :
    einstein (w.gMetric t ht) e = (LinearMap.toMatrix e e (w.shapeEnd (z,t))).adjugate := by
  rw [← shape_eq w ht hσ hd z]
  let n := unit w ht hσ hd z
  exact einstein_adjugate ho _ (n.adjoint (mem_univ _)) (n.gauss hd (mem_univ _))

end Slice

omit [BoundarylessManifold I M] in
theorem einstein_projected {z : M}
    {G : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {C : ContMDiffNondegenerateMetric (I := IB) (M := B)}
    (hi : G.IsLocalIsometry C pr)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I z))
    (e' : Module.Basis (Fin 3) ℝ (TangentSpace IB (pr z)))
    (he : ∀ i, e' i = mfderiv I IB pr z (e i)) :
    einstein C e' = einstein G e := by
  have hr : ricci G e = ricci C e' := by
    ext k l
    simp only [ricci, nondegRm_localIsometry hi, he]
  ext k l
  simp only [einstein, hr, ← hi.apply_mfderiv, he]

namespace Projects

variable (ha : Projects w pr a) (p : DeckProjection Γ IB pr)
  (hσ : w.σ = -1) (hd : Module.finrank ℝ E = 3) (hs : w.Standard)
  (hf : IsCrossCurvatureFlow a w.T)
include ha

include p in
omit [FiniteDimensional ℝ EB] [T2Space B] [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] in
theorem isometry (ht : t ∈ Ioo 0 w.T) : (w.gMetric t ht).IsLocalIsometry (a t) pr :=
  ⟨p.smooth.contMDiff, p.smooth.isInvertible_mfderiv (by simp), ha t ht⟩

include hs hσ in
omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold I M] in
theorem variation (z : M) (ht : t ∈ Ioo 0 w.T) (u v : TangentSpace I z) :
    deriv (fun s => a s (pr z) (mfderiv I IB pr z u) (mfderiv I IB pr z v)) t =
      2 * w.f z t * w.h (z,t) u v := by
  refine Eq.trans ?_ (Slice.first_variation w ht hσ hs u v)
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (ha r hr z u v).trans (w.hgMetric_eq r hr z u v)

include p hd hσ

omit [BoundarylessManifold I M] in
theorem einstein_shape {z : M} (ht : t ∈ Ioo 0 w.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I z)}
    (ho : IsOrthonormal (w.gMetric t ht) e)
    (e' : Module.Basis (Fin 3) ℝ (TangentSpace IB (pr z)))
    (he : ∀ i, e' i = mfderiv I IB pr z (e i)) :
    einstein (a t) e' = (LinearMap.toMatrix e e (w.shapeEnd (z,t))).adjugate :=
  (einstein_projected (ha.isometry p ht) e e' he).trans (Slice.einstein_shape w ht hσ hd ho)

include hs hf in
omit [BoundarylessManifold I M] in
/-- The intrinsic equation forces the normal speed of a standard spacelike
realization to be the determinant of its shape operator. -/
theorem speed (z : M) (t : ℝ) (ht : t ∈ Ioo 0 w.T) :
    w.f z t = LinearMap.det (w.shapeEnd (z,t)) := by
  obtain ⟨e,_,_,ho,_⟩ := Slice.basis w ht hσ hd z
  let e' := e.map ((p.smooth z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have he (i : Fin 3) : e' i = mfderiv I IB pr z (e i) := rfl
  have ho' : IsOrthonormal (a t) e' := fun i j => (ha t ht z _ _).trans (ho i j)
  have heins := ha.einstein_shape p hσ hd ht ho e' he
  have hh := hf.equation t ht (pr z) e' ho' 0 0
  have hdet : (LinearMap.toMatrix e e (w.shapeEnd (z,t))).det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact (Slice.det_pos w ht hσ hd z).ne'
  rw [heins,cross_adjugate _ hdet,Matrix.smul_apply,LinearMap.det_toMatrix,smul_eq_mul,
    matrix_entry ho, Slice.pair w ht hσ hd,he,ha.variation hσ hs z ht,← mul_assoc] at hh
  have hp : 0 < w.h (z,t) (e 0) (e 0) := w.hh_pos (z,t) ht (e 0) (e.ne_zero 0)
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (mul_right_cancel₀ hp.ne' hh)

end Projects

end HarnackFlows.CrossCurvature.Uniqueness
