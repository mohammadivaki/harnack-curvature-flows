import HarnackFlows.Harnack.Realization

/-!
# Cross curvature flow on a cover with compact representatives

The symmetries of the speed and second fundamental form commute with
the label flow. We assume that the extension of its vector field outside
the geometric interval is equivariant. Compact representatives then yield
global label diffeomorphisms starting at the identity at time zero.

For a noncompact cover the comparison is restricted to invariant flows.
For a surjective local diffeomorphism with deck transformations transitive
on each fiber, `DeckProjection.invariant_uniqueness` proves the required
uniqueness from the uniqueness theorem on the base by descending both flows.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {x : NormalStaticFlow I M gN} {fl : CurvatureSpeedFlow I M gN 3}

/-- Compact representatives for a specified family of symmetries.
On the geometric interval the compatibility of the label field follows
from the two geometric invariances. -/
structure CoverData (x : NormalStaticFlow I M gN) (Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)) (D : Set M) :
    Prop where
  compact : IsCompact D
  cover : ∀ z, ∃ y ∈ D, ∃ A ∈ Γ, A y = z
  preserves : ∀ A ∈ Γ, x.PreservesFlowData A
  extension : ∀ A ∈ Γ, ∀ t ∉ Ioo 0 x.T, ∀ y,
    mfderiv I I A y (x.labelField t y) = x.labelField t (A y)

namespace CoverData

variable (d : CoverData x Γ D)

include d in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem representatives : x.CompactRepresentatives D := by
  refine ⟨d.compact, ?_⟩
  intro z
  obtain ⟨y, hy, A, ha, he⟩ := d.cover z
  exact ⟨y, hy, A, he, d.preserves A ha⟩

include d in
omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem equivariant {A : M ≃ₘ^∞⟮I, I⟯ M} (hA : A ∈ Γ) (t : ℝ) (y : M) :
    mfderiv I I A y (x.labelField t y) = x.labelField t (A y) := by
  by_cases ht : t ∈ Ioo 0 x.T
  · exact (d.preserves A hA).labelField ht y
  · exact d.extension A hA t ht y

include d in
omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private theorem transport {A : M ≃ₘ^∞⟮I, I⟯ M} (hA : A ∈ Γ) {γ : ℝ → M} {u : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.labelField u (γ u)))) :
    HasMFDerivAt 𝓘(ℝ) I (A ∘ γ) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.labelField u ((A ∘ γ) u))) := by
  refine ((A.mdifferentiable (by simp) (γ u)).hasMFDerivAt.comp u hγ).congr_mfderiv ?_
  change (mfderiv I I A (γ u)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (x.labelField u (γ u))) = _
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.comp_toSpanSingleton, d.equivariant hA]
  rfl

include d in
omit [T2Space N] in
private theorem transport_domain {A : M ≃ₘ^∞⟮I, I⟯ M} (hA : A ∈ Γ) {s t : ℝ} {y : M}
    (hy : ((s,t),y) ∈ timeDependentFlowDomain x.labelField) :
    ((s,t),A y) ∈ timeDependentFlowDomain x.labelField := by
  obtain ⟨a, b, hs, ht, hu⟩ := exists_Ioo_of_mem_timeDependentFlowDomain hy
  let γ := fun u => timeDependentFlowOf x.labelField s u y
  have h := mem_timeDependentFlowDomain_of_hasMFDerivAt (X := x.labelField)
    (γ := A ∘ γ) (fun u hu' => d.transport hA (hasMFDerivAt_timeDependentFlowOf
      (x.labelField_smooth.of_le (by simp)) (hu u hu'))) hs ht
  simpa only [Function.comp_apply, γ, timeDependentFlowOf_self] using h

include d in
omit [T2Space N] in
/-- Each compact set of representatives admits a common short time of
existence. Applying a symmetry restarts the solution from any point. -/
theorem mem_domain (s t : ℝ) (z : M) : ((s,t),z) ∈ timeDependentFlowDomain x.labelField := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M => (⟨p.2, x.labelField p.1 p.2⟩ : TangentBundle I M)) :=
    x.labelField_smooth.of_le (by simp)
  have ho := isOpen_timeDependentFlowDomain (X := x.labelField) hX
  let U := {r | ((s,r),z) ∈ timeDependentFlowDomain x.labelField}
  have hU : IsOpen U := ho.preimage (show Continuous (fun r : ℝ => ((s,r),z)) by fun_prop)
  have hs : s ∈ U := mem_timeDependentFlowDomain_self (X := x.labelField) hX s z
  suffices univ ⊆ U from this (mem_univ t)
  refine isPreconnected_univ.subset_of_closure_inter_subset hU ⟨s, mem_univ _, hs⟩ ?_
  rintro r ⟨hr, _⟩
  have hsub : {(r,r)} ×ˢ D ⊆ timeDependentFlowDomain x.labelField := by
    rintro ⟨q,y⟩ ⟨hq,_⟩
    change q = (r,r) at hq
    subst q
    exact mem_timeDependentFlowDomain_self (X := x.labelField) hX r y
  obtain ⟨V, W, hV, _, hrV, hDW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton d.compact ho hsub
  have hv : IsOpen {u : ℝ | (u,r) ∈ V} :=
    hV.preimage (show Continuous (fun u : ℝ => (u,r)) by fun_prop)
  obtain ⟨u, huV, huU⟩ := mem_closure_iff.mp hr _ hv (hrV (mem_singleton _))
  obtain ⟨y, hy, A, hA, hAy⟩ := d.cover (timeDependentFlowOf x.labelField s u z)
  have hret : ((u,r),timeDependentFlowOf x.labelField s u z) ∈
      timeDependentFlowDomain x.labelField := by
    rw [← hAy]
    exact d.transport_domain hA (hVW ⟨huV, hDW hy⟩)
  exact (timeDependentFlowOf_trans_of_mem (X := x.labelField) hX huU hret).1

include d in
omit [T2Space N] in
theorem complete : IsCompleteVectorField (timeDependentSuspensionField x.labelField) := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  rintro ⟨s,z⟩
  refine eq_univ_of_forall fun τ => ?_
  have h := d.mem_domain s (s + τ) z
  rwa [mem_timeDependentFlowDomain, add_sub_cancel_left, mem_flowDomain] at h

end CoverData

/-- Standard labels on the cover with initial time zero. -/
def coverLabels (fl : CurvatureSpeedFlow I M gN 3) (d : CoverData fl.toNormalStaticFlow Γ D) :
    StandardLabels fl :=
  ⟨(fl.standardParamOfComplete d.complete 0).φ, (fl.standardParamOfComplete d.complete 0).ode⟩

namespace CoverData

variable (d : CoverData fl.toNormalStaticFlow Γ D)

theorem initial (z : M) : (coverLabels fl d).Φ 0 z = z :=
  timeDependentFlowOf_self fl.labelField 0 z

theorem graph_smooth :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (coverLabels fl d).graph := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact ((contMDiff_timeDependentFlowOf d.complete (n := ⊤) le_top fl.labelField_smooth).comp
    (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd

theorem smooth : (coverLabels fl d).SmoothFromZero := fun p _ => d.graph_smooth p

/-- Uniqueness of integral curves implies equivariance of the standard labels. -/
theorem commutes {A : M ≃ₘ^∞⟮I, I⟯ M} (hA : A ∈ Γ) (t : ℝ) (z : M) :
    (coverLabels fl d).Φ t (A z) = A ((coverLabels fl d).Φ t z) := by
  let γ := fun u => timeDependentFlowOf fl.labelField 0 u z
  have h := timeDependentFlowOf_eq_of_forall_hasMFDerivAt (X := fl.labelField)
    (fl.labelField_smooth.of_le (by simp)) (γ := A ∘ γ) (fun u =>
      d.transport hA (hasMFDerivAt_timeDependentFlowOf
        (fl.labelField_smooth.of_le (by simp)) (d.mem_domain 0 u z))) 0 t
  simp only [Function.comp_apply, γ, timeDependentFlowOf_self] at h
  exact h

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ EN] [T2Space N] [IsManifold IN ∞ N] in
private theorem derivative_slice (F : M × ℝ → N)
    (hF : ContMDiff (I.prod 𝓘(ℝ)) IN ∞ F) (z : M) (v : TangentSpace I z) :
    mfderiv (I.prod 𝓘(ℝ)) IN F (z,0) (v,(0 : ℝ)) =
      mfderiv I IN (fun q => F (q,0)) z v := by
  have hι : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (y,(0 : ℝ))) z
      ((ContinuousLinearMap.id ℝ (TangentSpace I z)).prod
        (0 : TangentSpace I z →L[ℝ] TangentSpace 𝓘(ℝ) (0 : ℝ))) :=
    (hasMFDerivAt_id (I := I) z).prodMk (hasMFDerivAt_const (0 : ℝ) z)
  have he := (HasMFDerivAt.comp (f := fun q : M => (q,(0 : ℝ))) (g := F) z
    ((hF (z,0)).mdifferentiableAt (by simp)).hasMFDerivAt hι).mfderiv
  exact congrArg (fun A => A v) he.symm

/-- At time zero the first fundamental form agrees with the prescribed
initial immersion, since the labels begin at the identity. -/
theorem initial_metric (z : M) (v w : TangentSpace I z) :
    (coverLabels fl d).metric (z,0) v w =
      gN (fl.x (z,0)) (fl.dx (z,0) v) (fl.dx (z,0) w) := by
  let L := coverLabels fl d
  have he : (fun q => L.immersion (q,0)) = fun q => fl.x (q,0) := by
    funext q
    change fl.x ((coverLabels fl d).Φ 0 q, 0) = _
    rw [d.initial]
  have hi : ContMDiff (I.prod 𝓘(ℝ)) IN ∞ L.immersion := fl.hx_sm.comp d.graph_smooth
  let pair := fun F : M → N => gN (F z) (mfderiv I IN F z v) (mfderiv I IN F z w)
  unfold StandardLabels.metric StandardLabels.dx NormalStaticFlow.dx
  rw [derivative_slice _ hi, derivative_slice _ hi, derivative_slice _ fl.hx_sm,
    derivative_slice _ fl.hx_sm]
  exact congrArg pair he

end CoverData

/-- Invariance under the diffeomorphisms in `Γ`. -/
def InvariantMetric (Γ : Set (M ≃ₘ^∞⟮I, I⟯ M))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ A ∈ Γ, ∀ (z : M) (v w : TangentSpace I z),
    g (A z) (mfderiv I I A z v) (mfderiv I I A z w) = g z v w

/-- Only uniqueness within the equivariant class is used on the cover.
This is a separate hypothesis until descent to the compact base has been
justified. -/
def InvariantXCFUniqueness (Γ : Set (M ≃ₘ^∞⟮I, I⟯ M))
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (T : ℝ) : Prop :=
  ∀ g₁ g₂ : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M),
    RegularMetric g₁ T → RegularMetric g₂ T →
    IsCrossCurvatureFlow g₁ T → IsCrossCurvatureFlow g₂ T →
    (∀ t ∈ Ico 0 T, InvariantMetric Γ (g₁ t)) →
    (∀ t ∈ Ico 0 T, InvariantMetric Γ (g₂ t)) →
    g₁ 0 = g₀ → g₂ 0 = g₀ → EqOn g₁ g₂ (Ioo 0 T)

namespace CoverData

variable (d : CoverData fl.toNormalStaticFlow Γ D)

/-- The pullback of the second fundamental form by the label flow is
invariant. This follows by differentiating equivariance of that flow. -/
theorem h_invariant {A : M ≃ₘ^∞⟮I, I⟯ M} (hA : A ∈ Γ)
    {t : ℝ} (ht : t ∈ Ioo 0 fl.T) (z : M) (v w : TangentSpace I z) :
    let L := coverLabels fl d
    fl.h (L.graph (A z,t)) (L.dΦ (A z,t) (mfderiv I I A z v))
      (L.dΦ (A z,t) (mfderiv I I A z w)) =
    fl.h (L.graph (z,t)) (L.dΦ (z,t) v) (L.dΦ (z,t) w) := by
  intro L
  let P := L.Φ t
  let H := fun F : M → M => fl.h (F z,t) (mfderiv I I F z v) (mfderiv I I F z w)
  have he : P ∘ A = A ∘ P := funext (d.commutes hA t)
  have hc := congrArg H he
  unfold H at hc
  simp only [mfderiv_comp_apply _ (P.mdifferentiable (by simp) _)
    (A.mdifferentiable (by simp) _), mfderiv_comp_apply _ (A.mdifferentiable (by simp) _)
    (P.mdifferentiable (by simp) _), Function.comp_apply, (d.preserves A hA).second t ht] at hc
  exact hc

/-- The rate of the metric is equivariant, since it is twice the product of
the speed with the second fundamental form in the standard labels. -/
theorem rate_invariant (h : IsGaussFlow fl) {A : M ≃ₘ^∞⟮I, I⟯ M} (hA : A ∈ Γ)
    {t : ℝ} (ht : t ∈ Ioo 0 fl.T) (z : M) (v w : TangentSpace I z) :
    let L := coverLabels fl d
    deriv (fun s => L.metric (A z,s) (mfderiv I I A z v) (mfderiv I I A z w)) t =
      deriv (fun s => L.metric (z,s) v w) t := by
  intro L
  have hs := L.smoothInterior d.smooth
  have he : fl.f (L.graph (A z,t)).1 t = fl.f (L.graph (z,t)).1 t := by
    change fl.f ((coverLabels fl d).Φ t (A z)) t = _
    rw [d.commutes hA, (d.preserves A hA).speed t ht]
    rfl
  rw [L.metric_deriv hs h (p := (A z,t)) ht, L.metric_deriv hs h (p := (z,t)) ht]
  exact congrArg₂ (· * ·) (congrArg (fun r : ℝ => 2 * r) he) (d.h_invariant hA ht z v w)

theorem metric_smooth (z : M) (v w : TangentSpace I z) :
    ContDiff ℝ ∞ (fun t => (coverLabels fl d).metric (z,t) v w) := by
  let L := coverLabels fl d
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hi : ContMDiff (I.prod 𝓘(ℝ)) IN ∞ L.immersion := fl.hx_sm.comp d.graph_smooth
  have hpair : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => L.metric p (X p.1) (Y p.1)) := by
    intro p
    have hd {Z : ∀ y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
        ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
          (fun q => TotalSpace.mk' EN (L.immersion q) (L.dx q (Z q.1))) p :=
      ((hi p).contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) p (liftField I Z p))
        (m := ∞) (by simp)).comp p (contMDiff_liftField I hZ p)
    exact nondeg_contMDiffAt_alongMap gN (hi p) (hd hX) (hd hY)
  exact contMDiff_iff_contDiff.mp (hpair.comp ((contMDiff_const (c := z)).prodMk contMDiff_id))

/-- The first fundamental form remains invariant, using the initial metric
and the already proved equivariance of its time derivative. -/
theorem induced_invariant (h : IsGaussFlow fl)
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g₀ z v w =
      gN (fl.x (z,0)) (fl.dx (z,0) v) (fl.dx (z,0) w))
    (hg : InvariantMetric Γ g₀) (t : ℝ) (ht : t ∈ Ico 0 fl.T) :
    InvariantMetric Γ ((coverLabels fl d).induced g₀ t) := by
  let L := coverLabels fl d
  rcases ht.1.eq_or_lt with he | he
  · rw [← he, L.induced_zero]
    exact hg
  have hst : t ∈ Ioo 0 fl.T := ⟨he, ht.2⟩
  intro A hA z v w
  rw [L.induced_realizes g₀ (L.smoothInterior d.smooth) t hst,
    L.induced_realizes g₀ (L.smoothInterior d.smooth) t hst]
  let F := fun s => L.metric (A z,s) (mfderiv I I A z v) (mfderiv I I A z w)
  let G := fun s => L.metric (z,s) v w
  have hf : ContDiff ℝ ∞ F := d.metric_smooth _ _ _
  have hh : ContDiff ℝ ∞ G := d.metric_smooth _ _ _
  have hz : F 0 = G 0 := by
    unfold F G L
    rw [d.initial_metric, d.initial_metric, ← h₀, ← h₀, hg A hA]
  obtain ⟨r, hr, hm⟩ := exists_deriv_eq_slope (F - G) he
    (hf.continuous.sub hh.continuous).continuousOn
    ((hf.differentiable (by simp)).sub (hh.differentiable (by simp))).differentiableOn
  have hd : deriv F r = deriv G r := d.rate_invariant h hA ⟨hr.1, hr.2.trans ht.2⟩ z v w
  rw [deriv_sub (hf.differentiable (by simp) r) (hh.differentiable (by simp) r), hd,
    sub_self, Pi.sub_apply, Pi.sub_apply, hz, sub_self, sub_zero, sub_zero] at hm
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hm.symm).resolve_right he.ne')

end CoverData

/-- The uniqueness step for a covering. We verify that both candidate
metrics are invariant before applying uniqueness within this class. -/
theorem realizes_cover_of_initial (h : IsGaussFlow fl)
    (d : CoverData fl.toNormalStaticFlow Γ D)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg : RegularMetric g fl.T) (hx : IsCrossCurvatureFlow g fl.T)
    (hi : ∀ t ∈ Ico 0 fl.T, InvariantMetric Γ (g t))
    (hu : InvariantXCFUniqueness Γ (g 0) fl.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w =
      gN (fl.x (z,0)) (fl.dx (z,0) v) (fl.dx (z,0) w)) :
    (coverLabels fl d).RealizesMetric g := by
  let L := coverLabels fl d
  have hs := L.smoothInterior d.smooth
  have h0 := show (0 : ℝ) ∈ Ico 0 fl.T from ⟨le_rfl, fl.hT⟩
  have hreg := L.induced_regular (g 0) d.smooth (hg.positive 0 h0)
    (fun z v w => (h₀ z v w).trans (d.initial_metric z v w).symm)
  have he := hu g _ hg hreg hx (L.induced_xcf (g 0) h hs)
    hi (d.induced_invariant h (g 0) h₀ (hi 0 h0)) rfl (L.induced_zero (g 0))
  intro t ht z v w
  rw [he ht]
  exact L.induced_realizes (g 0) hs t ht z v w

/-- Equation (6.1) on the cover, with the initial immersion and the
extrinsic flow as input. Uniqueness is needed only for invariant flows.
The label flow is constructed at time zero with no compactness of `M`. -/
theorem eq_6_1_detSpeed_of_initial_cover (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    (d : CoverData x Γ D)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg : RegularMetric g x.T) (hx : IsCrossCurvatureFlow g x.T)
    (hi : ∀ t ∈ Ico 0 x.T, InvariantMetric Γ (g t))
    (hu : InvariantXCFUniqueness Γ (g 0) x.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w =
      gN (x.x (z,0)) (x.dx (z,0) v) (x.dx (z,0) w))
    {t : ℝ} (z : M) (ht : t ∈ Ioo 0 x.T) :
    let L := coverLabels (ofDetSpeed x hn hflat hspeed) d
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t := by
  let fl := ofDetSpeed x hn hflat hspeed
  let L := coverLabels fl d
  have h := ofDetSpeed_isGaussFlow x hn hflat hσ hspeed
  have hr := realizes_cover_of_initial h d g hg hx hi hu h₀
  exact L.eq_6_1_intrinsic g h (L.smoothInterior (CoverData.smooth (fl := fl) d))
    hx hr d.compact d.representatives.fundamental z ht

/-! ## Descent to the base -/

/-- A surjective local diffeomorphism whose fibers are orbits under the
specified deck transformations. -/
structure DeckProjection (Γ : Set (M ≃ₘ^∞⟮I, I⟯ M))
    (IN : ModelWithCorners ℝ EN HN) (pr : M → N) : Prop where
  smooth : IsLocalDiffeomorph I IN ∞ pr
  onto : Surjective pr
  orbit : ∀ x y, pr x = pr y → ∃ A ∈ Γ, A x = y ∧ pr ∘ A = pr

namespace DeckProjection

variable {pr : M → N} (p : DeckProjection Γ IN pr)
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

include p in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ EN] [T2Space N] [IsManifold IN ∞ N] in
/-- The descended pairing does not depend on the choice of lift. -/
theorem lifts (hi : InvariantMetric Γ g) {x y : M}
    (v w : TangentSpace I x) (v' w' : TangentSpace I y)
    (he : pr x = pr y) (hv : mfderiv I IN pr x v = mfderiv I IN pr y v')
    (hw : mfderiv I IN pr x w = mfderiv I IN pr y w') :
    g x v w = g y v' w' := by
  obtain ⟨A,hA,rfl,hpr⟩ := p.orbit x y he
  have der (u : TangentSpace I x) :
      mfderiv I IN pr (A x) (mfderiv I I A x u) = mfderiv I IN pr x u := by
    rw [← mfderiv_comp_apply x ((p.smooth (A x)).mdifferentiableAt (by simp))
      (A.mdifferentiable (by simp) x), hpr]
  have hinj := (p.smooth.isInvertible_mfderiv (by simp) (A x)).injective
  rw [← hinj ((der v).trans hv), ← hinj ((der w).trans hw), hi A hA]

/-- Pull the metric down in local inverse charts. Invariance makes the
local formula independent of the chosen sheet. -/
def descend (hi : InvariantMetric Γ g) (hp : ∀ z v, v ≠ 0 → 0 < g z v v) :
    ContMDiffNondegenerateMetric (I := IN) (M := N) where
  toContMDiffSection := ⟨fun y =>
    (ContinuousLinearMap.precomp ℝ (mfderiv I IN pr (surjInv p.onto y)).inverse).comp
      ((g (surjInv p.onto y)).comp (mfderiv I IN pr (surjInv p.onto y)).inverse), by
    intro y
    obtain ⟨x, rfl⟩ := p.onto y
    let s := (p.smooth x).localInverse
    refine (contMDiffAt_bilinearForm_pullback (n := ∞) (b := g) (f := s)
      (g.contMDiff _) ((p.smooth x).contMDiffAt_localInverse.of_le (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [s.open_source.mem_nhds (p.smooth x).localInverse_mem_source] with y hy
    have hs : pr (s y) = y := (p.smooth x).localInverse_right_inv hy
    have hd (u : TangentSpace IN y) : mfderiv I IN pr (s y) (mfderiv IN I s y u) = u := by
      have hsd := ((p.smooth x).contMDiffOn_localInverse.contMDiffAt
        (s.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
      have hev : pr ∘ s =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem
        (s.open_source.mem_nhds hy) (p.smooth x).localInverse_eqOn_right
      have he := mfderiv_comp y ((p.smooth (s y)).mdifferentiableAt (by simp)) hsd
      rw [hev.mfderiv_eq, mfderiv_id] at he
      exact (DFunLike.congr_fun he u).symm
    have hv := p.smooth.isInvertible_mfderiv (by simp) (surjInv p.onto y)
    congr 1
    ext v w
    exact p.lifts hi _ _ _ _ ((surjInv_eq p.onto y).trans hs.symm)
      ((hv.self_apply_inverse v).trans (hd v).symm) ((hv.self_apply_inverse w).trans (hd w).symm)⟩
  symm _ := ⟨fun _ _ => g.apply_comm _ _ _⟩
  nondegenerate y := by
    have hpos (v : TangentSpace IN y) (hv : v ≠ 0) :
        0 < g (surjInv p.onto y) ((mfderiv I IN pr (surjInv p.onto y)).inverse v)
          ((mfderiv I IN pr (surjInv p.onto y)).inverse v) := by
      apply hp
      intro he
      have hz := (p.smooth.isInvertible_mfderiv (by simp) (surjInv p.onto y)).self_apply_inverse v
      rw [he, map_zero] at hz
      exact hv hz.symm
    constructor <;> intro v h <;> by_contra hv <;> exact (hpos v hv).ne' (h v)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ EN] [T2Space N] in
theorem descend_isometry (hi : InvariantMetric Γ g) (hp : ∀ z v, v ≠ 0 → 0 < g z v v) :
    g.IsLocalIsometry (p.descend hi hp) pr where
  contMDiff := p.smooth.contMDiff
  isInvertible_mfderiv := p.smooth.isInvertible_mfderiv (by simp)
  apply_mfderiv x v w := by
    have h := p.smooth.isInvertible_mfderiv (by simp) (surjInv p.onto (pr x))
    exact p.lifts hi _ _ v w (surjInv_eq p.onto (pr x)) (h.self_apply_inverse _) (h.self_apply_inverse _)

variable {T : ℝ} {G : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)}
    {B : ℝ → ContMDiffNondegenerateMetric (I := IN) (M := N)}

include p in
omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ EN] [T2Space N] in
/-- Descent of regularity, including the initial time. We test on the
pullbacks of smooth fields and compose with a local section of the projection. -/
theorem regular (hG : RegularMetric G T)
    (hi : ∀ t ∈ Ico 0 T, (G t).IsLocalIsometry (B t) pr) :
    RegularMetric B T where
  positive t ht y v hv := by
    obtain ⟨x, rfl⟩ := p.onto y
    have h := p.smooth.isInvertible_mfderiv (by simp) x
    obtain ⟨u, rfl⟩ := h.surjective v
    rw [(hi t ht).apply_mfderiv]
    exact hG.positive t ht x u (fun hz => hv (by rw [hz, map_zero]))
  smooth X Y hX hY := by
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have hs {Z : ∀ y : N, TangentSpace IN y} (hZ : CMDiff ∞ (T% Z)) :
        CMDiff ∞ (T% (mpullback I IN pr Z)) :=
      hZ.mpullback_vectorField p.smooth.contMDiff (p.smooth.isInvertible_mfderiv (by simp)) (by simp)
    have hcomp := hG.smooth _ _ (hs hX) (hs hY)
    rintro ⟨y,t⟩ ht
    obtain ⟨x, rfl⟩ := p.onto y
    let s := (p.smooth x).localInverse
    let F := fun q : N × ℝ => (s q.1, q.2)
    have hF : ContMDiffAt (IN.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ F (pr x, t) :=
      ((p.smooth x).contMDiffAt_localInverse.comp (pr x,t) contMDiffAt_fst).prodMk contMDiffAt_snd
    have hm : MapsTo F (univ ×ˢ Ico 0 T) (univ ×ˢ Ico 0 T) :=
      fun q hq => ⟨mem_univ _, hq.2⟩
    refine ((hcomp _ (hm ht)).comp _ hF.contMDiffWithinAt hm).congr_of_eventuallyEq_of_mem ?_ ht
    have hm' : ∀ᶠ q : N × ℝ in 𝓝 (pr x,t), q.1 ∈ s.source :=
      continuous_fst.continuousAt.eventually (s.open_source.eventually_mem
        (p.smooth x).localInverse_mem_source)
    filter_upwards [hm'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq'
    have h := (hi q.2 hq'.2).apply_mpullback X Y (s q.1)
    rw [(p.smooth x).localInverse_right_inv hq] at h
    exact h.symm

include p in
omit [BoundarylessManifold I M] in
/-- The descended flow solves XCF. An orthonormal basis downstairs lifts to
an orthonormal basis, and the differential of the projection is independent
of time. -/
theorem xcf (hG : IsCrossCurvatureFlow G T)
    (hi : ∀ t ∈ Ico 0 T, (G t).IsLocalIsometry (B t) pr) :
    IsCrossCurvatureFlow B T := by
  have lift (t : ℝ) (ht : t ∈ Ioo 0 T) (x : M)
      (e : Module.Basis (Fin 3) ℝ (TangentSpace IN (pr x))) (ho : IsOrthonormal (B t) e) :
      ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (G t) b ∧
        ∀ i, mfderiv I IN pr x (b i) = e i := by
    obtain ⟨L,hL⟩ := p.smooth.isInvertible_mfderiv (by simp) x
    let b := e.map L.symm.toLinearEquiv
    have he (i : Fin 3) : mfderiv I IN pr x (b i) = e i := by
      unfold b
      rw [Module.Basis.map_apply, ← hL]
      exact L.apply_symm_apply _
    refine ⟨b, ?_, he⟩
    intro i j
    rw [← (hi t ⟨ht.1.le,ht.2⟩).apply_mfderiv, he, he]
    exact ho i j
  constructor
  · intro t ht y e ho
    obtain ⟨x, rfl⟩ := p.onto y
    obtain ⟨b, hb, he⟩ := lift t ht x e ho
    have neg := hG.negative t ht x b hb
    rw [nondegRm_localIsometry (hi t ⟨ht.1.le,ht.2⟩), he, he] at neg
    exact neg
  · intro t ht y e ho i j
    obtain ⟨x, rfl⟩ := p.onto y
    obtain ⟨b, hb, he⟩ := lift t ht x e ho
    have hcur := hi t ⟨ht.1.le,ht.2⟩
    have hr : ricci (G t) b = ricci (B t) e := by
      ext k l
      simp only [ricci, nondegRm_localIsometry hcur, he]
    have hE : einstein (G t) b = einstein (B t) e := by
      ext k l
      simp only [einstein, hr, ← hcur.apply_mfderiv, he]
    have hder : (fun r => B r (pr x) (e i) (e j)) =ᶠ[𝓝 t]
        fun r => G r x (b i) (b j) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr'
      rw [← (hi r ⟨hr'.1.le,hr'.2⟩).apply_mfderiv, he, he]
    rw [hder.deriv_eq, hG.equation t ht x b hb, hE]

include p in
omit [BoundarylessManifold I M] in
/-- Uniqueness among invariant flows upstairs follows from uniqueness on
the base, applied to the two descended metric families. In particular
when the base is closed the only uniqueness input here is the one on the
closed manifold. -/
theorem invariant_uniqueness
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b₀ : ContMDiffNondegenerateMetric (I := IN) (M := N)}
    (h₀ : g₀.IsLocalIsometry b₀ pr) (hu : XCFUniqueness b₀ T) :
    InvariantXCFUniqueness Γ g₀ T := by
  intro G₁ G₂ r₁ r₂ x₁ x₂ i₁ i₂ h₁ h₂
  have transfer (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
      (hr : RegularMetric g T) (hx : IsCrossCurvatureFlow g T)
      (hi : ∀ t ∈ Ico 0 T, InvariantMetric Γ (g t)) (hinit : g 0 = g₀) :
      ∃ b : ℝ → ContMDiffNondegenerateMetric (I := IN) (M := N),
        RegularMetric b T ∧ IsCrossCurvatureFlow b T ∧ b 0 = b₀ ∧
        ∀ t ∈ Ico 0 T, (g t).IsLocalIsometry (b t) pr := by
    let b := fun t => if ht : t ∈ Ioo 0 T then
      p.descend (hi t ⟨ht.1.le,ht.2⟩) (hr.positive t ⟨ht.1.le,ht.2⟩) else b₀
    have e : b 0 = b₀ := by simp [b]
    have iso (t : ℝ) (ht : t ∈ Ico 0 T) : (g t).IsLocalIsometry (b t) pr := by
      rcases ht.1.eq_or_lt with he | he
      · rw [← he, e, hinit]
        exact h₀
      · simp only [b, dite_eq_left (show t ∈ Ioo 0 T from ⟨he, ht.2⟩)]
        exact p.descend_isometry _ _
    exact ⟨b, p.regular hr iso, p.xcf hx iso, e, iso⟩
  obtain ⟨B₁, hr₁, hx₁, he₁, hi₁⟩ := transfer G₁ r₁ x₁ i₁ h₁
  obtain ⟨B₂, hr₂, hx₂, he₂, hi₂⟩ := transfer G₂ r₂ x₂ i₂ h₂
  intro t ht
  have hb := hu B₁ B₂ hr₁ hr₂ hx₁ hx₂ he₁ he₂ ht
  exact ContMDiffNondegenerateMetric.ext (fun z v w => by
    rw [← (hi₁ t ⟨ht.1.le,ht.2⟩).apply_mfderiv, hb,
      (hi₂ t ⟨ht.1.le,ht.2⟩).apply_mfderiv])

end DeckProjection

end HarnackFlows.CrossCurvature
