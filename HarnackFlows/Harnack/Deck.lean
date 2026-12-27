import HarnackFlows.Harnack.Power

/-!
# Co-compact changes of labels

A compact set of representatives gives a uniform interval of existence for
the label equation about each time. The flow domain is therefore closed as
well as open. Uniqueness implies that the labels commute with every symmetry,
so the same compact set works for the normal-static parametrization.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.SpacelikeFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : SpacelikeFamily I M gN)

/-- The symmetry preserves the speed and second fundamental form on the
geometric interval. We take an equivariant extension of the label field to
all times for the global change of variables. -/
structure PreservesFlowData (A : M ≃ₘ^∞⟮I, I⟯ M) : Prop where
  speed : ∀ t ∈ Ioo 0 x.T, ∀ y, x.f (A y) t = x.f y t
  second : ∀ t ∈ Ioo 0 x.T, ∀ y (v w : TangentSpace I y),
    x.h (A y, t) (mfderiv I I A y v) (mfderiv I I A y w) = x.h (y, t) v w
  field : ∀ t y, mfderiv I I A y (x.V_field y t) = x.V_field (A y) t

/-- A compact set of representatives for symmetries of a motion in (1.2). -/
structure CompactRepresentatives (K : Set M) : Prop where
  compact : IsCompact K
  cover : ∀ z : M, ∃ y ∈ K, ∃ A : M ≃ₘ^∞⟮I, I⟯ M, A y = z ∧ x.PreservesFlowData A

variable {x} {A : M ≃ₘ^∞⟮I, I⟯ M} {K : Set M}

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem PreservesFlowData.negativeV (ha : x.PreservesFlowData A) (t : ℝ) (y : M) :
    mfderiv I I A y (x.negativeV t y) = x.negativeV t (A y) := by
  unfold SpacelikeFamily.negativeV
  rw [map_neg, ha.field]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Each symmetry sends integral curves to integral curves. -/
theorem PreservesFlowData.map_curve (ha : x.PreservesFlowData A) {γ : ℝ → M} {u : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.negativeV u (γ u)))) :
    HasMFDerivAt 𝓘(ℝ) I (A ∘ γ) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.negativeV u (A (γ u)))) := by
  refine ((A.mdifferentiable (by simp) (γ u)).hasMFDerivAt.comp u hγ).congr_mfderiv ?_
  change (mfderiv I I A (γ u)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (x.negativeV u (γ u))) = _
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.comp_toSpanSingleton, ha.negativeV]

omit [FiniteDimensional ℝ E] [T2Space N] in
theorem PreservesFlowData.mem_domain (ha : x.PreservesFlowData A) {s t : ℝ} {y : M}
    (hy : ((s,t),y) ∈ timeDependentFlowDomain x.negativeV) :
    ((s,t),A y) ∈ timeDependentFlowDomain x.negativeV := by
  obtain ⟨a, b, hs, ht, hu⟩ := exists_Ioo_of_mem_timeDependentFlowDomain hy
  let γ := fun u => timeDependentFlowOf x.negativeV s u y
  have hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ) I (A ∘ γ) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.negativeV u (A (γ u)))) :=
    fun u hu' => ha.map_curve (hasMFDerivAt_timeDependentFlowOf (X := x.negativeV)
      (x.negativeV_smooth.of_le (by simp)) (hu u hu'))
  have h := mem_timeDependentFlowDomain_of_hasMFDerivAt (X := x.negativeV) hγ hs ht
  simpa only [Function.comp_apply, γ, timeDependentFlowOf_self] using h

omit [T2Space N] in
/-- Compactness gives a uniform existence time near every finite endpoint. -/
theorem CompactRepresentatives.mem_domain (hK : x.CompactRepresentatives K)
    (s t : ℝ) (z : M) : ((s,t),z) ∈ timeDependentFlowDomain x.negativeV := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M => (⟨p.2, x.negativeV p.1 p.2⟩ : TangentBundle I M)) :=
    x.negativeV_smooth.of_le (by simp)
  have ho := isOpen_timeDependentFlowDomain (X := x.negativeV) hX
  let U := {r | ((s,r),z) ∈ timeDependentFlowDomain x.negativeV}
  have hU : IsOpen U := ho.preimage (show Continuous (fun r : ℝ => ((s,r),z)) by fun_prop)
  have hsU : s ∈ U := mem_timeDependentFlowDomain_self (X := x.negativeV) hX s z
  suffices univ ⊆ U from this (mem_univ t)
  refine isPreconnected_univ.subset_of_closure_inter_subset hU ⟨s, mem_univ s, hsU⟩ ?_
  rintro r ⟨hr, _⟩
  have hsub : {(r,r)} ×ˢ K ⊆ timeDependentFlowDomain x.negativeV := by
    rintro ⟨q, y⟩ ⟨hq, _⟩
    change q = (r,r) at hq
    subst q
    exact mem_timeDependentFlowDomain_self (X := x.negativeV) hX r y
  obtain ⟨V, W, hV, _, hrV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK.compact ho hsub
  have hv : IsOpen {u : ℝ | (u,r) ∈ V} :=
    hV.preimage (show Continuous (fun u : ℝ => (u,r)) by fun_prop)
  obtain ⟨u, huV, huU⟩ := mem_closure_iff.mp hr _ hv (hrV (mem_singleton _))
  obtain ⟨y, hy, A, hAy, ha⟩ := hK.cover (timeDependentFlowOf x.negativeV s u z)
  have hret : ((u,r),timeDependentFlowOf x.negativeV s u z) ∈
      timeDependentFlowDomain x.negativeV := by
    rw [← hAy]
    exact ha.mem_domain (hVW ⟨huV, hKW hy⟩)
  exact (timeDependentFlowOf_trans_of_mem (X := x.negativeV) hX huU hret).1

omit [T2Space N] in
theorem CompactRepresentatives.completeLabels (hK : x.CompactRepresentatives K) :
    x.CompleteLabels := by
  constructor
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  rintro ⟨s,z⟩
  refine eq_univ_of_forall fun τ => ?_
  have h := hK.mem_domain s (s + τ) z
  rwa [mem_timeDependentFlowDomain, add_sub_cancel_left, mem_flowDomain] at h

section
variable [x.CompleteLabels]

omit [T2Space N] in
/-- Uniqueness of integral curves gives equivariance at every time. -/
theorem PreservesFlowData.backLabels (ha : x.PreservesFlowData A) (s t : ℝ) (y : M) :
    x.backLabels s t (A y) = A (x.backLabels s t y) := by
  let γ := fun u => x.backLabels s u y
  have hγ : ∀ u, HasMFDerivAt 𝓘(ℝ) I (A ∘ γ) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.negativeV u (A (γ u)))) :=
    fun u => ha.map_curve (x.backLabels_ode s y u)
  have h := timeDependentFlowOf_eq_of_forall_hasMFDerivAt (X := x.negativeV)
    (x.negativeV_smooth.of_le (by simp)) hγ s t
  simp only [Function.comp_apply, γ, x.backLabels_initial] at h
  exact h

omit [T2Space N] in
/-- Both pullbacks of the second fundamental form agree because the two
composite label maps agree. -/
theorem PreservesFlowData.asNormal (ha : x.PreservesFlowData A) (s : ℝ) (hx : x.Standard) :
    (x.asNormal s hx).PreservesFlowData A where
  speed := by
    intro t ht y
    change x.f (x.backLabels s t (A y)) t = x.f (x.backLabels s t y) t
    rw [ha.backLabels, ha.speed t ht]
  second := by
    intro t ht y v w
    let φ := x.backLabels s t
    have hc : φ ∘ A = A ∘ φ := funext (ha.backLabels s t)
    have h := congrArg (fun F : M → M =>
      x.h (F y,t) (mfderiv I I F y v) (mfderiv I I F y w)) hc
    have hA := A.mdifferentiable (by simp)
    have hφ := φ.mdifferentiable (by simp)
    rw [mfderiv_comp y (hφ _) (hA _), mfderiv_comp y (hA _) (hφ _),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
    rw [h_back s hx, h_back s hx]
    exact h.trans (ha.second t ht (φ y) (mfderiv I I φ y v) (mfderiv I I φ y w))

omit [T2Space N] in
/-- The same compact representatives work in the new labels. -/
theorem CompactRepresentatives.asNormal (hK : x.CompactRepresentatives K)
    (s : ℝ) (hx : x.Standard) : (x.asNormal s hx).CompactRepresentatives K := by
  refine ⟨hK.compact, fun z => ?_⟩
  obtain ⟨y, hy, A, hAy, ha⟩ := hK.cover z
  exact ⟨y, hy, A, hAy, ha.asNormal s hx⟩

end

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem compactRepresentatives_univ [CompactSpace M] (x : SpacelikeFamily I M gN) :
    x.CompactRepresentatives univ := by
  refine ⟨isCompact_univ, fun z => ⟨z, mem_univ _, Diffeomorph.refl _ _ _, rfl, ?_⟩⟩
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro t _ y v w
    change x.h (y,t) (mfderiv I I id y v) (mfderiv I I id y w) = _
    rw [mfderiv_id]
    rfl
  · intro t y
    change mfderiv I I id y (x.V_field y t) = _
    rw [mfderiv_id]
    rfl

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- On the geometric interval the invariance of `f` and `h` already implies
equivariance of the gradient. Only the extension outside the interval needs
to be checked separately. -/
theorem PreservesFlowData.of_extension
    (hs : ∀ t ∈ Ioo 0 x.T, ∀ y, x.f (A y) t = x.f y t)
    (hh : ∀ t ∈ Ioo 0 x.T, ∀ y (v w : TangentSpace I y),
      x.h (A y,t) (mfderiv I I A y v) (mfderiv I I A y w) = x.h (y,t) v w)
    (he : ∀ t ∉ Ioo 0 x.T, ∀ y, mfderiv I I A y (x.V_field y t) = x.V_field (A y) t) :
    x.PreservesFlowData A := by
  refine ⟨hs, hh, fun t y => ?_⟩
  by_cases ht : t ∈ Ioo 0 x.T
  · have hd : MDifferentiableAt I 𝓘(ℝ) (fun z => x.f z t) (A y) :=
      (x.hf_sm.comp (contMDiff_id.prodMk (contMDiff_const (c := t)))).mdifferentiable (by simp) _
    have hdf := mvfderiv_comp y hd (A.mdifferentiable (by simp) y)
    rw [show (fun z => x.f z t) ∘ A = (fun z => x.f z t) from funext (hs t ht)] at hdf
    have hu : Surjective (mfderiv I I A y) := by
      rw [← A.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (A.mfderivToContinuousLinearEquiv (by simp) y).surjective
    refine ((x.gTildeMetric t ht).isStrong.flatEquiv (A y)).injective
      (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := hu w
    change x.gTildeMetric t ht (A y) _ _ = x.gTildeMetric t ht (A y) _ _
    rw [x.hgTilde_eq t ht, x.hgTilde_eq t ht]
    apply congrArg (fun r : ℝ => (x.f (A y) t)⁻¹ * r)
    exact (hh t ht y (x.V_field y t) v).trans ((x.hV_grad (y,t) ht v).trans
      ((congrArg (fun L => L v) hdf).trans (x.hV_grad (A y,t) ht (mfderiv I I A y v)).symm))
  · exact he t ht y

/-- The two inequalities of Theorem 1.7 for the given motion with a compact
set of representatives. -/
theorem theorem_1_7_cocompact {n : ℕ} {F : OperatorCurvatureFn n (posCone n)}
    {p : ℝ} {B : ParallelWeight gN} (hx : x.Standard) (hK : x.CompactRepresentatives K)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) B) (hc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y,
      x.h (y,t) v v ≤ x.gMetric t ht y v v))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t := by
  let : x.CompleteLabels := hK.completeLabels
  let L := (h.asNormal 0 hx).flow ht contMDiff_const (.inr ⟨rfl, hc⟩)
  have D := hK.asNormal 0 hx
  obtain ⟨z, rfl⟩ := (x.backLabels 0 t).surjective y
  have H : 0 ≤ t * L.u z t + p / (p + 1) := by
    rcases hσ with hr | ⟨hl, hk⟩
    · exact L.theorem_5_5_riem_spaceform hc D.compact D.fundamental hr hp hp₁ rfl hF z t ht
    · have hκ (v : M) (r : ℝ) (hr : r ∈ Ioo 0 x.T) (w : TangentSpace I v) :
          (x.asNormal 0 hx).h (v,r) w w ≤ (x.asNormal 0 hx).gMetric r hr v w w := by
        rw [h_back 0 hx]
        exact hk (x.backLabels 0 r v) r hr (x.dBackLabels 0 v r w)
      exact L.theorem_5_7_lorentz_spaceform hc D.compact D.fundamental hl hp hp₁ rfl hF hκ z t ht
  have hf : 0 < L.f z t := L.f_pos_of_p_pos (y := z) ht hp
  have hd : 0 ≤ deriv ((x.asNormal 0 hx).f z) t +
      p / ((p + 1) * t) * x.f (x.backLabels 0 t z) t := by
    refine (div_nonneg (mul_nonneg H hf.le) ht.1.le).trans (le_of_eq ?_)
    change (t * (deriv (L.f z) t / L.f z t) + p / (p + 1)) * L.f z t / t =
      deriv (L.f z) t + p / ((p + 1) * t) * L.f z t
    field_simp [ht.1.ne', hf.ne', (by linarith : p + 1 ≠ 0)]
  rw [x.speed_back 0 hx z ht] at hd
  exact hd

end HarnackFlows.SpacelikeFamily
