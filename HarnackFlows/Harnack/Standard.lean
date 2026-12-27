import HarnackFlows.Harnack.MainTheorems

/-!
# Harnack inequalities in the standard parametrization

For a normal-static flow let the labels move with velocity `V = grad_h f`. The two
tangential velocities then cancel. We compute the derivative of the pulled back
speed and identify the correction with `b(df, df)` using the inverse of the
second fundamental form of the reparametrized immersion.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

namespace NormalStaticFlow
variable (fl : NormalStaticFlow I M gN)

/-- A family of changes of coordinates integrating the tangential field on the
time interval of the flow. Only these times are needed for the inequalities. -/
structure StandardParam where
  φ : ℝ → M ≃ₘ^∞⟮I, I⟯ M
  ode : ∀ (y : M) (t : ℝ), t ∈ Ioo 0 fl.T →
    HasMFDerivAt 𝓘(ℝ) I (fun s => φ s y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fl.V_field (φ t y) t))

/-- The spatial field in the order of variables used by the time-dependent flow. -/
def labelField (t : ℝ) (y : M) : TangentSpace I y := fl.V_field y t

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem labelField_smooth : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
    (fun p : ℝ × M => (⟨p.2, fl.labelField p.1 p.2⟩ : TangentBundle I M)) :=
  fl.hV_sm.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- Integration of the tangential velocity from the reference time `s₀`. -/
def standardParamOfComplete
    (hc : IsCompleteVectorField (timeDependentSuspensionField fl.labelField)) (s₀ : ℝ) :
    fl.StandardParam := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact {
    φ := fun t => timeDependentFlowDiffeomorph hc (n := ⊤) le_top fl.labelField_smooth s₀ t
    ode := fun y t _ => hasMFDerivAt_timeDependentFlowOf
      (X := fl.labelField) (s := s₀) (t := t) (x := y) (fl.labelField_smooth.of_le (by simp))
      (mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _)) }

omit [T2Space N] in
theorem labelField_complete [CompactSpace M] :
    IsCompleteVectorField (timeDependentSuspensionField fl.labelField) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    (fl.labelField_smooth.of_le (by simp))

/-- For compact hypersurfaces the label flow exists without any extra assumption. -/
def standardParam [CompactSpace M] (s₀ : ℝ) : fl.StandardParam :=
  fl.standardParamOfComplete fl.labelField_complete s₀

omit [T2Space N] in
theorem standardParam_initial [CompactSpace M] (s₀ : ℝ) (y : M) :
    (fl.standardParam s₀).φ s₀ y = y :=
  timeDependentFlowOf_self fl.labelField s₀ y

omit [T2Space N] in
theorem standardParam_smooth [CompactSpace M] (s₀ : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) I ∞ (fun p : M × ℝ => (fl.standardParam s₀).φ p.2 p.1) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact (contMDiff_timeDependentFlowOf fl.labelField_complete (n := ⊤) le_top
    fl.labelField_smooth).comp (((contMDiff_const (c := s₀)).prodMk contMDiff_snd).prodMk contMDiff_fst)

namespace StandardParam
variable {fl : NormalStaticFlow I M gN} (P : fl.StandardParam)

/-- Standard immersion. -/
def x (y : M) (t : ℝ) : N := fl.x (P.φ t y, t)

/-- Standard normal. -/
def ν (y : M) (t : ℝ) : TangentSpace IN (P.x y t) := fl.ν (P.φ t y, t)

/-- Speed at fixed standard labels. -/
def f (y : M) (t : ℝ) : ℝ := fl.f (P.φ t y) t

/-- Spatial differential in the standard parametrization. -/
def df (y : M) (t : ℝ) : TangentSpace I y →L[ℝ] ℝ :=
  mvfderiv I (fun z => P.f z t) y

/-- The tangent map of the change of labels. -/
def dφ (y : M) (t : ℝ) : TangentSpace I y ≃L[ℝ] TangentSpace I (P.φ t y) :=
  (P.φ t).mfderivToContinuousLinearEquiv (by simp) y

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem dφ_apply (y : M) (t : ℝ) (v : TangentSpace I y) :
    P.dφ y t v = mfderiv I I (P.φ t) y v := by
  rw [← (P.φ t).mfderivToContinuousLinearEquiv_coe (by simp)]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem label_velocity (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    curveVelocity I (fun s => P.φ s y) t = fl.V_field (P.φ t y) t := by
  unfold curveVelocity curveVelocityWithin
  rw [mfderivWithin_univ, (P.ode y t ht).mfderiv]
  exact one_smul ℝ _

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Equation (1.2). The change of labels cancels `-x_*V` in (1.1). -/
theorem velocity (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    curveVelocity IN (P.x y) t = (-fl.σ * P.f y t) • P.ν y t := by
  let z := P.φ t y
  let V := fl.V_field z t
  have hp := (P.ode y t ht).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) t)
  have hc := (HasMFDerivAt.comp (f := fun s => (P.φ s y, s)) (g := fl.x) t
    (fl.hx_sm.mdifferentiable (by simp) (z, t)).hasMFDerivAt hp).mfderiv
  have hv : curveVelocity IN (P.x y) t =
      mfderiv (I.prod 𝓘(ℝ)) IN fl.x (z, t) (V, (1 : ℝ)) := by
    unfold curveVelocity curveVelocityWithin
    rw [mfderivWithin_univ]
    change mfderiv 𝓘(ℝ) IN (fl.x ∘ fun s => (P.φ s y, s)) t (1 : ℝ) = _
    rw [hc]
    change mfderiv (I.prod 𝓘(ℝ)) IN fl.x (z, t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight V (1 : ℝ), (1 : ℝ)) = _
    congr 1
    exact Prod.ext (one_smul ℝ _) rfl
  let w : TangentSpace (I.prod 𝓘(ℝ)) (z, t) := (V, (0 : ℝ))
  have hs : ((V, (1 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) (z, t)) = dtField I (z, t) + w :=
    Prod.ext (zero_add _).symm (add_zero _).symm
  rw [hv, hs, map_add, fl.hflow (z, t) ht]
  exact sub_add_cancel _ _

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Pullback formula for the spatial differential of the speed. -/
theorem df_apply (y : M) (t : ℝ) (v : TangentSpace I y) :
    P.df y t v = mvfderiv I (fun z => fl.f z t) (P.φ t y) (P.dφ y t v) := by
  have h : MDifferentiableAt I 𝓘(ℝ) (fun z => fl.f z t) (P.φ t y) :=
    (fl.hf_sm.comp (contMDiff_id.prodMk (contMDiff_const (c := t)))).mdifferentiable (by simp) _
  rw [P.dφ_apply]
  exact congrArg (fun L => L v) (mvfderiv_comp y h ((P.φ t).mdifferentiable (by simp) y))

/-- The second fundamental form in standard labels. -/
def h (y : M) (t : ℝ) (v w : TangentSpace I y) : ℝ :=
  fl.h (P.φ t y, t) (P.dφ y t v) (P.dφ y t w)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem h_eq (y : M) (t : ℝ) (v w : TangentSpace I y) :
    P.h y t v w = gN (P.x y t)
      (gN.leviCivitaConnection.alongMap I (fun z => P.x z t) (fun z => P.ν z t) y v)
      (mfderiv I IN (fun z => P.x z t) y w) := by
  let j : M → M × ℝ := fun z => (P.φ t z, t)
  have hj : HasMFDerivAt I (I.prod 𝓘(ℝ)) j y
      ((mfderiv I I (P.φ t) y).prod
        (0 : TangentSpace I y →L[ℝ] TangentSpace 𝓘(ℝ) t)) :=
    (((P.φ t).mdifferentiable (by simp) y).hasMFDerivAt.prodMk
    (hasMFDerivAt_const t y))
  have hx := fl.hx_sm.mdifferentiable (by simp) (j y)
  have hν := mdifferentiableAt_sectionCoord fl.x fl.ν
    (fl.hν_sm.mdifferentiable (by simp) (j y))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x (j y)))
  have hc := gN.leviCivitaConnection.alongMap_comp (f := fl.x) (V := fl.ν) (g := j)
    hj.mdifferentiableAt hx hν
  have hv := congrArg (fun L => L v) hc
  rw [ContinuousLinearMap.comp_apply, show mfderiv I (I.prod 𝓘(ℝ)) j y = _ from hj.mfderiv] at hv
  have hw := congrArg (fun L => L w) (HasMFDerivAt.comp (f := j) (g := fl.x) y hx.hasMFDerivAt hj).mfderiv
  unfold h
  rw [P.dφ_apply, P.dφ_apply]
  exact congrArg₂ (fun v w => gN (P.x y t) v w) hv.symm hw.symm

/-- Raise a covector using the inverse of the second fundamental form. -/
def sharp (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) (α : TangentSpace I y →L[ℝ] ℝ) :
    TangentSpace I y :=
  (P.dφ y t).symm (fl.WInv (p := (P.φ t y, t)) ht
    (fl.gSharp (p := (P.φ t y, t)) ht (α.comp (P.dφ y t).symm.toContinuousLinearMap)))

/-- The inverse pairing `b` on spatial covectors. -/
def b (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T)
    (α β : TangentSpace I y →L[ℝ] ℝ) : ℝ := β (P.sharp y ht α)

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem h_sharp (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T)
    (α : TangentSpace I y →L[ℝ] ℝ) (v : TangentSpace I y) :
    P.h y t (P.sharp y ht α) v = α v := by
  unfold h sharp
  rw [ContinuousLinearEquiv.apply_symm_apply, fl.h_WInv ht, fl.g_gSharp ht,
    ContinuousLinearMap.comp_apply]
  exact congrArg α ((P.dφ y t).symm_apply_apply v)

omit [BoundarylessManifold I M] [T2Space N] in
theorem b_symm (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T)
    (α β : TangentSpace I y →L[ℝ] ℝ) : P.b y ht α β = P.b y ht β α := by
  unfold b
  rw [← P.h_sharp y ht β, ← P.h_sharp y ht α]
  exact fl.h_symm (p := (P.φ t y, t)) ht _ _

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- The spatial gradient in standard coordinates pushes forward to `V`. -/
theorem dφ_sharp_df (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    P.dφ y t (P.sharp y ht (P.df y t)) = fl.V_field (P.φ t y) t := by
  let p := (P.φ t y, t)
  have heq : fl.W p (P.dφ y t (P.sharp y ht (P.df y t))) = fl.W p (fl.V_field p.1 p.2) := by
    refine fl.g_eq_of_eq_all (p := p) ht fun w => ?_
    obtain ⟨v, rfl⟩ := (P.dφ y t).surjective w
    rw [fl.g_W_eq_h ht, fl.g_W_eq_h ht]
    exact (P.h_sharp y ht (P.df y t) v).trans
      ((P.df_apply y t v).trans (fl.hV_grad p ht (P.dφ y t v)).symm)
  have hv := congrArg (fl.WInv (p := p) ht) heq
  rw [fl.WInv_W ht, fl.WInv_W ht] at hv
  exact hv

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Equation (1.3) before division by the speed. -/
theorem deriv_sub_b (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) = deriv (fl.f (P.φ t y)) t := by
  have hd := (hasDerivAt_prod_curve I fl.hf_sm (P.ode y t ht).mdifferentiableAt).deriv
  change deriv (P.f y) t = _ at hd
  rw [hd, P.label_velocity y ht]
  unfold b
  rw [P.df_apply, P.dφ_sharp_df y ht]
  exact add_sub_cancel_right _ _

/-- The quotient appearing in the critical case of Theorem 1.1. -/
def ratio (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) : ℝ :=
  (deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t)) / P.f y t

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem eq_1_3 (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    P.ratio y ht = fl.u (P.φ t y) t := by
  rw [ratio, P.deriv_sub_b y ht]
  rfl

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem sup_ratio {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    (⨆ y : M, P.ratio y ht) = ⨆ z : M, fl.u z t := by
  simp_rw [P.eq_1_3 _ ht]
  exact (P.φ t).surjective.iSup_comp (fun z => fl.u z t)

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem inf_ratio {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    (⨅ y : M, P.ratio y ht) = ⨅ z : M, fl.u z t := by
  simp_rw [P.eq_1_3 _ ht]
  exact (P.φ t).surjective.iInf_comp (fun z => fl.u z t)

end StandardParam
end NormalStaticFlow

namespace CurvatureSpeedFlow
variable {n : ℕ} (fl : CurvatureSpeedFlow I M gN n)
  (P : fl.toNormalStaticFlow.StandardParam)

/-! In the noncompact case the conclusions hold for every diffeomorphism family
integrating `V` on the flow interval. For a compact hypersurface one can always use
`fl.standardParam s₀`, with any choice of reference time. -/

theorem theorem_1_1_standard_gt_neg1 (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨ fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ realSgn (fl.p_exp * (fl.p_exp + 1)) *
        (deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
          ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2))
    (hp_gt : -1 < fl.p_exp) (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ) :
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        (fl.p_exp / ((fl.p_exp + 1) * t)) * P.f y t := by
  intro y t ht
  rw [P.deriv_sub_b y ht]
  exact fl.theorem_1_1_speed_form_gt_neg1 hflat hK hfund_u hsdot hφ_anti hφ_cond hp_gt hconc (P.φ t y) t ht

theorem theorem_1_1_standard_lt_neg1 (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨ fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
        ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2)
    (hp_lt : fl.p_exp < -1) (hconv : ConvexOn ℝ (posCone n) fl.F.dualΦ) :
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        (fl.p_exp / ((fl.p_exp + 1) * t)) * P.f y t ≤ 0 := by
  intro y t ht
  rw [P.deriv_sub_b y ht]
  exact fl.theorem_1_1_speed_form_lt_neg1 hflat hK hfund_u hsdot hφ_anti hφ_cond hp_lt hconv (P.φ t y) t ht

theorem theorem_1_1_standard_crit_invConcave_sup_anti [Nonempty M] (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < fl.T) :
    (⨆ y : M, P.ratio y (t := t₂) ⟨ht₁.trans_le ht₁₂, ht₂⟩) ≤
      (⨆ y : M, P.ratio y (t := t₁) ⟨ht₁, ht₁₂.trans_lt ht₂⟩) := by
  rw [P.sup_ratio, P.sup_ratio]
  exact ciSup_le (fl.theorem_5_3_flat_crit_invConcave_sup_anti hflat hK hfund_u
    hp_neg1 hφ_one hconc ht₁ ht₁₂ ht₂)

theorem theorem_1_1_standard_crit_invConvex_inf_mono [Nonempty M] (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.dualΦ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < fl.T) :
    (⨅ y : M, P.ratio y (t := t₁) ⟨ht₁, ht₁₂.trans_lt ht₂⟩) ≤
      (⨅ y : M, P.ratio y (t := t₂) ⟨ht₁.trans_le ht₁₂, ht₂⟩) := by
  rw [P.inf_ratio, P.inf_ratio]
  exact le_ciInf (fl.theorem_5_3_flat_crit_invConvex_inf_mono hflat hK hfund_u
    hp_neg1 hφ_one hconv ht₁ ht₁₂ ht₂)

theorem theorem_1_6_standard [CompactSpace M] {R_scal : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1) (hψ_one : fl.ψ = fun _ => 1) :
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) -
        (R_scal / (n + 1 : ℝ)) * P.f y t + (1 / (2 * t)) * P.f y t := by
  intro y t ht
  rw [P.deriv_sub_b y ht]
  exact fl.theorem_1_6_mcf_einstein heinst hσ hF hp1 hφ_one hψ_one (P.φ t y) t ht

theorem theorem_1_7_i_standard [CompactSpace M] (hcsc : HasConstSectCurv gN 1)
    (hσ : fl.σ = 1) (hp_pos : 0 < fl.p_exp) (hp_le1 : fl.p_exp ≤ 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ) :
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        (fl.p_exp / ((fl.p_exp + 1) * t)) * P.f y t := by
  intro y t ht
  rw [P.deriv_sub_b y ht]
  exact fl.theorem_1_7_i_speed_form hcsc hσ hp_pos hp_le1 hφ_one hconv (P.φ t y) t ht

theorem theorem_1_7_ii_standard [CompactSpace M] (hcsc : HasConstSectCurv gN 1)
    (hσ : fl.σ = -1) (hp_pos : 0 < fl.p_exp) (hp_le1 : fl.p_exp ≤ 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ)
    (hκ_le1 : ∀ (y : M) (t : ℝ) (ht : t ∈ Set.Ioo 0 fl.T) (v : TangentSpace I y),
      fl.h (y, t) v v ≤ fl.gMetric t ht y v v) :
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        (fl.p_exp / ((fl.p_exp + 1) * t)) * P.f y t := by
  intro y t ht
  rw [P.deriv_sub_b y ht]
  exact fl.theorem_1_7_ii_speed_form hcsc hσ hp_pos hp_le1 hφ_one hconv hκ_le1 (P.φ t y) t ht

end CurvatureSpeedFlow

namespace NormalStaticFlow
variable (fl : NormalStaticFlow I M gN)

/-- Spatial changes of coordinates preserving the speed and second fundamental form. -/
structure PreservesFlowData (A : M ≃ₘ^∞⟮I, I⟯ M) : Prop where
  speed : ∀ t ∈ Ioo 0 fl.T, ∀ y, fl.f (A y) t = fl.f y t
  second : ∀ t ∈ Ioo 0 fl.T, ∀ y (v w : TangentSpace I y),
    fl.h (A y, t) (mfderiv I I A y v) (mfderiv I I A y w) = fl.h (y, t) v w

/-- A compact set of representatives for symmetries of the speed and second form.
This does not require freeness or a smooth quotient. -/
structure CompactRepresentatives (K : Set M) : Prop where
  compact : IsCompact K
  cover : ∀ x : M, ∃ y ∈ K, ∃ A : M ≃ₘ^∞⟮I, I⟯ M, A y = x ∧ fl.PreservesFlowData A

variable {fl} {A : M ≃ₘ^∞⟮I, I⟯ M} {K : Set M}

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem PreservesFlowData.ratio (ha : fl.PreservesFlowData A)
    {t : ℝ} (ht : t ∈ Ioo 0 fl.T) (y : M) : fl.u (A y) t = fl.u y t := by
  have he : fl.f (A y) =ᶠ[𝓝 t] fl.f y :=
    (isOpen_Ioo.eventually_mem ht).mono fun u hu => ha.speed u hu y
  rw [u, u, he.deriv_eq, he.eq_of_nhds]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem CompactRepresentatives.fundamental (hK : fl.CompactRepresentatives K) :
    ∀ x : M, ∀ t ∈ Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t := by
  intro x t ht
  obtain ⟨y, hy, A, rfl, ha⟩ := hK.cover x
  exact ⟨y, hy, ha.ratio ht y⟩

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem PreservesFlowData.labelField (ha : fl.PreservesFlowData A)
    {t : ℝ} (ht : t ∈ Ioo 0 fl.T) (y : M) :
    mfderiv I I A y (fl.labelField t y) = fl.labelField t (A y) := by
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun z => fl.f z t) (A y) :=
    (fl.hf_sm.comp (contMDiff_id.prodMk (contMDiff_const (c := t)))).mdifferentiable (by simp) _
  have hdf := mvfderiv_comp y hd (A.mdifferentiable (by simp) y)
  rw [show (fun z => fl.f z t) ∘ A = (fun z => fl.f z t) from funext (ha.speed t ht)] at hdf
  have hsurj : Surjective (mfderiv I I A y) := by
    rw [← A.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (A.mfderivToContinuousLinearEquiv (by simp) y).surjective
  let p := (A y, t)
  have heq : fl.W p (mfderiv I I A y (fl.labelField t y)) = fl.W p (fl.labelField t (A y)) := by
    refine fl.g_eq_of_eq_all (p := p) ht fun w => ?_
    obtain ⟨v, rfl⟩ := hsurj w
    rw [fl.g_W_eq_h ht, fl.g_W_eq_h ht, ha.second t ht]
    exact (fl.hV_grad (y, t) ht v).trans
      ((congrArg (fun L => L v) hdf).trans (fl.hV_grad p ht (mfderiv I I A y v)).symm)
  have hv := congrArg (fl.WInv (p := p) ht) heq
  rw [fl.WInv_W ht, fl.WInv_W ht] at hv
  exact hv

omit [T2Space N] in
/-- A symmetry transports local solutions, with no condition on how the velocity
field was extended outside the time interval of the geometric flow. -/
theorem PreservesFlowData.mem_domain (ha : fl.PreservesFlowData A)
    {s t : ℝ} (hs : s ∈ Ioo 0 fl.T) (ht : t ∈ Ioo 0 fl.T) {y : M}
    (hy : ((s, t), y) ∈ timeDependentFlowDomain fl.labelField) :
    ((s, t), A y) ∈ timeDependentFlowDomain fl.labelField := by
  obtain ⟨a, b, hs', ht', hu⟩ := exists_Ioo_of_mem_timeDependentFlowDomain hy
  let γ := fun u => timeDependentFlowOf fl.labelField s u y
  have hγ : ∀ u ∈ Ioo (max 0 a) (min fl.T b), HasMFDerivAt 𝓘(ℝ) I (A ∘ γ) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fl.labelField u (A (γ u)))) := by
    intro u hu'
    have h₁ : u ∈ Ioo 0 fl.T := ⟨(max_lt_iff.mp hu'.1).1, (lt_min_iff.mp hu'.2).1⟩
    have h₂ : u ∈ Ioo a b := ⟨(max_lt_iff.mp hu'.1).2, (lt_min_iff.mp hu'.2).2⟩
    have hder := hasMFDerivAt_timeDependentFlowOf (X := fl.labelField)
      (fl.labelField_smooth.of_le (by simp)) (hu u h₂)
    refine ((A.mdifferentiable (by simp) (γ u)).hasMFDerivAt.comp u hder).congr_mfderiv ?_
    change (mfderiv I I A (γ u)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fl.labelField u (γ u))) = _
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, ha.labelField h₁]
  have h := mem_timeDependentFlowDomain_of_hasMFDerivAt (X := fl.labelField) hγ
    (show s ∈ Ioo (max 0 a) (min fl.T b) from
      ⟨max_lt hs.1 hs'.1, lt_min hs.2 hs'.2⟩)
    (show t ∈ Ioo (max 0 a) (min fl.T b) from
      ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩)
  simpa only [Function.comp_apply, γ, timeDependentFlowOf_self] using h

omit [T2Space N] in
/-- The domain of the label flow is relatively closed in `(0,T)` by compactness of
the representatives. Since it is also open and contains `s`, it is all of `(0,T)`. -/
theorem CompactRepresentatives.mem_domain (hK : fl.CompactRepresentatives K)
    {s t : ℝ} (hs : s ∈ Ioo 0 fl.T) (ht : t ∈ Ioo 0 fl.T) (x : M) :
    ((s, t), x) ∈ timeDependentFlowDomain fl.labelField := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M => (⟨p.2, fl.labelField p.1 p.2⟩ : TangentBundle I M)) :=
    fl.labelField_smooth.of_le (by simp)
  have ho := isOpen_timeDependentFlowDomain (X := fl.labelField) hX
  let U := {r | ((s, r), x) ∈ timeDependentFlowDomain fl.labelField}
  have hU : IsOpen U := ho.preimage (show Continuous (fun r : ℝ => ((s, r), x)) by fun_prop)
  have hsU : s ∈ U := mem_timeDependentFlowDomain_self (X := fl.labelField) hX s x
  suffices Ioo 0 fl.T ⊆ U from this ht
  refine isPreconnected_Ioo.subset_of_closure_inter_subset hU ⟨s, hs, hsU⟩ ?_
  rintro r ⟨hr, hrT⟩
  have hsub : {(r, r)} ×ˢ K ⊆ timeDependentFlowDomain fl.labelField := by
    rintro ⟨q, y⟩ ⟨hq, _⟩
    change q = (r, r) at hq
    subst q
    exact mem_timeDependentFlowDomain_self (X := fl.labelField) hX r y
  obtain ⟨V, W, hV, _, hrV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK.compact ho hsub
  have hv : IsOpen {u : ℝ | (u, r) ∈ V} :=
    hV.preimage (show Continuous (fun u : ℝ => (u, r)) by fun_prop)
  obtain ⟨u, ⟨huV, huT⟩, huU⟩ := mem_closure_iff.mp hr _
    (hv.inter isOpen_Ioo) ⟨hrV (mem_singleton _), hrT⟩
  obtain ⟨y, hy, A, hAy, ha⟩ := hK.cover (timeDependentFlowOf fl.labelField s u x)
  have hret : ((u, r), timeDependentFlowOf fl.labelField s u x) ∈
      timeDependentFlowDomain fl.labelField := by
    rw [← hAy]
    exact ha.mem_domain huT hrT (hVW ⟨huV, hKW hy⟩)
  exact (timeDependentFlowOf_trans_of_mem (X := fl.labelField) hX huU hret).1

/-- The time map on a co-compact solution, with inverse given by reversing the two times. -/
def CompactRepresentatives.timeMap (hK : fl.CompactRepresentatives K)
    {s t : ℝ} (hs : s ∈ Ioo 0 fl.T) (ht : t ∈ Ioo 0 fl.T) : M ≃ₘ^∞⟮I, I⟯ M := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M => (⟨p.2, fl.labelField p.1 p.2⟩ : TangentBundle I M)) :=
    fl.labelField_smooth.of_le (by simp)
  exact {
    toFun := timeDependentFlowOf fl.labelField s t
    invFun := timeDependentFlowOf fl.labelField t s
    left_inv := fun y => (timeDependentFlowOf_symm_of_mem hX (hK.mem_domain hs ht y)).2
    right_inv := fun y => (timeDependentFlowOf_symm_of_mem hX (hK.mem_domain ht hs y)).2
    contMDiff_toFun := fun y => contMDiffAt_timeDependentFlowOf (n := ⊤) le_top
      fl.labelField_smooth (hK.mem_domain hs ht y)
    contMDiff_invFun := fun y => contMDiffAt_timeDependentFlowOf (n := ⊤) le_top
      fl.labelField_smooth (hK.mem_domain ht hs y) }

/-- Standard parametrization on the entire geometric time interval of a co-compact
flow. At times outside that interval we assign the identity map. -/
def CompactRepresentatives.standardParam (hK : fl.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T) : fl.StandardParam := by
  classical
  let φ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    if ht : t ∈ Ioo 0 fl.T then hK.timeMap hs ht else Diffeomorph.refl _ _ _
  refine ⟨φ, ?_⟩
  intro y t ht
  have he : (fun r => φ r y) =ᶠ[𝓝 t] (fun r => timeDependentFlowOf fl.labelField s r y) := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
    dsimp only [φ]
    rw [dite_eq_left hr]
    rfl
  have hd := hasMFDerivAt_timeDependentFlowOf (X := fl.labelField)
    (fl.labelField_smooth.of_le (by simp)) (hK.mem_domain hs ht y)
  refine (hd.congr_of_eventuallyEq_abuse he).congr_mfderiv ?_
  have hyt : φ t y = timeDependentFlowOf fl.labelField s t y := he.eq_of_nhds
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (fl.labelField t (timeDependentFlowOf fl.labelField s t y))) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight (fl.labelField t (φ t y)))
  rw [hyt]

omit [T2Space N] in
theorem CompactRepresentatives.standardParam_apply (hK : fl.CompactRepresentatives K)
    {s t : ℝ} (hs : s ∈ Ioo 0 fl.T) (ht : t ∈ Ioo 0 fl.T) (x : M) :
    (hK.standardParam hs).φ t x = timeDependentFlowOf fl.labelField s t x := by
  dsimp only [standardParam]
  rw [dite_eq_left ht]
  rfl

omit [T2Space N] in
theorem CompactRepresentatives.standardParam_initial (hK : fl.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T) (x : M) : (hK.standardParam hs).φ s x = x := by
  rw [hK.standardParam_apply hs hs, timeDependentFlowOf_self]


omit [T2Space N] in
theorem CompactRepresentatives.standardParam_smooth (hK : fl.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ (fun q : M × ℝ => (hK.standardParam hs).φ q.2 q.1) p := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := contMDiffAt_uncurry_timeDependentFlowOf (n := ⊤) le_top fl.labelField_smooth
    (hK.mem_domain hs hp p.1)
  have hc' : ContMDiffAt (I.prod 𝓘(ℝ)) I ∞
      (fun q : M × ℝ => timeDependentFlowOf fl.labelField s q.2 q.1) p :=
    hc.comp (f := fun q : M × ℝ => (q.2, q.1))
      (g := Function.uncurry (timeDependentFlowOf fl.labelField s)) p
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  refine hc'.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem hp)] with q hq
  exact hK.standardParam_apply hs hq q.1

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem compactRepresentatives_univ [CompactSpace M] (fl : NormalStaticFlow I M gN) :
    fl.CompactRepresentatives Set.univ := by
  refine ⟨isCompact_univ, fun x => ⟨x, mem_univ _, Diffeomorph.refl _ _ _, rfl, ?_⟩⟩
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro t _ y v w
  change fl.h (y, t) (mfderiv I I id y v) (mfderiv I I id y w) = _
  rw [mfderiv_id]
  rfl

end NormalStaticFlow

namespace CurvatureSpeedFlow
variable {n : ℕ} (fl : CurvatureSpeedFlow I M gN n)

/-- Theorem 1.1 in the standard parametrization for compact and co-compact data.
The label diffeomorphisms and the compactness condition for the maximum principle
are both derived from the same compact set of representatives. -/
theorem theorem_1_1_standard (hflat : IsFlatMetric gN)
    {K : Set M} (hK : fl.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T)
    (hsdot : (∀ y : M, ∀ t ∈ Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Ioo 0 fl.T,
      0 ≤ realSgn (fl.p_exp * (fl.p_exp + 1)) *
        (deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
          ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2))
    (hcurv : (-1 < fl.p_exp ∧ ConcaveOn ℝ (posCone n) fl.F.dualΦ) ∨
      (fl.p_exp < -1 ∧ ConvexOn ℝ (posCone n) fl.F.dualΦ)) :
    let P := hK.standardParam hs
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      let Q := deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        (fl.p_exp / ((fl.p_exp + 1) * t)) * P.f y t
      if -1 < fl.p_exp then 0 ≤ Q else Q ≤ 0 := by
  intro P y t ht Q
  rcases hcurv with ⟨hp, hconc⟩ | ⟨hp, hconv⟩
  · rw [ite_eq_left hp]
    exact fl.theorem_1_1_standard_gt_neg1 P hflat hK.compact hK.fundamental hsdot hφ_anti
      hφ_cond hp hconc y t ht
  · rw [ite_eq_right (not_lt.mpr hp.le)]
    refine fl.theorem_1_1_standard_lt_neg1 P hflat hK.compact hK.fundamental hsdot hφ_anti
      ?_ hp hconv y t ht
    intro z r hr
    have H := hφ_cond z r hr
    have hpos : 0 < fl.p_exp * (fl.p_exp + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rwa [realSgn_pos_of_pos hpos, one_mul] at H

/-- At `p = -1`, both extremum comparisons refer to the spatial ratio in
standard coordinates. The sign of `f` reverses the estimate from Lemma 5.1. -/
theorem theorem_1_1_standard_critical [Nonempty M] (hflat : IsFlatMetric gN)
    {K : Set M} (hK : fl.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T)
    (hp : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < fl.T) :
    let P := hK.standardParam hs
    let r₁ := fun y => P.ratio y (t := t₁) ⟨ht₁, ht₁₂.trans_lt ht₂⟩
    let r₂ := fun y => P.ratio y (t := t₂) ⟨ht₁.trans_le ht₁₂, ht₂⟩
    (ConcaveOn ℝ (posCone n) fl.F.dualΦ → iSup r₂ ≤ iSup r₁) ∧
    (ConvexOn ℝ (posCone n) fl.F.dualΦ → iInf r₁ ≤ iInf r₂) := by
  intro P _ _
  exact ⟨fun h => fl.theorem_1_1_standard_crit_invConcave_sup_anti P hflat hK.compact
    hK.fundamental hp hφ_one h ht₁ ht₁₂ ht₂,
    fun h => fl.theorem_1_1_standard_crit_invConvex_inf_mono P hflat hK.compact
    hK.fundamental hp hφ_one h ht₁ ht₁₂ ht₂⟩

end CurvatureSpeedFlow
end HarnackFlows
