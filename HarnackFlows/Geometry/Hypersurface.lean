import HarnackFlows.Geometry.PrincipalFrames
import HarnackFlows.Geometry.PolarForms
import HarnackFlows.Geometry.Interior

/-!
# Fundamental forms of a spacelike hypersurface

For a smooth family of strictly convex spacelike hypersurfaces on an open
time interval, we construct the two metrics, the tangential projection
and the spatial gradient with respect to the second fundamental form.
No extension to the initial time is needed.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- A strictly convex spacelike family. Its only fields are the immersion,
the unit normal, the time horizon, the causal sign and their hypotheses. -/
structure Hypersurface (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) where
  codim : Module.finrank ℝ EN = Module.finrank ℝ E + 1
  /-- Time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Causal sign `σ = gN(ν, ν) ∈ {-1, 1}` (`+1` Riemannian, `-1` Lorentzian). -/
  σ : ℝ
  hσ : σ ^ 2 = 1
  /-- Smooth 1-parameter family of hypersurface immersions `x : M × ℝ → N`. -/
  x : M × ℝ → N
  hx_sm : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T → ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ x q
  /-- Smooth unit normal field `ν` along `x`. -/
  ν : ∀ p : M × ℝ, TangentSpace IN (x p)
  hν_sm : ∀ q : M × ℝ, q.2 ∈ Ioo 0 T →
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (x p) (ν p)) q
  hν_unit : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → gN (x p) (ν p) (ν p) = σ
  hν_orth : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    gN (x p) (ν p) (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) = 0
  /-- The induced form is positive definite. -/
  spacelike : ∀ p : M × ℝ, p.2 ∈ Ioo 0 T → ∀ v : TangentSpace I p.1, v ≠ 0 →
    0 < gN (x p) (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ)))
      (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ)))
  /-- Strict convexity means `h(v, v) > 0` for all nonzero `v ∈ T_y M`, `t ∈ (0, T)`. -/
  hh_pos : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1, v ≠ 0 →
    0 < gN (x p) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν p (v, (0 : ℝ)))
          (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ)))

namespace Hypersurface

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (D : Hypersurface I M gN) {q : M × ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
theorem near (hq : q.2 ∈ Ioo 0 D.T) : ∀ᶠ p : M × ℝ in 𝓝 q, p.2 ∈ Ioo 0 D.T :=
  continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)

def dx (p : M × ℝ) : TangentSpace I p.1 →L[ℝ] TangentSpace IN (D.x p) :=
  (mfderiv (I.prod 𝓘(ℝ)) IN D.x p).comp (ContinuousLinearMap.inl ℝ (TangentSpace I p.1) ℝ)

def Dx (S : ∀ p : M × ℝ, TangentSpace IN (D.x p)) (p : M × ℝ) :
    TangentSpace I p.1 →L[ℝ] TangentSpace IN (D.x p) :=
  (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x S p).comp
    (ContinuousLinearMap.inl ℝ (TangentSpace I p.1) ℝ)

def first (p : M × ℝ) : TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (D.dx p)).comp ((gN (D.x p)).comp (D.dx p))

def second (p : M × ℝ) : TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (D.dx p)).comp ((gN (D.x p)).comp (D.Dx D.ν p))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
theorem second_pos (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) (hv : v ≠ 0) :
    0 < D.second q v v := D.hh_pos q hq v hv

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma contMDiffAt_dx_lift {X : ∀ y : M, TangentSpace I y} {p : M × ℝ}
    (hp : p.2 ∈ Ioo 0 D.T) (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (D.x q) (D.dx q (X q.1))) p :=
  ((D.hx_sm p hp).contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) p (liftField I X p))
    (m := ∞) (by simp)).comp p
    (contMDiffAt_prodVectorField hX (contMDiff_zeroField_real p.2))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma contMDiffAt_Dx_lift {S : ∀ q : M × ℝ, TangentSpace IN (D.x q)} {p : M × ℝ}
    (hS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (D.x q) (S q)) p)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (D.x q) (D.Dx S q (X q.1))) p := by
  have := nondegLCContMDiff gN
  exact gN.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
    (by simpa using hS) (contMDiffAt_prodVectorField hX (contMDiff_zeroField_real p.2))

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem Dx_dx_sub_Dx_dx {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 D.T) :
    D.Dx (fun q => D.dx q (Y q.1)) p (X p.1) - D.Dx (fun q => D.dx q (X q.1)) p (Y p.1) =
      D.dx p (mlieBracket I X Y p.1) := by
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((D.hx_sm p hp).of_le (by simp)) ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hY).mdifferentiable (by simp) p)
  rw [mlieBracket_liftField_liftField I hX hY p] at hcomm
  exact hcomm

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Normal component of `D_X (x_* Y)` is `-h(X, Y)`. -/
lemma gN_Dx_dx_nu {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 D.T)
    {Y : ∀ y : M, TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)))
    (v : TangentSpace I p.1) :
    gN (D.x p) (D.Dx (fun q => D.dx q (Y q.1)) p v) (D.ν p) = -D.second p v (Y p.1) := by
  have hev : (fun q : M × ℝ => gN (D.x q) (D.ν q) (D.dx q (Y q.1))) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [D.near hp] with q hq
    exact D.hν_orth q hq (Y q.1)
  have h0 : mvfderiv (I.prod 𝓘(ℝ)) (fun q => gN (D.x q) (D.ν q) (D.dx q (Y q.1))) p (v, (0 : ℝ)) = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
  have hprod := nondeg_mvfderiv_alongMap gN ((D.hx_sm p hp).mdifferentiableAt (by simp))
    ((D.hν_sm p hp).mdifferentiableAt (by simp))
    ((D.contMDiffAt_dx_lift hp (hY p.1)).mdifferentiableAt (by simp)) (v, (0 : ℝ))
  rw [hprod, nondeg_symm gN (D.x p) (D.ν p)] at h0
  change D.second p v (Y p.1) + gN (D.x p) (D.Dx (fun q => D.dx q (Y q.1)) p v) (D.ν p) = 0 at h0
  exact eq_neg_of_add_eq_zero_right h0

omit [BoundarylessManifold I M] [T2Space N] in
/-- Symmetry of the second fundamental form. -/
theorem second_symm {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 D.T) (v w : TangentSpace I p.1) :
    D.second p v w = D.second p w v := by
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  have htors := D.Dx_dx_sub_Dx_dx hX hY p hp
  have hpair := congrArg (fun ξ => gN (D.x p) ξ (D.ν p)) htors
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, nondeg_symm gN (D.x p) (D.dx p _) (D.ν p)] at hpair
  have horth : gN (D.x p) (D.ν p) (D.dx p (mlieBracket I X Y p.1)) = 0 := D.hν_orth p hp _
  rw [horth, D.gN_Dx_dx_nu hp hY (X p.1), D.gN_Dx_dx_nu hp hX (Y p.1), hxX, hyY] at hpair
  linarith


omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem first_sm (hq : q.2 ∈ Ioo 0 D.T) {U V : ∀ y : M, TangentSpace I y}
    (hU : CMDiffAt ∞ (T% U) q.1) (hV : CMDiffAt ∞ (T% V) q.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun r => D.first r (U r.1) (V r.1)) q :=
  nondeg_contMDiffAt_alongMap gN (D.hx_sm q hq)
    (D.contMDiffAt_dx_lift hq hU) (D.contMDiffAt_dx_lift hq hV)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem second_sm (hq : q.2 ∈ Ioo 0 D.T) {U V : ∀ y : M, TangentSpace I y}
    (hU : CMDiffAt ∞ (T% U) q.1) (hV : CMDiffAt ∞ (T% V) q.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun r => D.second r (U r.1) (V r.1)) q :=
  nondeg_contMDiffAt_alongMap gN (D.hx_sm q hq)
    (D.contMDiffAt_Dx_lift (D.hν_sm q hq) hU) (D.contMDiffAt_dx_lift hq hV)

def inducedMetric (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  sliceMetric (I := I) D.first t (fun y v w => nondeg_symm gN (D.x (y,t)) (D.dx (y,t) v) (D.dx (y,t) w))
    (fun y v hv => (D.spacelike (y,t) ht v hv).ne')
    (fun y _ _ hU hV => D.first_sm (q := (y,t)) ht hU hV)

def secondMetric (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  sliceMetric (I := I) D.second t (fun y => D.second_symm (p := (y,t)) ht)
    (fun y v hv => (D.second_pos (q := (y,t)) ht v hv).ne')
    (fun y _ _ hU hV => D.second_sm (q := (y,t)) ht hU hV)

/-- Velocity of the given immersion. -/
def velocity (q : M × ℝ) : TangentSpace IN (D.x q) :=
  mfderiv (I.prod 𝓘(ℝ)) IN D.x q (dtField I q)

/-- In (1.2) the scalar speed is minus the normal component of the velocity. -/
def f (y : M) (t : ℝ) : ℝ :=
  -gN (D.x (y,t)) (D.velocity (y,t)) (D.ν (y,t))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem velocity_sm (hq : q.2 ∈ Ioo 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (D.x p) (D.velocity p)) q :=
  ((D.hx_sm q hq).contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) q (dtField I q))
    (m := ∞) (by simp)).comp q (contMDiff_dtField I q)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem hf_sm (q : M × ℝ) (hq : q.2 ∈ Ioo 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => D.f p.1 p.2) q :=
  (nondeg_contMDiffAt_alongMap gN (D.hx_sm q hq) (D.velocity_sm hq) (D.hν_sm q hq)).neg

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
theorem speed_eq (hq : q.2 ∈ Ioo 0 D.T) {a : ℝ}
    (h : D.velocity q = (-D.σ * a) • D.ν q) : D.f q.1 q.2 = a := by
  change -gN (D.x q) (D.velocity q) (D.ν q) = _
  rw [h, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, D.hν_unit q hq]
  linear_combination a * D.hσ

/-- Speeds of the curvature flows in §1 are nonzero. -/
def RegularSpeed : Prop := ∀ y : M, ∀ t ∈ Ioo 0 D.T, D.f y t ≠ 0

def affineMetric (hne : D.RegularSpeed) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  sliceMetric (I := I) (fun q => (D.f q.1 q.2)⁻¹ • D.second q) t
    (fun y v w => congrArg ((D.f y t)⁻¹ * ·) (D.second_symm (p := (y,t)) ht v w))
    (fun y v hv => mul_ne_zero (inv_ne_zero (hne y t ht)) (D.second_pos (q := (y,t)) ht v hv).ne')
    (fun y _ _ hU hV => ((D.hf_sm (y,t) ht).inv₀ (hne y t ht)).mul
      (D.second_sm (q := (y,t)) ht hU hV))

def V (y : M) (t : ℝ) : TangentSpace I y :=
  open Classical in
  if ht : t ∈ Ioo 0 D.T then
    ((D.secondMetric t ht).isStrong.flatEquiv y).symm (mvfderiv I (fun z => D.f z t) y)
  else 0

omit [BoundarylessManifold I M] in
theorem V_gradient (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    D.second q (D.V q.1 q.2) v = mvfderiv I (fun z => D.f z q.2) q.1 v := by
  rw [V, dite_eq_left hq]
  exact DFunLike.congr_fun (((D.secondMetric q.2 hq).isStrong.flatEquiv q.1).apply_symm_apply
    (mvfderiv I (fun z => D.f z q.2) q.1)) v

omit [BoundarylessManifold I M] in
theorem V_smooth (hq : q.2 ∈ Ioo 0 D.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun r => TotalSpace.mk' E r.1 (D.V r.1 r.2)) q := by
  refine contMDiffAt_of_nondeg_pairing I (b := fun r u v => D.second r u v)
    (Z := fun r => D.V r.1 r.2) ((D.near hq).mono fun _ hr => D.second_symm hr)
    (Eventually.of_forall fun r v => ⟨fun u w => by rw [map_add, FunLike.coe_add, Pi.add_apply],
      fun c u => by rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]⟩)
    ((D.near hq).mono fun r hr u hu => by
      by_contra hn
      exact (D.second_pos hr u hn).ne' (hu u))
    (fun _ _ hU hV => D.second_sm hq hU hV) ?_
  intro W hW
  refine (smooth_spatial (D.hf_sm q hq) hW).congr_of_eventuallyEq ?_
  filter_upwards [D.near hq] with r hr
  rw [D.V_gradient hr]
  exact (mvfderiv_prod_liftField I ((D.hf_sm r hr).mdifferentiableAt (by simp)) (W r.1)).symm

/-- The tangential projection is obtained by raising the covector
`w ↦ gN(ξ, dx(w))` with the induced metric. -/
def projection (p : M × ℝ) : TangentSpace IN (D.x p) →L[ℝ] TangentSpace I p.1 :=
  open Classical in
  if hp : p.2 ∈ Ioo 0 D.T then
    ((D.inducedMetric p.2 hp).isStrong.flatEquiv p.1).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp ℝ (D.dx p)).comp (gN (D.x p)))
  else 0

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem projection_dx (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    D.projection q (D.dx q v) = v := by
  rw [projection, dite_eq_left hq]
  exact ((D.inducedMetric q.2 hq).isStrong.flatEquiv q.1).symm_apply_apply v

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem projection_ν (hq : q.2 ∈ Ioo 0 D.T) : D.projection q (D.ν q) = 0 := by
  rw [projection, dite_eq_left hq]
  have h : (gN (D.x q) (D.ν q)).comp (D.dx q) = 0 :=
    ContinuousLinearMap.ext fun v => D.hν_orth q hq v
  change ((D.inducedMetric q.2 hq).isStrong.flatEquiv q.1).symm
    ((gN (D.x q) (D.ν q)).comp (D.dx q)) = 0
  rw [h, map_zero]

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Tangential and normal parts of an ambient vector. -/
theorem decompose (hq : q.2 ∈ Ioo 0 D.T) (ξ : TangentSpace IN (D.x q)) :
    ξ = D.dx q (D.projection q ξ) + (D.σ * gN (D.x q) ξ (D.ν q)) • D.ν q := by
  let F : TangentSpace I q.1 × ℝ →ₗ[ℝ] TangentSpace IN (D.x q) :=
    (D.dx q).toLinearMap.coprod (LinearMap.id.smulRight (D.ν q))
  let G := fun a : TangentSpace IN (D.x q) =>
    (D.projection q a, D.σ * gN (D.x q) a (D.ν q))
  have hl : LeftInverse G F := by
    rintro ⟨v,r⟩
    change (D.projection q (D.dx q v + r • D.ν q),
      D.σ * gN (D.x q) (D.dx q v + r • D.ν q) (D.ν q)) = (v,r)
    have h : gN (D.x q) (D.ν q) (D.dx q v) = 0 := D.hν_orth q hq v
    rw [map_add, D.projection_dx hq, map_smul, D.projection_ν hq, smul_zero, add_zero,
      nondeg_symm gN (D.x q) _ (D.ν q), map_add, h, zero_add, map_smul, smul_eq_mul, D.hν_unit q hq,
      show D.σ * (r * D.σ) = r by rw [← mul_assoc, mul_comm D.σ, mul_assoc, ← sq, D.hσ, mul_one]]
  have he : Module.finrank ℝ (TangentSpace I q.1 × ℝ) =
      Module.finrank ℝ (TangentSpace IN (D.x q)) := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact D.codim.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hl.injective
  exact (hl.rightInverse_of_surjective hs ξ).symm

/-- All auxiliary geometric data used on interior slabs, from the hypersurface alone. -/
def toInterior (hne : D.RegularSpeed) : InteriorFamily I M gN where
  T := D.T
  hT := D.hT
  σ := D.σ
  hσ := D.hσ
  x := D.x
  hx_sm := D.hx_sm
  ν := D.ν
  hν_sm := D.hν_sm
  hν_unit := D.hν_unit
  hν_orth := D.hν_orth
  tanProj := D.projection
  htanProj_decomp := fun _ hq => D.decompose hq
  htanProj_dx := fun _ hq => D.projection_dx hq
  gMetric := D.inducedMetric
  hgMetric_eq := fun _ _ _ _ _ => rfl
  hg_pos := fun t ht y => D.spacelike (y,t) ht
  f := D.f
  hf_sm := D.hf_sm
  hf_ne := hne
  hh_pos := D.hh_pos
  gTildeMetric := D.affineMetric hne
  hgTilde_eq := fun _ _ _ _ _ => rfl
  V_field := D.V
  hV_sm := fun _ hq => D.V_smooth hq
  hV_grad := fun _ hq => D.V_gradient hq

/-- Weingarten operator with the sign convention of §2. -/
def W (p : M × ℝ) : Module.End ℝ (TangentSpace I p.1) :=
  ((D.projection p).comp (D.Dx D.ν p)).toLinearMap

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem first_W (hq : q.2 ∈ Ioo 0 D.T) (v w : TangentSpace I q.1) :
    D.first q (D.W q v) w = D.second q v w := by
  change D.first q (D.projection q (D.Dx D.ν q v)) w = _
  rw [projection, dite_eq_left hq]
  exact DFunLike.congr_fun (((D.inducedMetric q.2 hq).isStrong.flatEquiv q.1).apply_symm_apply
    ((gN (D.x q) (D.Dx D.ν q v)).comp (D.dx q))) w

omit [BoundarylessManifold I M] [T2Space N] in
theorem frame {n : ℕ} (hn : Module.finrank ℝ E = n) (hq : q.2 ∈ Ioo 0 D.T) :
    ∃ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧ (∀ i j, D.first q (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, D.W q (e i) = κ i • e i) := by
  have hs : ∀ u v, D.first q u v = D.first q v u :=
    fun u v => nondeg_symm gN (D.x q) (D.dx q u) (D.dx q v)
  refine principal_frame (V := E) hn (D.first q) (D.W q) hs (D.spacelike q hq) ?_ ?_
  · intro u v
    exact (D.first_W hq u v).trans <| (D.second_symm hq u v).trans <|
      (D.first_W hq v u).symm.trans (hs _ _)
  · intro u hu
    exact lt_of_lt_of_eq (D.second_pos hq u hu) (D.first_W hq u u).symm

/-- Mean curvature in the original parametrization. -/
def mean (y : M) (t : ℝ) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I y) (D.W (y,t))

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem mean_eq {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1))
    (κ : Fin n → ℝ) (hw : ∀ i, D.W q (e i) = κ i • e i) :
    D.mean q.1 q.2 = ∑ i, κ i := by
  change LinearMap.trace ℝ (TangentSpace I q.1) (D.W q) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hw]
  simp

omit [BoundarylessManifold I M] [T2Space N] in
theorem mean_pos {n : ℕ} (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n) (hq : q.2 ∈ Ioo 0 D.T) :
    0 < D.mean q.1 q.2 := by
  obtain ⟨e, κ, hk, _, hw⟩ := D.frame hn hq
  rw [D.mean_eq (q := q) e κ hw]
  exact Finset.sum_pos (fun i _ => hk i) ⟨⟨0,hd⟩, Finset.mem_univ _⟩

/-- The geometric normal velocity law (1.2) with prescribed scalar function `a`. -/
def FlowsBy (a : M → ℝ → ℝ) : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T → D.velocity q = (-D.σ * a q.1 q.2) • D.ν q

variable {D} {a : M → ℝ → ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
theorem FlowsBy.scalar (h : D.FlowsBy a) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    D.f y t = a y t :=
  D.speed_eq (q := (y,t)) ht (h _ ht)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] in
theorem FlowsBy.regular (h : D.FlowsBy a)
    (ha : ∀ y, ∀ t ∈ Ioo 0 D.T, a y t ≠ 0) : D.RegularSpeed := by
  intro y t ht
  rw [h.scalar y t ht]
  exact ha y t ht

omit [BoundarylessManifold I M] in
theorem FlowsBy.standard (h : D.FlowsBy a) (hne : D.RegularSpeed) :
    (D.toInterior hne).Standard := by
  intro q hq
  change D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q
  rw [h.scalar q.1 q.2 hq]
  exact h q hq

end Hypersurface
end HarnackFlows
