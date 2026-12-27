import HarnackFlows.Geometry.LabelFlow
import HarnackFlows.Geometry.Pullback
import HarnackFlows.Harnack.Paper

/-!
# From a given standard motion to (1.1)

The labels move by minus the gradient of f with respect to the second
fundamental form. The metric, the normal, the tangential projection and
the Weingarten operator all transform by the same diffeomorphism.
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
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : SpacelikeFamily I M gN)

/-- Standard velocity in (1.2). -/
def Standard : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 x.T → x.xdot q = (-x.σ * x.f q.1 q.2) • x.ν q

variable [x.CompleteLabels] (s : ℝ)

def backGraph (q : M × ℝ) : M × ℝ := (x.backLabels s q.2 q.1, q.2)

theorem backGraph_space (q : M × ℝ) (v : TangentSpace I q.1) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.backGraph s) q (v, (0 : ℝ)) =
      (x.dBackLabels s q.1 q.2 v, (0 : ℝ)) := by
  rw [x.dBackLabels_apply]
  have hι : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (y, q.2)) q.1
      ((ContinuousLinearMap.id ℝ (TangentSpace I q.1)).prod
        (0 : TangentSpace I q.1 →L[ℝ] TangentSpace 𝓘(ℝ) q.2)) :=
    (hasMFDerivAt_id (I := I) q.1).prodMk (hasMFDerivAt_const q.2 q.1)
  have hsp : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (x.backLabels s q.2 y,q.2)) q.1
      ((mfderiv I I (x.backLabels s q.2) q.1).prod
        (0 : TangentSpace I q.1 →L[ℝ] TangentSpace 𝓘(ℝ) q.2)) :=
    ((x.backLabels s q.2).mdifferentiable (by simp) q.1).hasMFDerivAt.prodMk
    (hasMFDerivAt_const q.2 q.1)
  have hc := HasMFDerivAt.comp (f := fun z : M => (z,q.2)) (g := x.backGraph s) q.1
    ((x.backGraph_smooth s q).mdifferentiableAt (by simp)).hasMFDerivAt hι
  exact congrArg (fun A => A v) (hc.mfderiv.symm.trans hsp.mfderiv)

theorem backGraph_time (q : M × ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.backGraph s) q (dtField I q) =
      (-x.V_field (x.backLabels s q.2 q.1) q.2, (1 : ℝ)) := by
  have hι := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) q.1 q.2).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ)) q.2)
  have ht := (x.backLabels_ode s q.1 q.2).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) q.2)
  have hc := HasMFDerivAt.comp (f := fun t => (q.1,t)) (g := x.backGraph s) q.2
    ((x.backGraph_smooth s q).mdifferentiableAt (by simp)).hasMFDerivAt hι
  refine (congrArg (fun A => A (1 : ℝ)) (hc.mfderiv.symm.trans ht.mfderiv)).trans ?_
  exact Prod.ext (one_smul ℝ _) rfl

theorem back_dx (q : M × ℝ) (v : TangentSpace I q.1) :
    mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.backGraph s) q (v, (0 : ℝ)) =
      x.dx (x.backGraph s q) (x.dBackLabels s q.1 q.2 v) := by
  have h : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.backGraph s) q :=
    (x.backGraph_smooth s q).mdifferentiableAt (by simp)
  erw [mfderiv_comp_apply q (x.hx_sm.mdifferentiable (by simp) _) h, x.backGraph_space s q v]
  rfl

theorem back_Dx (q : M × ℝ) (v : TangentSpace I q.1) :
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) (x.x ∘ x.backGraph s)
      (fun z => x.ν (x.backGraph s z)) q (v, (0 : ℝ)) =
      x.Dx x.ν (x.backGraph s q) (x.dBackLabels s q.1 q.2 v) := by
  have h : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.backGraph s) q :=
    (x.backGraph_smooth s q).mdifferentiableAt (by simp)
  have hν := mdifferentiableAt_sectionCoord x.x x.ν
    (x.hν_sm.mdifferentiable (by simp) (x.backGraph s q))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (x.x (x.backGraph s q)))
  erw [gN.leviCivitaConnection.alongMap_comp (f := x.x) (V := x.ν) (g := x.backGraph s) h
      (x.hx_sm.mdifferentiable (by simp) _) hν,
    ContinuousLinearMap.comp_apply, x.backGraph_space s q v]
  rfl

theorem back_velocity (hx : x.Standard) (q : M × ℝ) (hq : q.2 ∈ Ioo 0 x.T) :
    mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.backGraph s) q (dtField I q) =
      (-x.σ * x.f (x.backLabels s q.2 q.1) q.2) • (show TangentSpace IN ((x.x ∘ x.backGraph s) q) from x.ν (x.backGraph s q)) -
        mfderiv (I.prod 𝓘(ℝ)) IN (x.x ∘ x.backGraph s) q (x.backV s q.1 q.2, (0 : ℝ)) := by
  have hg : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.backGraph s) q :=
    (x.backGraph_smooth s q).mdifferentiableAt (by simp)
  erw [x.back_dx, x.dBackLabels_backV, mfderiv_comp_apply q (x.hx_sm.mdifferentiable (by simp) _) hg,
    x.backGraph_time s q]
  let r := x.backGraph s q
  let V := x.V_field r.1 r.2
  let w : TangentSpace (I.prod 𝓘(ℝ)) r := (V, (0 : ℝ))
  have he : ((-V, (1 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) r) =
      dtField I r - w := Prod.ext (zero_sub _).symm (sub_zero _).symm
  change mfderiv (I.prod 𝓘(ℝ)) IN x.x r (-V, (1 : ℝ)) = _
  rw [he, map_sub]
  exact congrArg (fun u => u - x.dx r V) (hx r hq)

/-- The full geometry in the new labels, including the inverse metric h/f. -/
def asNormal (hx : x.Standard) : NormalStaticFlow I M gN where
  T := x.T
  hT := x.hT
  σ := x.σ
  hσ := x.hσ
  x := x.x ∘ x.backGraph s
  hx_sm := x.hx_sm.comp (x.backGraph_smooth s)
  ν := fun q => x.ν (x.backGraph s q)
  hν_sm := x.hν_sm.comp (x.backGraph_smooth s)
  hν_unit := fun q hq => x.hν_unit _ hq
  hν_orth := by
    intro q hq v
    rw [x.back_dx]
    exact x.hν_orth (x.backGraph s q) hq _
  tanProj := fun q => (x.dBackLabels s q.1 q.2).symm.toContinuousLinearMap.comp
    (x.tanProj (x.backGraph s q))
  htanProj_decomp := by
    intro q hq ξ
    rw [x.back_dx]
    have ht := (x.dBackLabels s q.1 q.2).apply_symm_apply (x.tanProj (x.backGraph s q) ξ)
    refine (x.htanProj_decomp (x.backGraph s q) hq ξ).trans ?_
    exact congrArg (fun v => x.dx (x.backGraph s q) v +
      (x.σ * gN (x.x (x.backGraph s q)) ξ (x.ν (x.backGraph s q))) • x.ν (x.backGraph s q)) ht.symm
  htanProj_dx := by
    intro q hq v
    erw [x.back_dx, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have h := x.htanProj_dx (x.backGraph s q) hq (x.dBackLabels s q.1 q.2 v)
    exact (congrArg (x.dBackLabels s q.1 q.2).symm h).trans
      ((x.dBackLabels s q.1 q.2).symm_apply_apply v)
  gMetric := fun t ht => pullMetric (x.gMetric t ht) (x.backLabels s t)
  hgMetric_eq := by
    intro t ht y v w
    rw [pullMetric_apply, x.back_dx, x.back_dx, x.hgMetric_eq t ht,
      x.dBackLabels_apply, x.dBackLabels_apply]
    rfl
  hg_pos := by
    intro t ht y v hv
    rw [pullMetric_apply, ← x.dBackLabels_apply]
    exact x.hg_pos _ ht _ _ ((x.dBackLabels s y t).map_ne_zero_iff.mpr hv)
  f := fun y t => x.f (x.backLabels s t y) t
  hf_sm := x.hf_sm.comp (x.backGraph_smooth s)
  hf_ne := fun _ t ht => x.hf_ne _ t ht
  hh_pos := by
    intro q hq v hv
    rw [x.back_dx, x.back_Dx]
    exact x.hh_pos (x.backGraph s q) hq _ ((x.dBackLabels s q.1 q.2).map_ne_zero_iff.mpr hv)
  gTildeMetric := fun t ht => pullMetric (x.gTildeMetric t ht) (x.backLabels s t)
  hgTilde_eq := by
    intro t ht y v w
    rw [pullMetric_apply, x.back_dx, x.back_Dx, x.hgTilde_eq t ht,
      x.dBackLabels_apply, x.dBackLabels_apply]
    rfl
  V_field := x.backV s
  hV_sm := x.backV_smooth s
  hV_grad := by
    intro q hq v
    rw [x.back_dx, x.back_Dx, x.dBackLabels_backV]
    have hm : MDifferentiableAt I 𝓘(ℝ) (fun y => x.f y q.2) (x.backLabels s q.2 q.1) :=
      (x.hf_sm.comp (contMDiff_id.prodMk (contMDiff_const (c := q.2)))).mdifferentiable (by simp) _
    refine (x.hV_grad (x.backGraph s q) hq (x.dBackLabels s q.1 q.2 v)).trans ?_
    rw [x.dBackLabels_apply]
    exact (congrArg (fun L => L v) (mvfderiv_comp q.1 hm
      ((x.backLabels s q.2).mdifferentiable (by simp) q.1))).symm
  hflow := x.back_velocity s hx

/-- Under the change of labels the Weingarten operator is conjugated by the
spatial differential. -/
theorem shape_back (hx : x.Standard) (q : M × ℝ) (v : TangentSpace I q.1) :
    x.dBackLabels s q.1 q.2 ((x.asNormal s hx).W q v) =
      x.shape (x.backGraph s q) (x.dBackLabels s q.1 q.2 v) := by
  change x.dBackLabels s q.1 q.2 ((x.dBackLabels s q.1 q.2).symm
    (x.tanProj (x.backGraph s q) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ))
      (x.x ∘ x.backGraph s) (fun z => x.ν (x.backGraph s z)) q (v, (0 : ℝ))))) = _
  erw [ContinuousLinearEquiv.apply_symm_apply, x.back_Dx s q v]
  rfl

/-- Equation (1.3) at the labels of the original motion. -/
theorem speed_back (hx : x.Standard) (y : M) {t : ℝ} (ht : t ∈ Ioo 0 x.T) :
    let z := x.backLabels s t y
    deriv ((x.asNormal s hx).f y) t =
      deriv (x.f z) t - x.h (z,t) (x.V_field z t) (x.V_field z t) := by
  intro z
  have hd := (hasDerivAt_prod_curve I x.hf_sm (x.backLabels_ode s y t).mdifferentiableAt).deriv
  have hv : curveVelocity I (fun r => x.backLabels s r y) t = -x.V_field z t := by
    unfold curveVelocity curveVelocityWithin
    rw [mfderivWithin_univ, (x.backLabels_ode s y t).mfderiv]
    exact one_smul ℝ _
  refine hd.trans ?_
  rw [hv, map_neg, sub_eq_add_neg]
  exact congrArg (fun a => deriv (x.f z) t + -a) (x.hV_grad (z,t) ht (x.V_field z t)).symm

end HarnackFlows.SpacelikeFamily
