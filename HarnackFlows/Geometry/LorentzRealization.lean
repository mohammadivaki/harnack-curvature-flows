import HarnackFlows.Geometry.LorentzFrame

/-!
# Realization of a spacelike slice from a parallel frame

In the augmented bundle the position is represented by $(0,1)$ and the
normal by $(ν,0)$. Pairing with local parallel sections computes their
differentials in the fixed ambient vector space.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

open Lorentz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {b : FlatForm (EN × ℝ)} (D : Hypersurface I M gN) {t : ℝ}
  (G : Global gN (fun y => D.x (y,t)) b)

namespace Lorentz.Global

section
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private theorem smooth_of_pairings {X : M → EN × ℝ}
    (h : ∀ x u, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => b.B (X y) u) x) :
    ContMDiff I 𝓘(ℝ,EN × ℝ) ∞ X := by
  have hi : Injective b.B.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    exact b.nondeg v fun w => DFunLike.congr_fun hv w
  obtain ⟨L,hL⟩ := b.B.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have he : L.toContinuousLinearMap ∘ (b.B ∘ X) = X :=
    funext fun y => DFunLike.congr_fun hL (X y)
  have hc : ContMDiff I 𝓘(ℝ,(EN × ℝ) →L[ℝ] ℝ) ∞ (b.B ∘ X) :=
    fun x => contMDiffAt_clm_apply.mpr (h x)
  exact he ▸ L.toContinuousLinearMap.contDiff.contMDiff.comp hc

omit [FiniteDimensional ℝ EN] in
private theorem derivative_of_pairings {X : M → EN × ℝ}
    (hX : ContMDiff I 𝓘(ℝ,EN × ℝ) ∞ X) (x : M) (v : TangentSpace I x) (w : EN × ℝ)
    (h : ∀ u, mvfderiv I (fun y => b.B (X y) u) x v = b.B w u) :
    mvfderiv I X x v = w := by
  apply sub_eq_zero.mp
  apply b.nondeg
  intro u
  have he := b.deriv_pair (hX.mdifferentiable (by simp) x)
    (mdifferentiableAt_const (c := u)) v
  rw [h u,mvfderiv_const] at he
  simp only [map_sub,FunLike.coe_sub,Pi.sub_apply]
  simpa only [FunLike.coe_zero,Pi.zero_apply,map_zero,add_zero] using
    sub_eq_zero.mpr he.symm

private def position (y : M) : EN × ℝ := (G.P y).symm (0,1)
private def normal (y : M) : EN × ℝ := (G.P y).symm (D.ν (y,t),0)

private theorem pair_position (y : M) (u : EN × ℝ) :
    b.B (G.position D y) u = (G.P y u).2 := by
  rw [← G.metric,position,LinearEquiv.apply_symm_apply]
  change gN (D.x (y,t)) 0 (G.P y u).1 + 1 * (G.P y u).2 = _
  simp; rfl

private theorem pair_normal (y : M) (u : EN × ℝ) :
    b.B (G.normal D y) u = gN (D.x (y,t)) (D.ν (y,t)) (G.P y u).1 := by
  rw [← G.metric,normal,LinearEquiv.apply_symm_apply]
  change gN (D.x (y,t)) (D.ν (y,t)) (G.P y u).1 + 0 * (G.P y u).2 = _
  simp

private theorem sm_position (ht : t ∈ Ioo 0 D.T) :
    ContMDiff I 𝓘(ℝ,EN × ℝ) ∞ (G.position D) := by
  refine smooth_of_pairings (b := b) ?_
  intro x u
  obtain ⟨U,_,s,hs,he⟩ := G.local_section x u
  refine ((hs.scalar.comp (D.slice_smooth ht)) x).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  rw [G.pair_position D,hy]
  rfl

end

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem sm_normal (ht : t ∈ Ioo 0 D.T) :
    ContMDiff I 𝓘(ℝ,EN × ℝ) ∞ (G.normal D) := by
  refine smooth_of_pairings (b := b) ?_
  intro x u
  obtain ⟨U,_,s,hs,he⟩ := G.local_section x u
  have hx := D.hx_sm (x,t) ht
  have hv := (hs.smooth _).comp (x,t) hx
  have hm := nondeg_contMDiffAt_alongMap gN hx (D.hν_sm (x,t) ht) hv
  refine (hm.comp x (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  rw [G.pair_normal D,hy]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem dposition (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    mvfderiv I (G.position D) x v = (G.P x).symm (D.dx (x,t) v,0) := by
  apply derivative_of_pairings (b := b) (G.sm_position D ht)
  intro u
  obtain ⟨U,hU,s,hs,he⟩ := G.local_section x u
  have hpair : (fun y => b.B (G.position D y) u) =ᶠ[𝓝 x]
      num s ∘ (fun y => D.x (y,t)) := by
    filter_upwards [he] with y hy
    rw [G.pair_position D,hy]
    rfl
  rw [hpair.mvfderiv_eq, mvfderiv_comp_apply x (hs.scalar.mdifferentiable (by simp) _)
    ((D.slice_smooth ht).mdifferentiable (by simp) x), hs.dif _ (mem_of_mem_nhds hU),
    D.slice_derivative ht,← G.metric,LinearEquiv.apply_symm_apply,he.self_of_nhds]
  change _ = gN (D.x (x,t)) (D.dx (x,t) v) (vec s (D.x (x,t))) + 0 * num s (D.x (x,t))
  rw [zero_mul,add_zero]

private theorem dnormal (ht : t ∈ Ioo 0 D.T) (x : M) (v : TangentSpace I x) :
    mvfderiv I (G.normal D) x v =
      (G.P x).symm (D.dx (x,t) (D.W (x,t) v),0) := by
  apply derivative_of_pairings (b := b) (G.sm_normal D ht)
  intro u
  obtain ⟨U,hU,s,hs,he⟩ := G.local_section x u
  let Y := fun q : M × ℝ => vec (IN := IN) s (D.x q)
  have hpair : (fun y => b.B (G.normal D y) u) =ᶠ[𝓝 x]
      fun y => gN (D.x (y,t)) (D.ν (y,t)) (Y (y,t)) := by
    filter_upwards [he] with y hy
    rw [G.pair_normal D,hy]
    rfl
  have hx := (D.hx_sm (x,t) ht).mdifferentiableAt (by simp)
  have hn := (D.hν_sm (x,t) ht).mdifferentiableAt (by simp)
  have hv := hs.smooth.mdifferentiable (by simp) (D.x (x,t))
  have hy : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (D.x q) (Y q)) (x,t) := hv.comp (x,t) hx
  have hd := nondeg_mvfderiv_alongMap gN hx hn hy (v,(0:ℝ))
  rw [mvfderiv_prod_liftField I (nondeg_mdifferentiableAt_alongMap gN hx hn hy) v] at hd
  unfold Y at hd
  rw [gN.leviCivitaConnection.alongMap_pullback D.x hx hv] at hd
  change _ = gN (D.x (x,t)) (D.Dx D.ν (x,t) v) (vec s (D.x (x,t))) +
    gN (D.x (x,t)) (D.ν (x,t)) (gN.leviCivitaConnection (vec s)
      (D.x (x,t)) (D.dx (x,t) v)) at hd
  have horth : gN (D.x (x,t)) (D.ν (x,t)) (D.dx (x,t) v) = 0 := D.hν_orth (x,t) ht v
  rw [hs.cov _ (mem_of_mem_nhds hU),map_smul,horth,smul_zero,add_zero] at hd
  rw [hpair.mvfderiv_eq,← G.metric,LinearEquiv.apply_symm_apply,he.self_of_nhds,
    ← D.derivative_eq_W (q := (x,t)) ht v]
  change _ = gN (D.x (x,t)) (D.Dx D.ν (x,t) v) (vec s (D.x (x,t))) + 0 * num s (D.x (x,t))
  rw [zero_mul,add_zero]
  exact hd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem symm_pair (x : M) (u v : EN × ℝ) :
    b.B ((G.P x).symm u) ((G.P x).symm v) =
      gN (D.x (x,t)) u.1 v.1 + u.2 * v.2 := by
  rw [← G.metric, LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

end Lorentz.Global

/-- A parallel frame along a slice realizes that slice in the de Sitter
quadric of the fixed bilinear form. -/
def Hypersurface.deSitterLift_of_global (ht : t ∈ Ioo 0 D.T) (hσ : D.σ = -1)
    (G : Global gN (fun y => D.x (y,t)) b) : D.DeSitterLift b t where
  dim := by rw [Module.finrank_prod,Module.finrank_self,D.codim]
  X := G.position D
  Z := G.normal D
  smX := G.sm_position D ht
  smZ := G.sm_normal D ht
  unit x := by
    rw [G.pair_position D,Lorentz.Global.position,LinearEquiv.apply_symm_apply]
  timelike x := by
    rw [G.pair_normal D,Lorentz.Global.normal,LinearEquiv.apply_symm_apply]
    exact (D.hν_unit (x,t) ht).trans hσ
  orthogonal x := by
    rw [b.symm,G.pair_position D,Lorentz.Global.normal,LinearEquiv.apply_symm_apply]
  tangent x v := by
    rw [b.symm,G.pair_position D,G.dposition D ht,LinearEquiv.apply_symm_apply]
  normal x v := by
    rw [b.symm,G.pair_normal D,G.dposition D ht,LinearEquiv.apply_symm_apply]
    exact D.hν_orth (x,t) ht v
  metric x v w := by
    rw [G.dposition D ht,G.dposition D ht,G.symm_pair D]
    simp only [mul_zero,add_zero]
    rfl
  weingarten x v := by rw [G.dnormal D ht,G.dposition D ht]

end HarnackFlows
