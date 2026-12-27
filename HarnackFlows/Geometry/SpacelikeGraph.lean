import HarnackFlows.Geometry.Slices
import HarnackFlows.Harnack.FlatModel
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion

/-!
# Complete spacelike hypersurfaces in Minkowski space

Projection to the spatial coordinates increases lengths. Hence a complete
connected spacelike hypersurface covers Euclidean space and is a graph.
This is used to lift an ambient symmetry acting on the images of the slices.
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
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (x : Hypersurface I M (FlatForm.minkowski V).metric) {t : ℝ} {q : M × ℝ}

open scoped InnerProductSpace

def space (t : ℝ) (y : M) : V := (x.x (y,t)).2

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
include x in
theorem dimension : Module.finrank ℝ E = Module.finrank ℝ V := by
  have hd : Module.finrank ℝ (ℝ × V) = Module.finrank ℝ E + 1 := x.codim
  rw [Module.finrank_prod, Module.finrank_self] at hd
  omega

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
theorem space_smooth (ht : t ∈ Ioo 0 x.T) : ContMDiff I 𝓘(ℝ,V) ∞ (x.space t) :=
  fun y => (ContinuousLinearMap.snd ℝ ℝ V).contDiff.contMDiff.contMDiffAt.comp y
    ((x.hx_sm (y,t) ht).comp y (contMDiffAt_id.prodMk contMDiffAt_const))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
theorem dspace (ht : t ∈ Ioo 0 x.T) (y : M) (u : TangentSpace I y) :
    (mfderiv I 𝓘(ℝ,V) (x.space t) y u : V) = (x.dx (y,t) u : ℝ × V).2 := by
  let c := fun z : M => (z,t)
  have hc : MDifferentiableAt I (I.prod 𝓘(ℝ)) c y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mfderiv I (I.prod 𝓘(ℝ)) c y u = (u,(0:ℝ)) := by
    have h₁ : MDifferentiableAt I I id y := mdifferentiableAt_id
    have h₂ : MDifferentiableAt I 𝓘(ℝ) (fun _ => t) y := mdifferentiableAt_const
    erw [mfderiv_prodMk h₁ h₂, mfderiv_id, mfderiv_const]
    rfl
  have hx := (x.hx_sm (y,t) ht).mdifferentiableAt (by simp)
  have h := (ContinuousLinearMap.snd ℝ ℝ V).mvfderiv_comp_apply (hx.comp y hc) u
  rw [mvfderiv_comp_apply y hx hc, hd] at h
  exact h

omit [T2Space M] [I.Boundaryless] in
theorem space_increases (ht : t ∈ Ioo 0 x.T) (y : M) (u : TangentSpace I y) :
    (x.riemannian t ht).inner y u u ≤ ‖(mfderiv I 𝓘(ℝ,V) (x.space t) y u : V)‖ ^ 2 := by
  let a : ℝ × V := x.dx (y,t) u
  change FlatForm.lorentzForm V a a ≤ _
  rw [← real_inner_self_eq_norm_sq]
  change -(a.1 * a.1) + ⟪a.2, a.2⟫_ℝ ≤ ⟪(mfderiv I 𝓘(ℝ,V) (x.space t) y u : V), _⟫_ℝ
  rw [x.dspace ht]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (mul_self_nonneg a.1))

omit [T2Space M] [I.Boundaryless] in
theorem space_injective_differential (ht : t ∈ Ioo 0 x.T) (y : M) :
    Injective (mfderiv I 𝓘(ℝ,V) (x.space t) y) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  by_contra hn
  have hp := lt_of_lt_of_le ((x.riemannian t ht).pos y v hn) (x.space_increases ht y v)
  rw [hv] at hp
  simp at hp

theorem space_cover (ht : t ∈ Ioo 0 x.T) (hc : x.CompleteAt t ht) :
    IsCoveringMap (x.space t) := by
  let g := x.riemannian t ht
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let _ : IsRiemannianManifold I (WithMetric g) := ⟨fun _ _ => rfl⟩
  let _ : CompleteSpace (WithMetric g) := hc
  let F : WithMetric g → V := x.space t ∘ WithMetric.ofWithMetric
  have hF : ContMDiff I 𝓘(ℝ,V) ∞ F :=
    (x.space_smooth ht).comp WithMetric.contMDiff_ofWithMetric
  have hloc : IsLocalDiffeomorph I 𝓘(ℝ,V) ∞ F := by
    intro y
    refine isLocalDiffeomorphAt_of_injective_mfderiv hF.contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) ?_ x.dimension
    unfold F
    rw [WithMetric.mfderiv_comp_ofWithMetric, WithMetric.mfderiv_ofWithMetric]
    exact x.space_injective_differential ht y.ofWithMetric
  rw [← IsCoveringMap.comp_homeomorph_iff (WithMetric.homeomorph g), WithMetric.coe_homeomorph]
  refine TauCeti.Manifold.isCoveringMap_of_norm_le_norm_mfderiv hloc ?_
  intro y v
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
  rw [WithMetric.mfderiv_comp_ofWithMetric]
  exact x.space_increases ht _ _

omit [FiniteDimensional ℝ V] in
/-- A connected covering of Euclidean space is one-to-one. -/
theorem covering_injective {P : Type*} [TopologicalSpace P] [T2Space P] [PreconnectedSpace P]
    {f : P → V} (h : IsCoveringMap f) : Injective f := by
  intro y z he
  obtain ⟨L, ⟨hL, hf⟩, _⟩ := h.existsUnique_continuousMap_lifts (ContinuousMap.id V) (f y) y rfl
  have hu : L ∘ f = id := h.eq_of_comp_eq (L.continuous.comp h.continuous) continuous_id
    (by rw [← Function.comp_assoc, hf]; rfl) y hL
  exact hL.symm.trans ((congrArg L he).trans (congrFun hu z))

theorem space_injective [PreconnectedSpace M] (ht : t ∈ Ioo 0 x.T)
    (hc : x.CompleteAt t ht) : Injective (x.space t) :=
  covering_injective (x.space_cover ht hc)

/-- The spatial projection with time retained as the last coordinate. -/
def graphMap (q : M × ℝ) : V × ℝ := ((x.x q).2, q.2)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
theorem graphMap_smooth (hq : q.2 ∈ Ioo 0 x.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) (𝓘(ℝ,V).prod 𝓘(ℝ)) ∞ x.graphMap q :=
  ((ContinuousLinearMap.snd ℝ ℝ V).contDiff.contMDiff.contMDiffAt.comp q
    (x.hx_sm q hq)).prodMk contMDiffAt_snd

omit [T2Space M] [I.Boundaryless] in
theorem graphMap_injective (hq : q.2 ∈ Ioo 0 x.T) :
    Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓘(ℝ,V).prod 𝓘(ℝ)) x.graphMap q) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨v,r⟩ h
  have hx := (x.hx_sm q hq).mdifferentiableAt (by simp)
  let L := ContinuousLinearMap.snd ℝ ℝ V
  have hs : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) (L ∘ x.x) q :=
    (L.contDiff.contMDiff.contMDiffAt.comp q (x.hx_sm q hq)).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd q := mdifferentiableAt_snd
  erw [mfderiv_prodMk hs ht, mfderiv_snd] at h
  have h₀ : r = 0 := congrArg Prod.snd h
  subst r
  have h₁ : mvfderiv (I.prod 𝓘(ℝ)) (L ∘ x.x) q (v,(0:ℝ)) = 0 := congrArg Prod.fst h
  erw [L.mvfderiv_comp_apply hx] at h₁
  have hv : mfderiv I 𝓘(ℝ,V) (x.space q.2) q.1 v = 0 := (x.dspace hq q.1 v).trans h₁
  have he := x.space_injective_differential hq q.1 (hv.trans (map_zero _).symm)
  subst v
  rfl

omit [T2Space M] in
theorem graphMap_local (hq : q.2 ∈ Ioo 0 x.T) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ)) (𝓘(ℝ,V).prod 𝓘(ℝ)) ∞ x.graphMap q := by
  have hs : IsOpen {z : M × ℝ | z.2 ∈ Ioo 0 x.T} := isOpen_Ioo.preimage continuous_snd
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (fun z hz => (x.graphMap_smooth (q := z) hz).contMDiffWithinAt) hs hq
    BoundarylessManifold.isInteriorPoint (by simp) (x.graphMap_injective hq)
    (by rw [Module.finrank_prod, Module.finrank_prod, x.dimension])

theorem graphMap_injOn [PreconnectedSpace M] (hc : x.Complete) :
    InjOn x.graphMap {q | q.2 ∈ Ioo 0 x.T} := by
  rintro ⟨y,t⟩ ht ⟨z,s⟩ _ he
  have heq : t = s := congrArg Prod.snd he
  subst s
  exact Prod.ext (x.space_injective ht (hc _ ht) (congrArg Prod.fst he)) rfl

/-- The spatial coordinates determine a smooth label even when the time varies. -/
theorem smooth_lift [PreconnectedSpace M] (hc : x.Complete) (hq : q.2 ∈ Ioo 0 x.T)
    {L : M × ℝ → M}
    (hs : ContMDiffAt (I.prod 𝓘(ℝ)) (𝓘(ℝ,V).prod 𝓘(ℝ)) ∞
      (fun r => x.graphMap (L r,r.2)) q) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ L q := by
  let G := fun r : M × ℝ => x.graphMap (L r,r.2)
  have h := x.graphMap_local (q := (L q,q.2)) hq
  have he : x.graphMap ∘ h.localInverse ∘ G =ᶠ[𝓝 q] G :=
    h.localInverse_eventuallyEq_right.comp_tendsto hs.continuousAt
  have hv := h.contMDiffAt_localInverse.comp q hs
  refine (contMDiffAt_fst.comp q hv).congr_of_eventuallyEq ?_
  filter_upwards [x.near hq, he] with r hr hrg
  have ht : (h.localInverse (G r)).2 = r.2 := congrArg (@Prod.snd V ℝ) hrg
  exact congrArg Prod.fst (x.graphMap_injOn hc (x₁ := (L r,r.2)) (x₂ := h.localInverse (G r))
    hr (show (h.localInverse (G r)).2 ∈ Ioo 0 x.T by rw [ht]; exact hr) hrg.symm)

end HarnackFlows.Hypersurface
