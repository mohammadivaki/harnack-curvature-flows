import HarnackFlows.Geometry.SpacelikeGraph
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Symmetries of a spacelike motion

A symmetry of the images of all the slices lifts to one diffeomorphism
of the label manifold. To see the time independence, differentiate the
lifted identity and use the fact that both velocities are normal.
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

/-- An ambient isometry carrying each hypersurface into itself. -/
structure ImageSymmetry (B : ℝ × V → ℝ × V) : Prop where
  isometry : (FlatForm.minkowski V).metric.IsLocalIsometry (FlatForm.minkowski V).metric B
  preserves : ∀ t ∈ Ioo 0 x.T, ∀ y, ∃ z, x.x (z,t) = B (x.x (y,t))

/-- The label of the transformed point. Outside the open time interval we
may use any label. -/
def label (B : ℝ × V → ℝ × V) (q : M × ℝ) : M :=
  open Classical in
  if h : ∃ z, x.x (z,q.2) = B (x.x q) then h.choose else q.1

def relabel (B : ℝ × V → ℝ × V) (q : M × ℝ) : M × ℝ := (x.label B q, q.2)

namespace ImageSymmetry

variable {x} {B : ℝ × V → ℝ × V} (h : x.ImageSymmetry B)
include h

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
theorem point (hq : q.2 ∈ Ioo 0 x.T) : x.x (x.relabel B q) = B (x.x q) := by
  have he : ∃ z, x.x (z,q.2) = B (x.x q) := h.preserves _ hq q.1
  unfold relabel label
  rw [dite_eq_left he]
  exact he.choose_spec

variable [PreconnectedSpace M] (hc : x.Complete)
include hc

theorem smooth (hq : q.2 ∈ Ioo 0 x.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ (x.label B) q := by
  apply x.smooth_lift hc hq
  have hs := (h.isometry.contMDiff (x.x q)).comp q (x.hx_sm q hq)
  have h₂ : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ Prod.snd q := contMDiffAt_snd
  have he := ((ContinuousLinearMap.snd ℝ ℝ V).contDiff.contMDiff.contMDiffAt.comp q
    hs).prodMk h₂
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [x.near hq] with r hr
  change ((x.x (x.relabel B r)).2, r.2) = ((B (x.x r)).2, r.2)
  rw [h.point hr]

theorem relabel_sm (hq : q.2 ∈ Ioo 0 x.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (x.relabel B) q :=
  (h.smooth hc hq).prodMk contMDiffAt_snd

theorem differential (hq : q.2 ∈ Ioo 0 x.T) (v : TangentSpace (I.prod 𝓘(ℝ)) q) :
    mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x (x.relabel B q)
        (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.relabel B) q v) =
      mfderiv 𝓘(ℝ,ℝ × V) 𝓘(ℝ,ℝ × V) B (x.x q)
        (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x q v) := by
  have he : x.x ∘ x.relabel B =ᶠ[𝓝 q] B ∘ x.x := (x.near hq).mono fun _ hr => h.point hr
  have hd := congrArg (fun L => L v) (he.mfderiv_eq (I := I.prod 𝓘(ℝ)) (I' := 𝓘(ℝ,ℝ × V)))
  erw [mfderiv_comp_apply _ ((x.hx_sm (x.relabel B q) hq).mdifferentiableAt (by simp))
    ((h.relabel_sm hc hq).mdifferentiableAt (by simp)),
    mfderiv_comp_apply _ (h.isometry.contMDiff.mdifferentiable (by simp) _)
    ((x.hx_sm q hq).mdifferentiableAt (by simp))] at hd
  exact hd

/-- The transformation preserves the full pullback form on space-time. -/
theorem metric (hq : q.2 ∈ Ioo 0 x.T) (v w : TangentSpace (I.prod 𝓘(ℝ)) q) :
    let d := mfderiv (I.prod 𝓘(ℝ)) I (x.label B) q
    let J := mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x
    (FlatForm.minkowski V).metric (x.x (x.relabel B q))
        (J (x.relabel B q) (d v, v.2)) (J (x.relabel B q) (d w, w.2)) =
      (FlatForm.minkowski V).metric (x.x q) (J q v) (J q w) := by
  let d := mfderiv (I.prod 𝓘(ℝ)) I (x.label B) q
  have hd (u : TangentSpace (I.prod 𝓘(ℝ)) q) :
      mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (x.relabel B) q u = (d u, u.2) := by
    have h₂ : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd q := mdifferentiableAt_snd
    erw [mfderiv_prodMk ((h.smooth hc hq).mdifferentiableAt (by simp)) h₂, mfderiv_snd]
    rfl
  dsimp only
  erw [← hd v, ← hd w, h.differential hc hq, h.differential hc hq, h.point hq,
    h.isometry.apply_mfderiv]

theorem spatial_surjective (hq : q.2 ∈ Ioo 0 x.T) :
    Surjective (fun v : TangentSpace I q.1 => mfderiv (I.prod 𝓘(ℝ)) I (x.label B) q (v,(0:ℝ))) := by
  let L : TangentSpace I q.1 →ₗ[ℝ] TangentSpace I (x.label B q) :=
    (mfderiv (I.prod 𝓘(ℝ)) I (x.label B) q).toLinearMap.comp (LinearMap.inl ℝ _ ℝ)
  have he : Module.finrank ℝ (TangentSpace I q.1) = Module.finrank ℝ (TangentSpace I (x.label B q)) :=
    rfl
  change Surjective L
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  by_contra hn
  have h₁ := h.metric hc hq (v,(0:ℝ)) (v,(0:ℝ))
  change x.first (x.relabel B q) (L v) (L v) = x.first q v v at h₁
  erw [hv, map_zero] at h₁
  exact (x.spacelike q hq v hn).ne' h₁.symm

variable {a : M → ℝ → ℝ} (hf : x.FlowsBy a)
include hf

omit h hc [PreconnectedSpace M] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless] in
private theorem normal_orthogonal (hq : q.2 ∈ Ioo 0 x.T) (v : TangentSpace I q.1) :
    (FlatForm.minkowski V).metric (x.x q) (x.velocity q) (x.dx q v) = 0 := by
  have ho : (FlatForm.minkowski V).metric (x.x q) (x.ν q) (x.dx q v) = 0 := x.hν_orth q hq v
  rw [hf q hq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ho, mul_zero]

omit h hc [PreconnectedSpace M] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless] in
private theorem mixed (hq : q.2 ∈ Ioo 0 x.T) (w v : TangentSpace I q.1) :
    (FlatForm.minkowski V).metric (x.x q)
      (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x q (w,(1:ℝ))) (x.dx q v) =
      x.first q w v := by
  have he : mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x q (w,(1:ℝ)) =
      x.dx q w + x.velocity q := by
    have H := map_add (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x q) (w,(0:ℝ)) (dtField I q)
    have Ha : (w,(0:ℝ)) + ((0,(1:ℝ)) : TangentSpace I q.1 × ℝ) = (w,(1:ℝ)) :=
      Prod.ext (add_zero w) (zero_add (1:ℝ))
    exact (congrArg (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ,ℝ × V) x.x q) Ha.symm).trans H
  rw [he, map_add, FunLike.coe_add, Pi.add_apply, normal_orthogonal hf hq v, add_zero]
  rfl

/-- Under a purely normal velocity the lift has zero time derivative. -/
theorem time_zero (hq : q.2 ∈ Ioo 0 x.T) :
    mfderiv (I.prod 𝓘(ℝ)) I (x.label B) q (dtField I q) = 0 := by
  let d := mfderiv (I.prod 𝓘(ℝ)) I (x.label B) q
  let w := d (dtField I q)
  let r := x.relabel B q
  obtain ⟨v,hv⟩ := h.spatial_surjective hc hq w
  have hm := h.metric hc hq (dtField I q) (v,(0:ℝ))
  have hz : x.first r w (d (v,(0:ℝ))) = 0 :=
    (mixed hf (q := r) hq w _).symm.trans (hm.trans (normal_orthogonal hf hq v))
  have he : x.first r w w = 0 := (congrArg (x.first r w) hv.symm).trans hz
  by_contra hne
  exact (x.spacelike r hq w hne).ne' he

theorem fixed (y : M) {s t : ℝ} (hs : s ∈ Ioo 0 x.T) (ht : t ∈ Ioo 0 x.T) :
    x.label B (y,s) = x.label B (y,t) := by
  let c := fun r : ℝ => (y,r)
  have hc' : MDifferentiable 𝓘(ℝ) (I.prod 𝓘(ℝ)) c :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have hd : MDifferentiableOn 𝓘(ℝ) I (x.label B ∘ c) (Ioo 0 x.T) :=
    fun r hr => (((h.smooth hc (q := (y,r)) hr).mdifferentiableAt (by simp)).comp
      r (hc' r)).mdifferentiableWithinAt
  refine hd.apply_eq_of_mfderiv_eq_zero isOpen_Ioo isPreconnected_Ioo ?_ hs ht
  intro r hr
  have h₁ : MDifferentiableAt 𝓘(ℝ) I (fun _ => y) r := mdifferentiableAt_const
  have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id r := mdifferentiableAt_id
  have hd₁ : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) c r 1 = dtField I (y,r) := by
    erw [mfderiv_prodMk h₁ h₂, mfderiv_const, mfderiv_id]
    rfl
  have hz : mfderiv 𝓘(ℝ) I (x.label B ∘ c) r 1 = 0 := by
    rw [mfderiv_comp_apply r ((h.smooth hc (q := c r) hr).mdifferentiableAt (by simp)) (hc' r), hd₁]
    exact h.time_zero hc hf hr
  apply ContinuousLinearMap.ext
  intro (u : ℝ)
  have hh := congrArg (fun z => u • z) hz
  erw [← map_smul, smul_eq_mul, mul_one, smul_zero] at hh
  exact hh

omit hf in
theorem inverse {C : ℝ × V → ℝ × V} (hC : x.ImageSymmetry C) (hi : LeftInverse C B)
    (ht : t ∈ Ioo 0 x.T) :
    LeftInverse (fun z => x.label C (z,t)) (fun y => x.label B (y,t)) := by
  intro y
  have H := hC.point (q := x.relabel B (y,t)) ht
  rw [h.point (q := (y,t)) ht, hi] at H
  exact x.space_injective ht (hc _ ht) (congrArg Prod.snd H)

omit hf in
theorem slice_smooth (ht : t ∈ Ioo 0 x.T) :
    ContMDiff I I ∞ (fun y => x.label B (y,t)) :=
  fun y => (h.smooth hc (q := (y,t)) ht).comp y (contMDiffAt_id.prodMk contMDiffAt_const)

omit hf in
def lift (h : x.ImageSymmetry B) (hc : x.Complete) {C : ℝ × V → ℝ × V} (hC : x.ImageSymmetry C) (hi : LeftInverse C B) (hj : LeftInverse B C)
    (ht : t ∈ Ioo 0 x.T) : M ≃ₘ^∞⟮I, I⟯ M where
  toFun y := x.label B (y,t)
  invFun z := x.label C (z,t)
  left_inv := h.inverse hc hC hi ht
  right_inv := hC.inverse hc h hj ht
  contMDiff_toFun := h.slice_smooth hc ht
  contMDiff_invFun := hC.slice_smooth hc ht

theorem lift_moves {C : ℝ × V → ℝ × V} (hC : x.ImageSymmetry C) (hi : LeftInverse C B)
    (hj : LeftInverse B C) (ht : t ∈ Ioo 0 x.T) :
    ∀ s ∈ Ioo 0 x.T, ∀ y, x.x (h.lift hc hC hi hj ht y,s) = B (x.x (y,s)) := by
  intro s hs y
  change x.x (x.label B (y,t),s) = _
  rw [h.fixed hc hf y ht hs]
  exact h.point (q := (y,s)) hs

end ImageSymmetry
end HarnackFlows.Hypersurface
