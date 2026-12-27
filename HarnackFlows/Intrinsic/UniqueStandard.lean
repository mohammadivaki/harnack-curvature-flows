import HarnackFlows.Intrinsic.UniqueLabels
import HarnackFlows.Harnack.Deck
import HarnackFlows.Harnack.Mean
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Comparing the given immersion in the original parametrization

We put a co-compact solution of (1.2) into fixed normal coordinates.
Integrating the new tangential field recovers the original labels.
By the comparison of support functions, the original immersions and
their induced metrics agree on the cover.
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

variable {z : M} {t : ℝ} {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {w : SpacelikeFamily I M b.metric}

structure StandardCover (w : SpacelikeFamily I M b.metric)
    (Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)) : Prop where
  velocity : w.Standard
  sign : w.σ = -1
  speed : ∀ z, ∀ t ∈ Ioo 0 w.T, w.f z t = LinearMap.det (w.shapeEnd (z,t))
  deck : ∀ P ∈ Γ, w.PreservesFlowData P

namespace StandardCover

variable (hw : StandardCover w Γ)

include hw in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem compact (dx : CoverData x Γ D) : w.CompactRepresentatives D := by
  refine ⟨dx.compact, fun z => ?_⟩
  obtain ⟨u,hu,P,hP,rfl⟩ := dx.cover z
  exact ⟨u,hu,P,rfl,hw.deck P hP⟩

variable [w.CompleteLabels]

theorem gauss (hd : Module.finrank ℝ E = 3) : Gauss (w.asNormal 0 hw.velocity) := by
  refine ⟨hd,hw.sign,fun z t ht => ?_⟩
  let L := w.asNormal 0 hw.velocity
  let W := shape L (z,t)
  let e := w.dBackLabels 0 z t
  have he : e.toLinearEquiv.conj W = w.shapeEnd (w.backLabels 0 t z,t) := by
    ext v
    change e (L.W (z,t) (e.symm v)) = w.shape (w.backGraph 0 (z,t)) v
    exact (w.shape_back 0 hw.velocity (z,t) (e.symm v)).trans
      (congrArg (w.shape (w.backGraph 0 (z,t))) (e.apply_symm_apply v))
  exact (hw.speed (w.backLabels 0 t z) t ht).trans
    ((congrArg LinearMap.det he.symm).trans (LinearMap.det_conj W e.toLinearEquiv))

theorem equivariant {P : M ≃ₘ^∞⟮I, I⟯ M} (hP : P ∈ Γ) (t : ℝ) (z : M) :
    mfderiv I I P z ((w.asNormal 0 hw.velocity).labelField t z) =
      (w.asNormal 0 hw.velocity).labelField t (P z) := by
  let φ := w.backLabels 0 t
  have hc : φ ∘ P = P ∘ φ := funext ((hw.deck P hP).backLabels 0 t)
  have he : mfderiv I I (P ∘ φ) z (w.backV 0 z t) = w.V_field ((P ∘ φ) z) t := by
    rw [mfderiv_comp_apply _ (P.mdifferentiable (by simp) _)
      (φ.mdifferentiable (by simp) _)]
    change mfderiv I I P (φ z) (w.dBackLabels 0 z t (w.backV 0 z t)) = _
    rw [w.dBackLabels_backV]
    exact (hw.deck P hP).field t (φ z)
  rw [← hc] at he
  rw [mfderiv_comp_apply _ (φ.mdifferentiable (by simp) _)
    (P.mdifferentiable (by simp) _)] at he
  apply (w.dBackLabels 0 (P z) t).injective
  exact he.trans (w.dBackLabels_backV 0 (P z) t).symm

theorem cover (dx : CoverData x Γ D) : CoverData (w.asNormal 0 hw.velocity) Γ D :=
  ⟨dx.compact,dx.cover,fun P hp => (hw.deck P hp).asNormal 0 hw.velocity,
   fun _ hp t _ z => hw.equivariant hp t z⟩

theorem back_zero {γ : ℝ → M} {s : ℝ} (hγ : HasMFDerivAt 𝓘(ℝ) I γ s
    ((1 : ℝ →L[ℝ] ℝ).smulRight (w.backV 0 (γ s) s))) :
    mfderiv 𝓘(ℝ) I (fun t => w.backLabels 0 t (γ t)) s = 0 := by
  let a := (γ s,s)
  let F : M × ℝ → M := fun p => w.backLabels 0 p.2 p.1
  let Q : ℝ → M × ℝ := fun t => (γ t,t)
  have hc : HasMFDerivAt 𝓘(ℝ) J Q s
      (((1 : ℝ →L[ℝ] ℝ).smulRight (w.backV 0 (γ s) s)).prod
        (ContinuousLinearMap.id ℝ ℝ)) := hγ.prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) s)
  have ht : MDifferentiableAt J J (w.backGraph 0) a :=
    (w.backGraph_smooth 0 a).mdifferentiableAt (by simp)
  have hp := ((hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ)) (w.backGraph 0 a)).comp
    a ht.hasMFDerivAt).mfderiv
  have he : (mfderiv 𝓘(ℝ) J Q s 1) = dtField I a +
      (show TangentSpace J a from (w.backV 0 (γ s) s,(0:ℝ))) := by
    rw [hc.mfderiv]
    exact Prod.ext ((one_smul ℝ _).trans (zero_add _).symm) (add_zero _).symm
  have hd : MDifferentiableAt J I F a := (w.backLabels_smooth 0 a).mdifferentiableAt (by simp)
  have hv : mfderiv 𝓘(ℝ) I (F ∘ Q) s 1 = 0 := by
    rw [mfderiv_comp_apply (f := Q) s hd hc.mdifferentiableAt,he,map_add]
    change mfderiv J I (Prod.fst ∘ w.backGraph 0) a (dtField I a) +
      mfderiv J I (Prod.fst ∘ w.backGraph 0) a (w.backV 0 (γ s) s,(0:ℝ)) = _
    erw [hp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      w.backGraph_time, w.backGraph_space]
    change -w.V_field (w.backLabels 0 s (γ s)) s +
      w.dBackLabels 0 (γ s) s (w.backV 0 (γ s) s) = _
    rw [w.dBackLabels_backV,neg_add_cancel]
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  change mfderiv 𝓘(ℝ) I (F ∘ Q) s r = 0
  exact (congrArg (mfderiv 𝓘(ℝ) I (F ∘ Q) s)
      (show r = r • (1:ℝ) from (mul_one r).symm)).trans
    ((map_smul _ _ _).trans (by erw [hv,smul_zero]))

theorem labels_inverse (hd : Module.finrank ℝ E = 3) (dx : CoverData x Γ D)
    (ht : t ∈ Ioo 0 w.T) (z : M) :
    w.backLabels 0 t (((hw.gauss hd).labels (hw.cover dx)).Φ t z) = z := by
  let L := (hw.gauss hd).labels (hw.cover dx)
  let γ := fun r => L.Φ r z
  let F := fun r => w.backLabels 0 r (γ r)
  have hc : ContMDiff 𝓘(ℝ) I ∞ γ :=
    contMDiff_fst.comp (((hw.cover dx).graph_smooth (fl := (hw.gauss hd).data)).comp
      (contMDiff_const.prodMk contMDiff_id))
  have hf : ContMDiff 𝓘(ℝ) I ∞ F :=
    (w.backLabels_smooth 0).comp (hc.prodMk contMDiff_id)
  have he : EqOn F (fun _ => F t) (Ioo 0 w.T) := by
    intro s hs
    refine (hf.mdifferentiable (by simp)).mdifferentiableOn.apply_eq_of_mfderiv_eq_zero
      isOpen_Ioo isPreconnected_Ioo ?_ hs ht
    intro u hu
    exact back_zero (w := w) (γ := γ) (L.velocity z u hu)
  have hh : F 0 = F t := he.closure hf.continuous continuous_const
    (by rw [closure_Ioo w.hT.ne]; exact left_mem_Icc.mpr w.hT.le)
  have hz : γ 0 = z := (hw.cover dx).initial (fl := (hw.gauss hd).data) z
  exact hh.symm.trans ((w.backLabels_initial 0 _).trans hz)

include hw
omit [w.CompleteLabels] in
theorem identification (gx : Gauss x) (dx : CoverData x Γ D)
    (h₀ : ∀ z, x.x (z,0) = w.x (z,0)) (hν : ∀ z, (x.ν (z,0) : A) = (w.ν (z,0) : A))
    (hx : t ∈ Ioo 0 x.T) (ht : t ∈ Ioo 0 w.T) :
    (fun z => (gx.labels dx).immersion (z,t)) = fun z => w.x (z,t) := by
  let : w.CompleteLabels := (hw.compact dx).completeLabels
  let y := w.asNormal 0 hw.velocity
  have ha : position x 0 = position y 0 := by
    funext z
    change x.x (z,0) = w.x (w.backLabels 0 0 z,0)
    rw [w.backLabels_initial,h₀]
  have hb : normal x 0 = normal y 0 := by
    funext z
    let N := fun q => (w.ν q : A)
    exact (hν z).trans (congrArg (fun u => N (u,0)) (w.backLabels_initial 0 z).symm)
  rw [immersion_eq gx (hw.gauss gx.dim) dx (hw.cover dx) ha hb hx ht]
  funext z
  exact congrArg (fun u => w.x (u,t)) (hw.labels_inverse gx.dim dx ht z)

omit [w.CompleteLabels] in
theorem metric_identification (gx : Gauss x) (dx : CoverData x Γ D)
    (h₀ : ∀ z, x.x (z,0) = w.x (z,0)) (hν : ∀ z, (x.ν (z,0) : A) = (w.ν (z,0) : A))
    (hx : t ∈ Ioo 0 x.T) (ht : t ∈ Ioo 0 w.T) (u v : TangentSpace I z) :
    (gx.labels dx).metric (z,t) u v = w.gMetric t ht z u v := by
  rw [metric_slice,hw.identification gx dx h₀ hν hx ht,w.hgMetric_eq]
  have he (r : TangentSpace I z) :
      mvfderiv I (fun a => w.x (a,t)) z r = (w.dx (z,t) r : A) :=
    ((w.hx_sm (z,t)).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
      (v := (r,(0:ℝ))) rfl |>.symm
  exact congrArg₂ (fun a c : A => b.B a c) (he u) (he v)
end StandardCover

end HarnackFlows.CrossCurvature.Uniqueness
