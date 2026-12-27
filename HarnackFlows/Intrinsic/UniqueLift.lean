import HarnackFlows.Intrinsic.UniqueSpeed
import HarnackFlows.Intrinsic.IntrinsicShape

/-!
# Lifting the hypotheses of §6 to a cover

The pullback metric is smooth at interior times. To test smoothness
against global vector fields, we push the test fields through a local
inverse and multiply by a cutoff. The cross curvature equation and
local isometric immersions lift through the projection.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}

namespace DeckProjection

variable (p : DeckProjection Γ IB pr) (a : Metric IB B) (ha : 0 < a.T)

include p in
omit [FiniteDimensional ℝ E] [T2Space M] in
theorem push_test {X : ∀ z : M, TangentSpace I z} (hX : CMDiff ∞ (T% X)) (z : M) :
    ∃ Y : ∀ y : B, TangentSpace IB y, CMDiff ∞ (T% Y) ∧
      ∀ᶠ u in 𝓝 z, Y (pr u) = mfderiv I IB pr u (X u) := by
  classical
  let s := (p.smooth z).localInverse
  let F : M → TangentBundle IB B := fun u => ⟨pr u,mfderiv I IB pr u (X u)⟩
  have hf : ContMDiff I IB.tangent ∞ F := fun u =>
    ((p.smooth.contMDiff u).contMDiffAt_tangentMap (m := ∞)
      (X := TotalSpace.mk' E u (X u)) (by simp)).comp u (hX u)
  let Y : ∀ y : B, TangentSpace IB y := fun y =>
    mfderiv I IB pr (s y) (X (s y))
  have hY : ContMDiffOn IB IB.tangent ∞ (T% Y) s.source := by
    refine (hf.comp_contMDiffOn (p.smooth z).contMDiffOn_localInverse).congr ?_
    intro y hy
    have he : pr (s y) = y := (p.smooth z).localInverse_right_inv hy
    change TotalSpace.mk' EB y (Y y) = TotalSpace.mk' EB (pr (s y)) (mfderiv I IB pr (s y) (X (s y)))
    exact TotalSpace.ext he.symm HEq.rfl
  obtain ⟨ρ,hρ,hρ'⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := IB) (n := ∞) (s.open_source.mem_nhds (p.smooth z).localInverse_mem_source)
  refine ⟨(ρ : B → ℝ) • Y,ρ.contMDiff.contMDiffOn.smul_section_of_tsupport
    s.open_source hρ hY,?_⟩
  filter_upwards [(p.smooth z).localInverse_eventuallyEq_left,
    (p.smooth.contMDiff z).continuousAt.eventually hρ'] with u hu hρu
  change s (pr u) = u at hu
  change ρ (pr u) • Y (pr u) = _
  rw [hρu,one_smul]
  exact congrArg (fun q => (show EB from mfderiv I IB pr q (X q))) hu

/-- The pullback family. Outside the open interval take the metric at
the midpoint. -/
def lift : Metric I M where
  T := a.T
  g := fun t => if ht : t ∈ Ioo 0 a.T then p.liftMetric (a.g t) (a.pos t ht)
    else p.liftMetric (a.g (a.T/2)) (a.pos _ ⟨half_pos ha,half_lt_self ha⟩)
  pos := by
    intro t ht z v hv
    rw [dite_eq_left ht]
    exact a.pos t ht _ (mfderiv I IB pr z v)
      (fun he => hv ((p.smooth.isInvertible_mfderiv (by simp) z).injective
        (he.trans (map_zero _).symm)))
  smooth := by
    intro X Y hX hY z t ht
    obtain ⟨X',hx',he⟩ := p.push_test hX z
    obtain ⟨Y',hy',hf⟩ := p.push_test hY z
    let F : M × ℝ → B × ℝ := fun q => (pr q.1,q.2)
    have hF : ContMDiffAt (I.prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ)) ∞ F (z,t) :=
      ((p.smooth.contMDiff z).comp (z,t) contMDiffAt_fst).prodMk contMDiffAt_snd
    refine ((a.smooth X' Y' hx' hy' (pr z) t ht).comp (z,t) hF).congr_of_eventuallyEq ?_
    have h₁ := (show ContinuousAt (Prod.fst : M × ℝ → M) (z,t) from
      continuous_fst.continuousAt).eventually (he.and hf)
    have h₂ : ∀ᶠ q : M × ℝ in 𝓝 (z,t), q.2 ∈ Ioo 0 a.T :=
      continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem ht)
    filter_upwards [h₁,h₂] with q hq hq'
    simp only [dite_eq_left hq', Function.comp_apply, F, hq.1, hq.2]
    rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem lift_apply (ht : t ∈ Ioo 0 a.T) (z : M) (u v : TangentSpace I z) :
    (p.lift a ha).g t z u v = a.g t (pr z) (mfderiv I IB pr z u) (mfderiv I IB pr z v) := by
  simp only [lift,dite_eq_left ht]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem lift_isometry (ht : t ∈ Ioo 0 a.T) : ((p.lift a ha).g t).IsLocalIsometry (a.g t) pr :=
  ⟨p.smooth.contMDiff, p.smooth.isInvertible_mfderiv (by simp),
    fun z u v => (p.lift_apply a ha ht z u v).symm⟩

set_option maxHeartbeats 600000 in
theorem lift_xcf (hf : IsCrossCurvatureFlow a.g a.T) :
    IsCrossCurvatureFlow (p.lift a ha).g (p.lift a ha).T := by
  let G := (p.lift a ha).g
  let f (z : M) := ((p.smooth z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hmap (z : M) (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)) (i : Fin 3) :
      e.map (f z) i = mfderiv I IB pr z (e i) := rfl
  have ho {t : ℝ} (ht : t ∈ Ioo 0 a.T) {z : M} {e : Module.Basis (Fin 3) ℝ (TangentSpace I z)}
      (he : IsOrthonormal (G t) e) : IsOrthonormal (a.g t) (e.map (f z)) :=
    by
      intro i j
      rw [hmap,hmap,← p.lift_apply a ha ht]
      exact he i j
  constructor
  · intro t ht z e he
    rw [nondegRm_localIsometry (p.lift_isometry a ha ht)]
    rw [← hmap, ← hmap]
    exact hf.negative t ht (pr z) (e.map (f z)) (ho ht (z := z) (e := e) he)
  · intro t ht z e he i j
    have hh := Uniqueness.einstein_projected (p.lift_isometry a ha ht)
      e (e.map (f z)) (fun _ => rfl)
    rw [← hh, ← hf.equation t ht (pr z) (e.map (f z)) (ho ht (z := z) (e := e) he), hmap, hmap]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 a.T from ht)] with r hr
    exact p.lift_apply a ha hr z (e i) (e j)

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {η : Minkowski L}

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ L] in
theorem lift_embeddable (hi : LocallyEmbeddable a η) :
    LocallyEmbeddable (p.lift a ha) η := by
  intro t ht z
  obtain ⟨d,hz⟩ := hi t ht (pr z)
  refine ⟨⟨pr ⁻¹' d.U, d.open_U.preimage p.smooth.contMDiff.continuous, d.x ∘ pr,
    fun u hu => (d.smooth (pr u) hu).comp u (p.smooth.contMDiff u),?_⟩,hz⟩
  intro u hu v w
  have hf := (d.smooth (pr u) hu).mdifferentiableAt (by simp)
  have hg := (p.smooth u).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_apply u hf hg, mvfderiv_comp_apply u hf hg,
    d.isometry (pr u) hu, p.lift_apply a ha ht]

end DeckProjection

end HarnackFlows.CrossCurvature
