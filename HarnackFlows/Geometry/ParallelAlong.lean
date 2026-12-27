import HarnackFlows.Geometry.FlowCalculus
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local parallel translation for a semi-Riemannian metric

We solve the linear parallel transport equation in a fixed tangent
trivialization along a curve. This supplies parallel test fields through
arbitrary initial vectors in the proof of Assumption 2.13(iv).
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

namespace Transport

/-- Local ODE with a nonautonomous right hand side. -/
theorem local_solution {F : ℝ × E → E} {t : ℝ} {a : E}
    (hF : ContDiffAt ℝ 1 F (t,a)) :
    ∃ w : ℝ → E, w t = a ∧ ∀ᶠ r in 𝓝 t, HasDerivAt w (F (r,w r)) r := by
  let G : ℝ × E → ℝ × E := fun p => (1,F p)
  have hG : ContDiffAt ℝ 1 G (t,a) := contDiffAt_const.prodMk hF
  obtain ⟨u,ht,ε,hε,hu⟩ := hG.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have htε : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have h₁ : ∀ r ∈ Ioo (t - ε) (t + ε), HasDerivAt (fun x => (u x).1 - x) 0 r := by
    intro r hr
    have h : HasDerivAt (fun x => (u x).1) 1 r := (hu r hr).fst
    convert h.sub (hasDerivAt_id' r) using 1
    exact (sub_self _).symm
  refine ⟨fun r => (u r).2, congrArg Prod.snd ht, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds htε] with r hr
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun x => (u x).1 - x)
    (fun s hs => (h₁ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h₁ s hs).deriv) hr htε
  rw [ht, sub_self] at h
  have he : u r = (r,(u r).2) := Prod.ext (sub_eq_zero.mp h) rfl
  have h₂ := (hu r hr).snd
  change HasDerivAt (fun s => (u s).2) (F (u r)) r at h₂
  rw [he] at h₂
  exact h₂

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A local field specified by its components in a single tangent chart. -/
theorem chart_field {a : M} {γ : ℝ → M} {w : ℝ → E} {r : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ r) (hw : DifferentiableAt ℝ w r)
    (ha : γ r ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun x => TotalSpace.mk' E (γ x)
        ((trivializationAt E (TangentSpace I) a).symmL ℝ (γ x) (w x))) r := by
  let e := trivializationAt E (TangentSpace I) a
  have he := (e.contMDiffAt_symm (n := 1) (IB := I) (x := (γ r, w r))
    (e.mem_target.mpr ha)).mdifferentiableAt one_ne_zero
  have hh := he.comp r (hγ.prodMk (mdifferentiableAt_iff_differentiableAt.mpr hw))
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds ha)] with x hx
  change TotalSpace.mk' E (γ x) (e.symmL ℝ (γ x) (w x)) = e.toOpenPartialHomeomorph.symm (γ x, w x)
  rw [Trivialization.symmL_apply]
  exact e.mk_symm hx (w x)
  exact hx

/-- A parallel field through an arbitrary tangent vector on a short
interval about an interior parameter of the curve. -/
theorem exists_parallel (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t)
    (v : TangentSpace I (γ t)) :
    ∃ V : ∀ r, TangentSpace I (γ r), V t = v ∧
      ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun s => TotalSpace.mk' E (γ s) (V s)) r ∧
        g.leviCivitaConnection.alongMap 𝓘(ℝ) γ V r 1 = 0 := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have := nondegLCContMDiff g
  let cov := g.leviCivitaConnection
  let e := trivializationAt E (TangentSpace I) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  let hc := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap (e := e) (Module.finBasis ℝ E) hc
  let φ := extChartAt I (γ t) ∘ γ
  have hφ : ContDiffAt ℝ ∞ φ t := contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_extChartAt.comp t hγ)
  have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
  have hΓ : ContDiffAt ℝ ∞ (Γ ∘ γ) t := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_christoffelMap (e := e) (n := ∞) (Module.finBasis ℝ E) hc).contMDiffAt
      (e.open_baseSet.mem_nhds he)).comp t hγ)
  let a := e.continuousLinearMapAt ℝ (γ t) v
  let F : ℝ × E → E := fun p => -Γ (γ p.1) p.2 (deriv φ p.1)
  have hf : ContDiffAt ℝ 1 F (t,a) :=
    (((hΓ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (t,a) contDiffAt_fst).clm_apply
      contDiffAt_snd |>.clm_apply ((hφ.derivWithin (by simp)).comp (t,a) contDiffAt_fst)).neg
  obtain ⟨w, hw, hd⟩ := local_solution hf
  let V : ∀ r, TangentSpace I (γ r) := fun r => e.symmL ℝ (γ r) (w r)
  have hm : ∀ᶠ r in 𝓝 t, γ r ∈ e.baseSet :=
    hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  have hcV : sectionCoord ℝ (F := E) γ V (γ t) =ᶠ[𝓝 t] w := by
    filter_upwards [hm] with r hr
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_symmL hr (w r)
  refine ⟨V, ?_, ?_⟩
  · dsimp [V]
    rw [hw]
    exact e.symmL_continuousLinearMapAt he v
  have hγ' := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hγ.of_le (by simp))
  filter_upwards [hm, hd, hcV.eventuallyEq_nhds, hγ'] with r hr hdr hwr hγr
  have hV := chart_field (hγr.mdifferentiableAt one_ne_zero) hdr.differentiableAt hr
  refine ⟨hV, ?_⟩
  rw [cov.alongMap_apply_of_mem_baseSet (V := V) hV hr]
  erw [mvfderiv_apply_one_eq_deriv _ r, mvfderiv_apply_one_eq_deriv φ r]
  rw [hwr.deriv_eq, hdr.deriv, hwr.eq_of_nhds]
  exact (congrArg (e.symmL ℝ (γ r)) (neg_add_cancel _)).trans (map_zero _)

end Transport
end HarnackFlows
