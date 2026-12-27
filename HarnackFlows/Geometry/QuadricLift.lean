import HarnackFlows.Geometry.QuadricConnection
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic

/-!
# Lifting a normal field to the tangent bundle of the quadric

The derivative of a local retraction is a left inverse of the differential
of the embedding. This proves smoothness of a tangent field given in the
flat coordinates, without a choice of smoothly varying frames.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace Quadric

variable
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {τ : ℝ} {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric b τ g)

section
omit [T2Space N] [FiniteDimensional ℝ EN] [FiniteDimensional ℝ A]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem lift_smooth [IN.Boundaryless] {z : M → N} {p : M}
    (hz : ContMDiffAt I IN ∞ z p)
    {Y : ∀ q : M, TangentSpace IN (z q)}
    (hY : ContMDiffAt I 𝓘(ℝ,A) ∞ (fun q => mvfderiv IN Q.ι (z q) (Y q)) p) :
    ContMDiffAt I IN.tangent ∞ (fun q => TotalSpace.mk' EN (z q) (Y q)) p := by
  obtain ⟨V, hV, hp, r, hr, hri⟩ :=
    (Q.embedding.isImmersion.isImmersionAt (z p)).exists_contMDiffOn_retraction
      Q.embedding.isEmbedding
  let W := Q.ι ⁻¹' V
  have hw : IsOpen W := hV.preimage Q.smooth.continuous
  have hi : EqOn (r ∘ Q.ι) id W := fun x hx => hri x hx
  let L : M → TangentBundle IN N := fun q => TotalSpace.mk' EN (z q) (Y q)
  let F := tangentMap IN 𝓘(ℝ,A) Q.ι ∘ L
  have hf : ContMDiffAt I 𝓘(ℝ,A).tangent ∞ F p :=
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,A)) (n := ∞)) _).comp p
      (((Q.smooth (z p)).comp p hz).prodMk_space hY)
  have ht := ((hr.contMDiffAt (hV.mem_nhds hp)).contMDiffAt_tangentMap (X := F p)
    (m := ∞) (by simp)).comp p hf
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [hz.continuousAt.preimage_mem_nhds (hw.mem_nhds hp)] with q hq
  have hqr := (hr.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
  change L q = tangentMap 𝓘(ℝ,A) IN r (tangentMap IN 𝓘(ℝ,A) Q.ι (L q))
  rw [← tangentMap_comp_at _ hqr (Q.smooth.mdifferentiable (by simp) _)]
  have he := tangentMapWithin_congr (I := IN) (I' := IN) (s := W)
    (f := r ∘ Q.ι) (f₁ := id) (fun x hx => hi hx) (L q) hq
  have hm : W ∈ 𝓝 (L q).proj := hw.mem_nhds hq
  simp only [tangentMapWithin, mfderivWithin_of_mem_nhds hm, mfderiv_id,
    ContinuousLinearMap.id_apply, id_eq] at he
  exact he.symm

/-- An orthogonal vector in the flat space is a tangent vector of the level. -/
def lift (z : N) (u : A) : TangentSpace IN z :=
  open Classical in
  if h : b.B u (Q.ι z) = 0 then ((Q.tangent z u).mpr h).choose else 0

theorem lift_eq (z : N) {u : A} (h : b.B u (Q.ι z) = 0) :
    mvfderiv IN Q.ι z (Q.lift z u) = u := by
  rw [lift, dite_eq_left h]
  exact ((Q.tangent z u).mpr h).choose_spec

end

end Quadric

/-- Orthogonal decomposition at a spacelike hypersurface of arbitrary
signature. The first projection of the inverse frame is the tangential
projection. -/
theorem exists_tanProj {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hd : Module.finrank ℝ V = Module.finrank ℝ U + 1)
    (L : U →ₗ[ℝ] V) (hL : Injective L) (ν : V) (α : V →ₗ[ℝ] ℝ)
    (ho : ∀ u, α (L u) = 0) (hn : α ν = 1) :
    ∃ proj : V →ₗ[ℝ] U, (∀ v, v = L (proj v) + α v • ν) ∧ ∀ u, proj (L u) = u := by
  let F : U × ℝ →ₗ[ℝ] V := L.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ν)
  have hf (u : U) (t : ℝ) : F (u,t) = L u + t • ν := rfl
  have ha (u : U) (t : ℝ) : α (F (u,t)) = t := by
    rw [hf, map_add, ho, map_smul, hn, smul_eq_mul, mul_one, zero_add]
  have hi : Injective F := by
    rintro ⟨u,t⟩ ⟨w,s⟩ he
    have h := congrArg α he
    rw [ha, ha] at h
    subst s
    rw [hf, hf] at he
    exact Prod.ext (hL (add_right_cancel he)) rfl
  have he : Module.finrank ℝ (U × ℝ) = Module.finrank ℝ V := by simp [Module.finrank_prod, hd]
  let e := LinearEquiv.ofBijective F
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  refine ⟨(LinearMap.fst ℝ U ℝ).comp e.symm.toLinearMap, ?_, ?_⟩
  · intro v
    obtain ⟨⟨u,t⟩, rfl⟩ := e.surjective v
    change F (u,t) = L (e.symm (e (u,t))).1 + α (F (u,t)) • ν
    rw [e.symm_apply_apply, ha, hf]
  · intro u
    have hh : L u = e (u,0) := by change _ = F _; rw [hf, zero_smul, add_zero]
    change (e.symm (L u)).1 = _
    rw [hh, e.symm_apply_apply]

end HarnackFlows

