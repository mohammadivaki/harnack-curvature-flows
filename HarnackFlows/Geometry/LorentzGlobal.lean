import HarnackFlows.Geometry.LorentzFrame
import HarnackFlows.Geometry.LorentzGlue

/-!
# Parallel frames along a map from a simply connected space

Pairings of parallel sections are constant on connected open sets.
Nondegeneracy then shows that the changes of frame are locally constant
on overlaps. Gluing the frames gives a single bilinear form on the model
space, computed at any one point of the domain.
-/

open Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace HarnackFlows.Lorentz

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}

namespace Local

variable {p q x y : N} (A : Local g p) (B : Local g q)

private theorem pairing {V : Set N} (ho : IsOpen V) (hc : IsPreconnected V)
    (ha : V ⊆ A.U) (hb : V ⊆ B.U) (hy : y ∈ V) (hx : x ∈ V) (u v : EN × ℝ) :
    (fibre g y).B (A.P y u) (B.P y v) = (fibre g x).B (A.P x u) (B.P x v) := by
  obtain ⟨s, hs, he⟩ := A.section_eq u
  obtain ⟨t, ht, hf⟩ := B.section_eq v
  rw [he y (ha hy), hf y (hb hy), he x (ha hx), hf x (hb hx)]
  exact hs.pair ht ho hc ha hb hy hx

private theorem overlap (ha : x ∈ A.U) (hb : x ∈ B.U) :
    ∀ᶠ y in 𝓝 x, ∀ u v : EN × ℝ,
      (fibre g y).B (A.P y u) (B.P y v) = (fibre g x).B (A.P x u) (B.P x v) := by
  have := IN.locallyPathConnectedSpace_of_chartedSpace N
  obtain ⟨V,hV,ho,hx,hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace N) x (A.U ∩ B.U)
      ((A.open_U.inter B.open_U).mem_nhds ⟨ha,hb⟩)
  filter_upwards [ho.mem_nhds hx] with y hy
  exact A.pairing B ho hc.isPreconnected (hV.trans inter_subset_left)
    (hV.trans inter_subset_right) hy hx

/-- Two local parallel frames differ locally by a constant linear transformation. -/
theorem transition (ha : x ∈ A.U) (hb : x ∈ B.U) :
    ∀ᶠ y in 𝓝 x, (B.P y)⁻¹ * A.P y = (B.P x)⁻¹ * A.P x := by
  filter_upwards [A.overlap B ha hb, B.overlap B hb hb] with y hab hbb
  apply LinearEquiv.ext
  intro u
  change (B.P y).symm (A.P y u) = (B.P x).symm (A.P x u)
  apply (B.P y).symm_apply_eq.mpr
  apply sub_eq_zero.mp
  apply (fibre g y).nondeg
  intro w
  obtain ⟨v,rfl⟩ := (B.P y).surjective w
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hab, hbb, (B.P x).apply_symm_apply, sub_self]

end Local

private def frameForm (b : FlatForm (EN × ℝ)) (L : (EN × ℝ) ≃ₗ[ℝ] (EN × ℝ)) :
    FlatForm (EN × ℝ) where
  B := b.B.bilinearComp L.toContinuousLinearEquiv.toContinuousLinearMap
    L.toContinuousLinearEquiv.toContinuousLinearMap
  symm u v := b.symm (L u) (L v)
  nondeg u h := by
    apply L.injective
    rw [map_zero]
    apply b.nondeg
    intro w
    obtain ⟨v,rfl⟩ := L.surjective w
    exact h v

/-- A global parallel frame for the augmented tangent bundle pulled back along f. -/
theorem global_frame {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] {f : M → N} (hf : Continuous f) (C : ∀ p : N, Local g p) :
    ∃ b : FlatForm (EN × ℝ), Nonempty (Global g f b) := by
  let U := fun i : M => f ⁻¹' (C (f i)).U
  let P := fun i y : M => (C (f i)).P (f y)
  have ho : ∀ i, IsOpen (U i) := fun i => (C (f i)).open_U.preimage hf
  have hp : ∀ i, i ∈ U i := fun i => (C (f i)).center
  have hc : ∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, (P j y)⁻¹ * P i y = (P j x)⁻¹ * P i x := by
    intro i j x hi hj
    exact (hf.continuousAt (x := x)).eventually
      ((C (f i)).transition (C (f j)) (x := f x) hi hj)
  obtain ⟨T, hT⟩ := parallel_glue ho hp P hc
  obtain ⟨o⟩ : Nonempty M := inferInstance
  refine ⟨frameForm (fibre g (f o)) (T o), ⟨T, ?_, ?_⟩⟩
  · intro x u v
    let B := fun y => (fibre g (f y)).B (T y u) (T y v)
    have hB : IsLocallyConstant B := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
      intro z
      obtain ⟨a, ha⟩ := hT z
      let D := C (f z)
      have hd := (hf.continuousAt (x := z)).eventually (D.overlap D D.center D.center)
      filter_upwards [ha, hd] with y hy he
      unfold B
      rw [hy, ha.self_of_nhds]
      exact he (a u) (a v)
    exact hB.apply_eq_of_preconnectedSpace x o
  · intro x u
    obtain ⟨a, ha⟩ := hT x
    obtain ⟨s,hs,he⟩ := (C (f x)).section_eq (a u)
    refine ⟨(C (f x)).U, (C (f x)).open_U.mem_nhds (C (f x)).center, s, hs, ?_⟩
    filter_upwards [ha, (ho x).mem_nhds (hp x)] with y hy hmem
    rw [hy]
    exact he (f y) hmem

end HarnackFlows.Lorentz
