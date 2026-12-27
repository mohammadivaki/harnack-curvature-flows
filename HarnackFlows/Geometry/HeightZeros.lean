import HarnackFlows.Geometry.HeightComponents
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningChart
import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# Local positive sets at a zero of a height

A regular zero admits coordinates in which the height is linear. At
a critical zero the strict second derivative test suffices. Punctured
neighbourhoods are connected in dimension at least two.
-/

open Filter Function Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Height

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℝ} {x : M}

omit [ChartedSpace E M] in
private theorem halfBall_closure {ℓ : E →L[ℝ] ℝ} {r : ℝ} {a z : E}
    (ha : a ∈ ball (0:E) r) (ha' : 0 < ℓ a) (hz : z ∈ ball (0:E) r) (hz' : 0 ≤ ℓ z) :
    z ∈ closure (ball (0:E) r ∩ {v | 0 < ℓ v}) := by
  apply closure_mono _ (segment_subset_closure_openSegment (left_mem_segment ℝ z a))
  intro y hy
  refine ⟨(convex_ball (0:E) r).openSegment_subset hz ha hy, ?_⟩
  obtain ⟨u,v,hu,hv,_,rfl⟩ := hy
  change 0 < ℓ (u • z + v • a)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hz') (mul_pos hv ha')

private theorem regular_zero [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) 2 M] (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 f)
    (hx : f x = 0) (hr : mvfderiv 𝓘(ℝ,E) f x ≠ 0) (hcl : x ∈ closure (pos f)) :
    ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ pos f) ∧ V ∩ nonneg f ⊆ closure (V ∩ pos f) := by
  have hreg : IsRegularPoint 𝓘(ℝ,E) 𝓘(ℝ) f x := by
    have hh : (mvfderiv 𝓘(ℝ,E) f x).toLinearMap ≠ 0 :=
      fun h => hr (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
    have hs : Surjective (mvfderiv 𝓘(ℝ,E) f x) := LinearMap.surjective_of_ne_zero (N := ℝ) hh
    exact hs
  obtain ⟨e,he,_,he0,ℓ,_,hl⟩ := hreg.exists_partialDiffeomorph_normalForm
    (by norm_num) isOpen_univ hf.contMDiffOn (mem_univ _)
  have ht : (0:E) ∈ e.target := he0 ▸ e.toPartialEquiv.map_source he
  obtain ⟨r, hr', hb⟩ := Metric.isOpen_iff.mp e.open_target 0 ht
  let V := e.source ∩ e ⁻¹' ball (0:E) r
  let S := ball (0:E) r ∩ {v | 0 < ℓ v}
  have hm : V ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds he)
    ((e.continuousAt he).preimage_mem_nhds (he0.symm ▸ ball_mem_nhds (0:E) hr'))
  have hv (y : M) (hy : y ∈ V) : f y = ℓ (e y) := by
    have h := hl (e y) (hb hy.2)
    rw [hx, add_zero, show e.symm (e y) = y from e.toPartialEquiv.left_inv hy.1] at h
    exact h
  have hi : e.symm '' S = V ∩ pos f := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz,hz'⟩, rfl⟩
      have h := hb hz
      have hV : e.symm z ∈ V := ⟨e.toPartialEquiv.map_target h, by
        change e (e.symm z) ∈ ball (0:E) r
        rwa [show e (e.symm z) = z from e.toPartialEquiv.right_inv h]⟩
      refine ⟨hV, ?_⟩
      change 0 < f (e.symm z)
      rwa [hl _ h, hx, add_zero]
    · rintro ⟨hy, hy'⟩
      refine ⟨e y, ⟨hy.2, ?_⟩, e.toPartialEquiv.left_inv hy.1⟩
      change 0 < ℓ (e y)
      rw [← hv y hy]
      exact hy'
  have hc : Convex ℝ S :=
    (convex_ball (0:E) r).inter (convex_halfSpace_gt ℓ.toLinearMap.isLinear 0)
  refine ⟨V,hm, ?_, ?_⟩
  · rw [← hi]
    exact hc.isPreconnected.image _ (e.symm.contMDiffOn.continuousOn.mono
      fun _ h => hb h.1)
  · rintro y ⟨hy,hy'⟩
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hcl _ hm
    have hzp : 0 < ℓ (e z) := (show 0 < f z from hz').trans_eq (hv z hz)
    have hyp : 0 ≤ ℓ (e y) := (show 0 ≤ f y from hy').trans_eq (hv y hy)
    have hc' : e y ∈ closure S := halfBall_closure hz.2 hzp hy.2 hyp
    have hh := (e.symm.continuousAt (hb hy.2)).continuousWithinAt.mem_closure_image hc'
    rwa [hi, show e.symm (e y) = y from e.toPartialEquiv.left_inv hy.1] at hh

/-- A zero which is regular or a strict local extremum has the local
property used in the continuation of the positive components. -/
theorem regularSide [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) 2 M]
    (hd : 1 < Module.rank ℝ E) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 f)
    (hc : ∀ x, f x = 0 → mvfderiv 𝓘(ℝ,E) f x = 0 →
      (∀ᶠ y in 𝓝[≠] x, 0 < f y) ∨ ∀ᶠ y in 𝓝[≠] x, f y < 0) :
    RegularSide f := by
  intro x hx hcl
  by_cases h : mvfderiv 𝓘(ℝ,E) f x = 0
  · rcases hc x hx h with hmin | hmax
    · obtain ⟨V,hV,hs,hc'⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton hd x
        (eventually_nhdsWithin_iff.mp hmin)
      have he : V ∩ pos f = V \ {x} := by
        ext y
        constructor
        · rintro ⟨hy,hy'⟩
          refine ⟨hy,?_⟩
          rintro rfl
          exact (show 0 < f y from hy').ne hx.symm
        · rintro ⟨hy,hy'⟩
          exact ⟨hy, hs hy hy'⟩
      refine ⟨V,hV, he.symm ▸ hc'.isPreconnected, ?_⟩
      rintro y ⟨hy,_⟩
      by_cases hh : y = x
      · subst y
        refine mem_closure_iff_nhds.mpr fun W hW => ?_
        obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem hW hV)
        exact ⟨z,hz.1,hz.2,hz'⟩
      · rw [he]
        exact subset_closure ⟨hy,hh⟩
    · obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hcl _ (eventually_nhdsWithin_iff.mp hmax)
      obtain hn : y ≠ x := fun he => (show 0 < f y from hy').ne (he.symm ▸ hx.symm)
      exact False.elim ((not_lt_of_ge (show 0 < f y from hy').le) (hy hn))
  · exact regular_zero hf hx h hcl

end HarnackFlows.Height

