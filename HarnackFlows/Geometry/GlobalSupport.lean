import HarnackFlows.Geometry.ConvexSlice
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Global strict support and the Gauss embedding in §4

Fix a point x. Deleting the fibre over −X(x) leaves the parameter
manifold connected. The preceding continuation argument shows that
the positive part of any linear height containing x is connected.
The tangent height has a strict local maximum at x. A small tilt
therefore rules out any other nonnegative value, except possibly over
the antipode. Applying the same argument at a nearby point excludes
the antipode as well.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

omit [FiniteDimensional ℝ A] in
theorem discrete_fibre (a : A) : IsDiscrete {y : M | D.X y = a} := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro x hx
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (D.strict_local_support x))
  refine ⟨U,ho,Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨hy, hy'⟩
    by_contra hn
    have hh := hU hy hn
    have he : D.X y = D.X x := (show D.X y = a from hy').trans (show D.X x = a from hx).symm
    change b.B (D.Z x) (D.X y) < 0 at hh
    rw [he, D.orthogonal] at hh
    exact lt_irrefl _ hh
  · rintro rfl
    exact ⟨hxU,hx⟩

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ A] [IsManifold 𝓘(ℝ,E) 2 M] in
theorem directions {x y : M} (h : D.X y ≠ -D.X x) :
    (Height.directions D.X x y).Nonempty :=
  b.common_positive (by rw [D.position,D.hσ]) (by rw [D.position, D.position]) h

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ A] [IsManifold 𝓘(ℝ,E) 2 M] in
theorem not_self_antipodal (x : M) : D.X x ≠ -D.X x := by
  intro h
  have he := congrArg (b.B (D.X x)) h
  rw [map_neg, D.position] at he
  have hs : D.σ = 0 := by linarith
  have ht := D.hσ
  rw [hs] at ht
  norm_num at ht

variable [CompactSpace M] [ConnectedSpace M]

theorem component (hd : 1 < Module.rank ℝ E) {x y : M} (h : D.X y ≠ -D.X x)
    (u : A →L[ℝ] ℝ) (hu : u ∈ Height.directions D.X x y) :
    y ∈ connectedComponentIn (Height.pos (u ∘ D.X)) x := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have hc : IsClosed {z : M | D.X z = -D.X x} := isClosed_eq D.hX.continuous continuous_const
  have hs := isPreconnected_compl_of_isDiscrete_of_one_lt_rank hd hc (D.discrete_fibre _)
  exact Height.all_components D.hX.continuous (D.heights hd) hs
    (fun _ hz => D.directions hz) (D.not_self_antipodal x) h hu

theorem support_off_antipode (hd : 1 < Module.rank ℝ E) {x y : M} (hy : y ≠ x)
    (h : D.X y ≠ -D.X x) : b.B (D.Z x) (D.X y) < 0 :=
  Height.support_of_components D.hX.continuous hy (D.directions h)
    (D.component hd h) _ (D.orthogonal x) (D.strict_local_support x)

theorem no_antipodes (hd : 1 < Module.rank ℝ E) (x y : M) : D.X y ≠ -D.X x := by
  intro h
  obtain ⟨V,_,hs,hc⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton hd x
    (eventually_nhdsWithin_iff.mp (D.strict_local_support x))
  obtain ⟨z,hz,hz'⟩ := hc.nonempty
  have hh : b.B (D.Z x) (D.X z) < 0 := hs hz hz'
  have hxz : D.X x ≠ -D.X z := by
    intro he
    rw [show D.X z = -D.X x by rw [he, neg_neg], map_neg, D.orthogonal, neg_zero] at hh
    exact lt_irrefl _ hh
  have hyz : D.X y ≠ -D.X z := by
    intro he
    rw [neg_injective (h.symm.trans he) |>.symm, D.orthogonal] at hh
    exact lt_irrefl _ hh
  have hn : y ≠ z := fun he => hxz (by rw [← he,h, neg_neg])
  have ha := D.support_off_antipode hd (show x ≠ z from Ne.symm hz') hxz
  have hb := D.support_off_antipode hd hn hyz
  rw [h, map_neg] at hb
  linarith

/-- Global strict support for each of the three quadrics. -/
theorem strict_support (hd : 2 ≤ Module.finrank ℝ E) {x y : M} (hy : y ≠ x) :
    b.B (D.X y) (D.Z x) < 0 := by
  have hr : 1 < Module.rank ℝ E := by
    exact_mod_cast Module.lt_rank_of_lt_finrank (show 1 < Module.finrank ℝ E from hd)
  rw [b.symm]
  exact D.support_off_antipode hr hy (D.no_antipodes hr x y)

theorem X_injective (hd : 2 ≤ Module.finrank ℝ E) : Injective D.X := by
  intro x y he
  by_contra hn
  have h := D.strict_support hd hn
  rw [he, b.symm, D.orthogonal] at h
  exact lt_irrefl _ h

theorem Z_injective (hd : 2 ≤ Module.finrank ℝ E) : Injective D.Z := by
  intro x y he
  by_contra hn
  have h := D.strict_support hd hn
  rw [← he, b.symm, D.orthogonal] at h
  exact lt_irrefl _ h

/-- Global closed embedding of the polar, with the regularity of Z. -/
theorem gauss_embedding (hd : 2 ≤ Module.finrank ℝ E) {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ,E) k M] (hk : 1 ≤ k) (hz : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) k D.Z) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,A) k D.Z ∧ IsClosedEmbedding D.Z := by
  have hi := hz.continuous.isClosedEmbedding (D.Z_injective hd)
  exact ⟨⟨hz.isImmersion_of_injective_mfderiv hk D.dZ_injective, hi.isEmbedding⟩, hi⟩

end ConvexSlice
end HarnackFlows

