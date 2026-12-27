import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth lifts of lines

A continuous lift agrees locally with the composition of the line and a smooth
inverse chart. On a closed segment, the inverse charts at the endpoints extend
the lift to both sides while preserving the equation of the line.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace HarnackFlows.Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set M} {z : M → V} {γ : ℝ → M} {v : V} {a : ℝ}

private theorem inverse_branch (hU : IsOpen U)
    (hz : ∀ x ∈ U, IsLocalDiffeomorphAt I 𝓘(ℝ,V) ∞ z x)
    {S : Set ℝ} (hc : ContinuousOn γ S) (hm : MapsTo γ S U)
    (he : ∀ t ∈ S, z (γ t) = t • v) (t : ℝ) (ht : t ∈ S) :
    ∃ f : ℝ → M, ContMDiffAt 𝓘(ℝ) I ∞ f t ∧
      (∀ᶠ s in 𝓝 t, f s ∈ U ∧ z (f s) = s • v) ∧
      (∀ᶠ s in 𝓝 t, s ∈ S → γ s = f s) := by
  let e := hz (γ t) (hm ht)
  let c : ℝ → V := fun s => s • v
  have hline : ContDiff ℝ ∞ c := contDiff_id.smul contDiff_const
  have ht' : z (γ t) = c t := he t ht
  have hInv := e.contMDiffAt_localInverse
  rw [ht'] at hInv
  have hsm := hInv.comp t (hline.contMDiff t)
  have heq : e.localInverse (c t) = γ t := by
    rw [← ht']
    exact e.localInverse_left_inv e.localInverse_mem_target
  refine ⟨e.localInverse ∘ c, hsm, ?_, ?_⟩
  · have hin : (e.localInverse ∘ c) t ∈ U := by
      rw [comp_apply, heq]
      exact hm ht
    have hsrc : c t ∈ e.localInverse.source := ht' ▸ e.localInverse_mem_source
    filter_upwards [hsm.continuousAt.preimage_mem_nhds (hU.mem_nhds hin),
      hline.continuous.continuousAt.preimage_mem_nhds
        (e.localInverse.open_source.mem_nhds hsrc)] with s hs hcs
    exact ⟨hs, e.localInverse_right_inv hcs⟩
  · refine eventually_nhdsWithin_iff.mp ?_
    filter_upwards [self_mem_nhdsWithin, (hc t ht).preimage_mem_nhdsWithin
      (e.localInverse.open_target.mem_nhds e.localInverse_mem_target)] with s hs hγ
    change γ s = e.localInverse (s • v)
    rw [← he s hs, e.localInverse_left_inv hγ]

/-- A lifted segment extends smoothly through both endpoints. -/
theorem extend_segment (hU : IsOpen U)
    (hz : ∀ x ∈ U, IsLocalDiffeomorphAt I 𝓘(ℝ,V) ∞ z x)
    (ha : 0 < a) (hc : ContinuousOn γ (Icc 0 a)) (hm : MapsTo γ (Icc 0 a) U)
    (he : ∀ t ∈ Icc 0 a, z (γ t) = t • v) :
    ∃ δ : ℝ → M, EqOn δ γ (Icc 0 a) ∧ ∀ t ∈ Icc 0 a,
      ContMDiffAt 𝓘(ℝ) I ∞ δ t ∧ ∀ᶠ s in 𝓝 t, z (δ s) = s • v := by
  classical
  have : Nonempty M := ⟨γ 0⟩
  choose! f hf hline heq using inverse_branch hU hz hc hm he
  let δ : ℝ → M := fun s => if s < 0 then f 0 s else if a < s then f a s else γ s
  have hd : EqOn δ γ (Icc 0 a) := by
    intro s hs
    simp [δ, not_lt.mpr hs.1, not_lt.mpr hs.2]
  refine ⟨δ, hd, fun t ht => ?_⟩
  have hδ : δ =ᶠ[𝓝 t] f t := by
    rcases ht.1.eq_or_lt with rfl | hl
    · filter_upwards [heq 0 ht, Iio_mem_nhds ha] with s hs hsa
      by_cases h : s < 0
      · simp [δ, h]
      · have hs' : s ∈ Icc 0 a := ⟨le_of_not_gt h, le_of_lt hsa⟩
        exact (hd hs').trans (hs hs')
    rcases ht.2.eq_or_lt with rfl | hr
    · filter_upwards [heq t ht, Ioi_mem_nhds hl] with s hs hs0
      change 0 < s at hs0
      by_cases h : t < s
      · simp [δ, h, not_lt.mpr (le_of_lt hs0)]
      · have hs' : s ∈ Icc 0 t := ⟨le_of_lt hs0, le_of_not_gt h⟩
        exact (hd hs').trans (hs hs')
    · filter_upwards [heq t ht, Icc_mem_nhds hl hr] with s hs hs'
      exact (hd hs').trans (hs hs')
  refine ⟨(hf t ht).congr_of_eventuallyEq hδ, ?_⟩
  filter_upwards [hδ, hline t ht] with s hs h
  exact (congrArg z hs).trans h.2

/-- A continuous lift of a line through local diffeomorphisms is smooth. -/
theorem smooth_line (hU : IsOpen U)
    (hz : ∀ x ∈ U, IsLocalDiffeomorphAt I 𝓘(ℝ,V) ∞ z x)
    (hc : Continuous γ) (hm : MapsTo γ univ U) (he : ∀ t, z (γ t) = t • v) :
    ContMDiff 𝓘(ℝ) I ∞ γ := by
  intro t
  obtain ⟨f, hf, _, h⟩ := inverse_branch hU hz hc.continuousOn hm
    (fun s _ => he s) t (mem_univ t)
  exact hf.congr_of_eventuallyEq (h.mono fun s hs => hs (mem_univ s))

end HarnackFlows.Null
