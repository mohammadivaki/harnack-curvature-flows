import TauCeti.Geometry.Manifold.Connected
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A section at infinity

A continuous section of the first chart has relatively open and closed
image in the domain of that chart. At a limit point outside this domain,
a sufficiently small punctured neighborhood in the second chart is
connected, hence belongs to the image. The transition map then shows
that the section converges to this point at infinity.
-/

open Function Set Filter Topology Bornology
open TauCeti

namespace HarnackFlows.Null

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] {U W : Set M} {z w : M → V} {e : V → V} {g : V → M}

omit [NormedSpace ℝ V] in
private theorem section_open (hz : IsLocalHomeomorphOn z U) (hg : Continuous g)
    (hgu : ∀ v, g v ∈ U) (hgz : ∀ v, z (g v) = v) :
    IsOpen (range g) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨v,rfl⟩
  obtain ⟨φ,hφ,rfl⟩ := hz _ (hgu v)
  have hc : ContinuousAt (g ∘ φ) (g v) := hg.continuousAt.comp (φ.continuousAt hφ)
  have hm : g (φ (g v)) ∈ φ.source := by rw [hgz]; exact hφ
  filter_upwards [φ.open_source.mem_nhds hφ, hc.preimage_mem_nhds (φ.open_source.mem_nhds hm)]
    with x hx hx'
  exact ⟨φ x, φ.injOn hx' hx (hgz (φ x))⟩

variable [T2Space M]

omit [NormedSpace ℝ V] in
private theorem section_compl_open (hU : IsOpen U) (hz : IsLocalHomeomorphOn z U)
    (hg : Continuous g) (hgz : ∀ v, z (g v) = v) :
    IsOpen (U \ range g) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx,hn⟩
  have hc : ContinuousAt (g ∘ z) x := hg.continuousAt.comp (hz.continuousAt hx)
  have hne : (g ∘ z) x ≠ id x := fun h => hn ⟨z x,h⟩
  filter_upwards [hU.mem_nhds hx, (hc.ne_iff_eventually_ne continuousAt_id).mp hne] with y hy hy'
  refine ⟨hy, ?_⟩
  rintro ⟨v,rfl⟩
  exact hy' (congrArg g (hgz v))

private theorem section_nhds (hd : 2 ≤ Module.finrank ℝ V)
    (hU : IsOpen U) (hW : IsOpen W)
    (hz : IsLocalHomeomorphOn z U) (hw : IsLocalHomeomorphOn w W)
    (hw0 : ∀ p ∈ W, w p = 0 ↔ p ∉ U)
    (hg : Continuous g) (hgu : ∀ v, g v ∈ U) (hgz : ∀ v, z (g v) = v)
    {q : M} (hqu : q ∉ U) (hqw : q ∈ W) (hcl : q ∈ closure (range g)) :
    insert q (range g) ∈ 𝓝 q := by
  obtain ⟨φ,hφ,rfl⟩ := hw q hqw
  have hr : 1 < Module.rank ℝ V := by
    exact_mod_cast Module.lt_rank_of_lt_finrank (show 1 < Module.finrank ℝ V from hd)
  obtain ⟨B,hB,hsub,hconn⟩ :=
    exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source hr φ hφ
      (inter_mem (hW.mem_nhds hqw) (φ.open_source.mem_nhds hφ))
  have hq0 := (hw0 q hqw).mpr hqu
  have hBU : B \ {q} ⊆ U := by
    rintro x ⟨hx,hne⟩
    by_contra hn
    have hu := (hw0 x (hsub hx).1).mpr hn
    exact hne (φ.injOn (hsub hx).2 hφ (hu.trans hq0.symm))
  obtain ⟨x,hx,hxg⟩ := mem_closure_iff_nhds.mp hcl B hB
  have hxq : x ≠ q := by
    rintro rfl
    obtain ⟨v,rfl⟩ := hxg
    exact hqu (hgu v)
  have hBr : B \ {q} ⊆ range g :=
    hconn.isPreconnected.subset_left_of_subset_union (section_open hz hg hgu hgz)
      (section_compl_open hU hz hg hgz) (disjoint_sdiff_right)
      (fun p hp => or_iff_not_imp_left.mpr fun hn => ⟨hBU hp, hn⟩)
      ⟨x, ⟨hx,hxq⟩,hxg⟩
  apply mem_of_superset hB
  intro p hp
  by_cases h : p = q
  · exact Or.inl h
  · exact Or.inr (hBr ⟨hp,h⟩)

variable [FiniteDimensional ℝ V] [PreconnectedSpace M]

/-- Compactness when a section in one chart accumulates at a point at
infinity in the other chart. Only the limit at infinity of the transition
map and its involution property off zero are needed. -/
theorem compactSpace_of_section
    (hd : 2 ≤ Module.finrank ℝ V) (hU : IsOpen U) (hW : IsOpen W)
    (hcover : U ∪ W = univ)
    (hz : IsLocalHomeomorphOn z U) (hw : IsLocalHomeomorphOn w W)
    (hinv : ∀ v, v ≠ 0 → e (e v) = v) (he : Tendsto e (cobounded V) (𝓝 0))
    (hz0 : ∀ p ∈ U, z p = 0 ↔ p ∉ W) (hw0 : ∀ p ∈ W, w p = 0 ↔ p ∉ U)
    (hzw : ∀ p ∈ U ∩ W, w p = e (z p))
    (hg : Continuous g) (hgu : ∀ v, g v ∈ U) (hgz : ∀ v, z (g v) = v)
    (hq : ∃ q ∉ U, q ∈ closure (range g)) : CompactSpace M := by
  obtain ⟨q,hqu,hcl⟩ := hq
  have hqw : q ∈ W := (show q ∈ U ∪ W by rw [hcover]; trivial).resolve_left hqu
  have hqn := section_nhds hd hU hW hz hw hw0 hg hgu hgz hqu hqw hcl
  have hq0 := (hw0 q hqw).mpr hqu
  have hop : IsOpen (insert q (range g)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x (rfl | hx)
    · exact hqn
    · exact mem_of_superset ((section_open hz hg hgu hgz).mem_nhds hx)
        (subset_insert _ _)
  have hf (v : V) (hv : g v ∈ W) : w (g v) = e v := by
    rw [hzw (g v) ⟨hgu v,hv⟩,hgz]
  have hzero (v : V) : v = 0 ↔ g v ∉ W := by
    simpa only [hgz] using hz0 (g v) (hgu v)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rw [Metric.cobounded_eq_cocompact] at he
  have hlim : Tendsto g (cocompact V) (𝓝 q) := by
    refine tendsto_def.mpr ?_
    intro T hT
    obtain ⟨φ,hφ,rfl⟩ := hw q hqw
    have hm := φ.image_mem_nhds hφ (inter_mem hT (inter_mem (hW.mem_nhds hqw) hqn))
    rw [hq0] at hm
    filter_upwards [he hm, (isCompact_singleton (x := (0 : V))).compl_mem_cocompact]
      with v hv hv0
    have hvw : g v ∈ W := by
      by_contra hn
      exact hv0 ((hzero v).mpr hn)
    have hne : e v ≠ 0 := by
      rw [← hf v hvw]
      exact fun h => (hw0 _ hvw).mp h (hgu v)
    obtain ⟨p,⟨hp,hpw,hpr⟩,hpe⟩ := hv
    rcases hpr with rfl | ⟨u,rfl⟩
    · exact False.elim (hne (hpe.symm.trans hq0))
    have hu : u ≠ 0 := fun h => (hzero u).mp h hpw
    have heq : u = v := (hinv u hu).symm.trans <|
      (congrArg e ((hf u hpw).symm.trans hpe)).trans (hinv v hv0)
    exact heq ▸ hp
  have hk := hlim.isCompact_insert_range_of_cocompact hg
  have hall := IsClopen.eq_univ ⟨hk.isClosed,hop⟩ ⟨q,mem_insert _ _⟩
  exact isCompact_univ_iff.mp (hall ▸ hk)

end HarnackFlows.Null
