import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.IsLocalHomeomorph.CompactLifting
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lifting radial segments in a complete slice

For each ray, uniqueness of lifts makes the endpoint a function of the time up to
which the ray lifts. The length bound makes this function Lipschitz. Completeness
gives compactness of the closure of its image. If no sequence in the chart can
approach its boundary with bounded coordinates, the ray lifts up to time one.
-/

open Filter Function Set Topology
open scoped ENNReal NNReal unitInterval

namespace HarnackFlows.Null

variable {M V : Type*} [EMetricSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set M} {z : M → V} {p : M}

omit [NormedSpace ℝ V] in
private theorem lift_unique (hU : IsOpen U) (hz : IsLocalHomeomorphOn z U)
    {t : ℝ} (ht : 0 ≤ t) {γ δ : ℝ → M}
    (hc : ContinuousOn γ (Icc 0 t)) (hd : ContinuousOn δ (Icc 0 t))
    (hm : MapsTo γ (Icc 0 t) U) (hn : MapsTo δ (Icc 0 t) U)
    (he : EqOn (z ∘ γ) (z ∘ δ) (Icc 0 t)) (h0 : γ 0 = δ 0) :
    EqOn γ δ (Icc 0 t) := by
  let G : Icc 0 t → U := fun s => ⟨γ s, hm s.property⟩
  let D : Icc 0 t → U := fun s => ⟨δ s, hn s.property⟩
  have hG : Continuous G := hc.domRestrict.subtype_mk (fun s => hm s.property)
  have hD : Continuous D := hd.domRestrict.subtype_mk (fun s => hn s.property)
  have hGD : U.domRestrict z ∘ G = U.domRestrict z ∘ D := funext fun s => he s.property
  have : PreconnectedSpace (Icc 0 t) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h : G = D := (T2Space.isSeparatedMap _).eq_of_comp_eq
    (hz.isLocalHomeomorph_domRestrict hU).isLocallyInjective hG hD hGD
    ⟨0, le_rfl, ht⟩ (Subtype.ext h0)
  exact fun s hs => congrArg Subtype.val (congrFun h ⟨s, hs⟩)

variable [CompleteSpace M]

private theorem lift_ray (hU : IsOpen U) (hz : IsLocalHomeomorphOn z U)
    (hp : p ∈ U) (h0 : z p = 0) (v : V)
    (hbound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ γ : ℝ → M,
      ContinuousOn γ (Icc 0 t) → γ 0 = p → MapsTo γ (Icc 0 t) U →
      (∀ s ∈ Icc 0 t, z (γ s) = s • v) →
      ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, edist (γ s) (γ r) ≤ C * ENNReal.ofReal |s - r|)
    (hclosed : ∀ y : M, ∀ γ : ℕ → M, Tendsto γ atTop (𝓝 y) → (∀ j, γ j ∈ U) →
      (∃ B : ℝ, ∀ j, ‖z (γ j)‖ ≤ B) → y ∈ U) :
    ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧
      EqOn (z ∘ γ) (fun s : ℝ => s • v) (Icc 0 1) ∧ MapsTo γ (Icc 0 1) U := by
  classical
  let c : ℝ → V := fun t => t • v
  let A : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ γ : ℝ → M,
    ContinuousOn γ (Icc 0 t) ∧ γ 0 = p ∧ EqOn (z ∘ γ) c (Icc 0 t) ∧ MapsTo γ (Icc 0 t) U}
  choose γ hc hγ he hm using fun t : A => t.property.2
  let F : A → M := fun t => γ t t
  have ht0 (t : A) : 0 ≤ (t : ℝ) := t.property.1.1
  have ht1 (t : A) : (t : ℝ) ≤ 1 := t.property.1.2
  obtain ⟨C, hfin, hb⟩ := hbound
  have hle (s t : A) (hst : s < t) : edist (F s) (F t) ≤ C * edist s t := by
    have hsub : Icc 0 (s : ℝ) ⊆ Icc 0 (t : ℝ) := Icc_subset_Icc le_rfl hst.le
    have hu := lift_unique hU hz (ht0 s) (hc s) ((hc t).mono hsub)
      (hm s) ((hm t).mono_left hsub) ((he s).trans ((he t).mono hsub).symm)
      ((hγ s).trans (hγ t).symm)
    have hst' : (s : ℝ) < t := hst
    have hfs : F s = γ t s := hu ⟨ht0 s, le_rfl⟩
    rw [hfs, Subtype.edist_eq, edist_dist, Real.dist_eq]
    exact hb t ⟨(ht0 s).trans_lt hst', ht1 t⟩ (γ t) (hc t) (hγ t) (hm t)
      (fun _ hs => he t hs) s ⟨ht0 s, hst'.le⟩ t ⟨ht0 t, le_rfl⟩
  have hLip : LipschitzWith C.toNNReal F := by
    intro s t
    rw [ENNReal.coe_toNNReal hfin]
    rcases lt_trichotomy s t with h | rfl | h
    · exact hle s t h
    · simp
    · rw [edist_comm, edist_comm s t]
      exact hle t s h
  have hA : _root_.TotallyBounded (univ : Set A) := by
    apply (totallyBounded_image_iff isUniformEmbedding_subtypeVal.isUniformInducing).mp
    apply (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded.subset
    rintro _ ⟨t, _, rfl⟩
    exact t.property.1
  have hK : IsCompact (closure (range F)) := by
    have hbF := hA.image hLip.uniformContinuous
    rw [image_univ] at hbF
    exact hbF.closure.isCompact_of_isClosed isClosed_closure
  have hKU : closure (range F) ⊆ U := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_closure_iff_seq_limit.mp hy
    refine hclosed y x hxy (fun j => ?_) ⟨‖v‖, fun j => ?_⟩
    · obtain ⟨t, ht⟩ := hx j
      rw [← ht]
      exact hm t ⟨ht0 t, le_rfl⟩
    · obtain ⟨t, ht⟩ := hx j
      have hzt : z (F t) = (t : ℝ) • v := he t ⟨ht0 t, le_rfl⟩
      rw [← ht, hzt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht0 t)]
      exact mul_le_of_le_one_left (norm_nonneg v) (ht1 t)
  have htrap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : ℝ → M, ContinuousOn l (Icc 0 t) → l 0 = p →
      EqOn (z ∘ l) c (Icc 0 t) → MapsTo l (Icc 0 t) U → l t ∈ closure (range F) := by
    intro t ht l hl h0l hel hml
    let a : A := ⟨t, ht, l, hl, h0l, hel, hml⟩
    have hu := lift_unique hU hz ht.1 (hc a) hl (hm a) hml ((he a).trans hel.symm)
      ((hγ a).trans h0l.symm)
    exact subset_closure ⟨a, hu ⟨ht.1, le_rfl⟩⟩
  have hcont : Continuous c := continuous_id.smul continuous_const
  have hz0 : z p = c 0 := by simp [c, h0]
  obtain ⟨l, hl, hl0, hel, hml⟩ := (hz.mono hKU).exists_lift_Icc_of_isCompact hU
    hcont.continuousOn hp hz0 hK hKU htrap
  exact ⟨l, hl, hl0, hel, hml.mono_right hKU⟩

/-- A bound for the speed of each lifted ray, uniform over its initial segments,
gives a continuous section through the prescribed point over the origin. -/
theorem lift_section (hU : IsOpen U) (hz : IsLocalHomeomorphOn z U) (hp : p ∈ U)
    (h0 : z p = 0)
    (hbound : ∀ v : V, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ γ : ℝ → M,
      ContinuousOn γ (Icc 0 t) → γ 0 = p → MapsTo γ (Icc 0 t) U →
      (∀ s ∈ Icc 0 t, z (γ s) = s • v) →
      ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, edist (γ s) (γ r) ≤ C * ENNReal.ofReal |s - r|)
    (hclosed : ∀ y : M, ∀ γ : ℕ → M, Tendsto γ atTop (𝓝 y) → (∀ j, γ j ∈ U) →
      (∃ B : ℝ, ∀ j, ‖z (γ j)‖ ≤ B) → y ∈ U) :
    ∃ g : V → M, Continuous g ∧ g 0 = p ∧ (∀ v, g v ∈ U) ∧ ∀ v, z (g v) = v := by
  choose γ hc hγ he hm using fun v => lift_ray hU hz hp h0 v (hbound v) hclosed
  let G : I × V → U := fun w => ⟨γ w.2 w.1, hm w.2 w.1.property⟩
  let f : C(I × V, V) := ⟨fun w => (w.1 : ℝ) • w.2,
    (continuous_subtypeVal.comp continuous_fst).smul continuous_snd⟩
  have hG : U.domRestrict z ∘ G = f := funext fun w => he w.2 w.1.property
  have hzero : Continuous (fun v => G (0, v)) :=
    (continuous_const (y := (⟨p, hp⟩ : U))).congr fun v => Subtype.ext (hγ v).symm
  have hray (v : V) : Continuous (fun t => G (t, v)) :=
    (hc v).domRestrict.subtype_mk (fun t => hm v t.property)
  have hcont := (hz.isLocalHomeomorph_domRestrict hU).continuous_lift
    (T2Space.isSeparatedMap _) f hG hzero hray
  refine ⟨fun v => (G (1, v)).val, (hcont.comp (Continuous.prodMk_right 1)).subtypeVal,
    ?_, fun v => (G (1, v)).property, fun v => ?_⟩
  · have he0 : EqOn (z ∘ γ 0) (z ∘ fun _ => p) (Icc 0 1) := by
      intro t ht
      exact (he 0 ht).trans (by simp [h0])
    exact lift_unique hU hz zero_le_one (hc 0) continuousOn_const (hm 0)
      (fun _ _ => hp) he0 (hγ 0) ⟨zero_le_one, le_rfl⟩
  · exact (he v (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).trans (one_smul ℝ v)

end HarnackFlows.Null
