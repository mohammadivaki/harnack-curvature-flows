import HarnackFlows.Curvature.InvariantSmooth
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Descent at repeated principal curvatures

The power sum map is proper and separates permutation orbits.
Every continuous symmetric function therefore descends continuously to
its image. For smooth descent it suffices to construct smooth extensions
locally at repeated principal curvatures. The simple spectrum case is
automatic and a smooth partition of unity joins the local extensions.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


theorem norm_le (x : Tuple n) : ‖x‖ ≤ ‖powerSumMap n x‖ + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hn : 1 < n
  · have hq : (x i)^2 ≤ powerSumMap n x ⟨1,hn⟩ :=
      Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h := hq.trans ((Real.le_norm_self _).trans (norm_le_pi_norm _ _))
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
  · have h : n = 1 := by have := i.isLt; omega
    subst n
    have he : powerSumMap 1 x 0 = x i := by
      simp [powerSumMap, powerSumVec, Subsingleton.elim i (0 : Fin 1)]
    rw [← he]
    exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_right one_pos.le)

theorem powerSum_proper : IsProperMap (powerSumMap n (n := n)) := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨(contDiff_powerSumMap _).continuous, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (f := fun x => ‖x‖ + (-1:ℝ)) (fun x => ?_)
    (tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop)
  linarith [norm_le x]

/-- Images of neighborhoods are neighborhoods relative to the image. -/
theorem image_nhds {x : Tuple n} {U : Set (Tuple n)} (hU : U ∈ 𝓝 x) :
    powerSumMap n '' U ∈ 𝓝[range (powerSumMap n (n := n))] (powerSumMap n x) := by
  obtain ⟨V,hV,hopen,hx⟩ := mem_nhds_iff.mp hU
  let W := (powerSumMap n (n := n)) ⁻¹' (powerSumMap n '' V)
  have he : W = ⋃ σ : Equiv.Perm (Fin n), (fun y : Tuple n => y ∘ σ) ⁻¹' V := by
    ext y
    simp only [W, mem_preimage, mem_image, powerSum_eq_iff, mem_iUnion]
    exact ⟨fun ⟨z,hz,σ,hσ⟩ => ⟨σ,hσ ▸ hz⟩, fun ⟨σ,hσ⟩ => ⟨_,hσ,σ,rfl⟩⟩
  have hw : IsOpen W := by
    rw [he]
    exact isOpen_iUnion fun σ => hopen.preimage (continuous_pi fun i => continuous_apply (σ i))
  have hc := powerSum_proper.isClosedMap _ hw.isClosed_compl
  have hm : powerSumMap n x ∈ (powerSumMap n '' Wᶜ)ᶜ := by
    rintro ⟨y,hy,hyx⟩
    exact hy (show powerSumMap n y ∈ powerSumMap n '' V from ⟨x,hx,hyx.symm⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hm),
    self_mem_nhdsWithin] with z hz hz'
  obtain ⟨y,rfl⟩ := hz'
  have hy : y ∈ W := by
    by_contra hn
    exact hz ⟨y,hn,rfl⟩
  exact image_mono hV hy

variable {Γ : Set (Tuple n)} {f : Tuple n → ℝ}

theorem continuous_descent (ho : IsOpen Γ) (hs : SymmetricOn Γ f) (hf : ContinuousOn f Γ) :
    ContinuousOn (desc f) (powerSumMap n '' Γ) := by
  rintro _ ⟨x,hx,rfl⟩
  intro U hU
  rw [desc_eq hs hx] at hU
  have hv := (hf.continuousAt (ho.mem_nhds hx)) hU
  have hn := image_nhds (inter_mem (ho.mem_nhds hx) hv)
  have hn' : powerSumMap n '' (Γ ∩ f ⁻¹' U) ∈ 𝓝[powerSumMap n '' Γ] (powerSumMap n x) :=
    nhdsWithin_mono _ (image_subset_range _ _) hn
  change desc f ⁻¹' U ∈ 𝓝[powerSumMap n '' Γ] (powerSumMap n x)
  filter_upwards [hn'] with y hy
  obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hy
  change desc f (powerSumMap n w) ∈ U
  rw [desc_eq hs hw]
  exact hw'

def LocalRep (f : Tuple n → ℝ) (x : Tuple n) : Prop :=
  ∃ U ∈ 𝓝 (powerSumMap n x), ∃ g : Tuple n → ℝ, ContDiffOn ℝ ∞ g U ∧
    f =ᶠ[𝓝 x] g ∘ powerSumMap n

theorem simple_open : IsOpen {x : Tuple n | Injective x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h : ∀ᶠ y : Tuple n in 𝓝 x, ∀ i j, i ≠ j → y i ≠ y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    have hn : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne h)
    filter_upwards [((continuous_apply i).sub (continuous_apply j)).continuousAt.eventually_ne hn]
      with y hy
    exact fun _ => sub_ne_zero.mp hy
  filter_upwards [h] with y hy
  exact fun i j he => by_contra fun hn => hy i j hn he

theorem local_simple (ho : IsOpen Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    {x : Tuple n} (hx : x ∈ Γ) (hi : Injective x) : LocalRep f x := by
  let V := Γ ∩ {y | Injective y}
  have hv : IsOpen V := ho.inter simple_open
  have hm : x ∈ V := ⟨hx,hi⟩
  have hW := image_open hv (fun _ h => h.2)
  refine ⟨_,hW.mem_nhds ⟨x,hm,rfl⟩,desc f,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (desc_smooth ho hs hf hy.1 hy.2).contDiffWithinAt
  · filter_upwards [ho.mem_nhds hx] with y hy using (desc_eq hs hy).symm

def Extends (A : Set (Tuple n)) (d : Tuple n → ℝ) (p : Tuple n) : Prop :=
  ∃ W ∈ 𝓝 p, ∃ g : Tuple n → ℝ, ContDiffOn ℝ ∞ g W ∧ EqOn g d (W ∩ A)

theorem extends_open (A : Set (Tuple n)) (d : Tuple n → ℝ) :
    IsOpen {p | Extends A d p} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨W,hW,g,hg,he⟩ := hp
  filter_upwards [eventually_eventually_nhds.mpr hW] with q hq
  exact ⟨W,hq,g,hg,he⟩

theorem local_extends (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    {x : Tuple n} (hx : x ∈ Γ) (h : LocalRep f x) :
    Extends (powerSumMap n '' Γ) (desc f) (powerSumMap n x) := by
  obtain ⟨U,hU,g,hg,he⟩ := h
  have hn := image_nhds (inter_mem (ho.mem_nhds hx) he)
  obtain ⟨W,hW,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  refine ⟨U ∩ W,inter_mem hU hW,g,hg.mono inter_subset_left,?_⟩
  rintro p ⟨⟨_,hp⟩,hp'⟩
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hsub ⟨hp,image_subset_range _ _ hp'⟩
  exact (Eq.symm hy').trans (desc_eq hs hy).symm

open scoped Manifold

theorem glue {A : Set (Tuple n)} {d : Tuple n → ℝ} (hl : ∀ p ∈ A, Extends A d p) :
    ∃ U : Set (Tuple n), IsOpen U ∧ A ⊆ U ∧
      ∃ g : Tuple n → ℝ, ContDiffOn ℝ ∞ g U ∧ EqOn g d A := by
  let U : TopologicalSpace.Opens (Tuple n) := ⟨_,extends_open A d⟩
  let t (x : U) : Set ℝ := {a | x.val ∈ A → a = d x.val}
  have ht (x : U) : Convex ℝ (t x) := by
    intro a ha b hb u v hu hv huv h
    change u • a + v • b = d x.val
    rw [ha h,hb h,← add_smul,huv,one_smul]
  have hloc : ∀ x : U, ∃ V ∈ 𝓝 x, ∃ g : U → ℝ,
      ContMDiffOn 𝓘(ℝ, Tuple n) 𝓘(ℝ, ℝ) ∞ g V ∧ ∀ y ∈ V, g y ∈ t y := by
    intro x
    obtain ⟨W,hW,g,hg,he⟩ := x.property
    refine ⟨Subtype.val ⁻¹' W,continuous_subtypeVal.continuousAt hW,
      fun y => g y.val, ?_, fun y hy h => he ⟨hy,h⟩⟩
    exact (contMDiffOn_iff_contDiffOn.mpr hg).comp
      contMDiff_subtypeVal.contMDiffOn (fun _ hw => hw)
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, Tuple n) (n := ⊤) ht hloc
  let G := extend (Subtype.val : U → Tuple n) (⇑g) (fun _ => 0)
  have he : G ∘ (Subtype.val : U → Tuple n) = g := extend_comp Subtype.val_injective _ _
  refine ⟨U,U.isOpen,fun x hx => hl x hx,G,?_,?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    rw [← contMDiffAt_iff_contDiffAt]
    change ContMDiffAt 𝓘(ℝ, Tuple n) 𝓘(ℝ, ℝ) ∞ G (⟨x,hx⟩ : U).val
    rw [← contMDiffAt_subtype_iff]
    change ContMDiffAt 𝓘(ℝ, Tuple n) 𝓘(ℝ, ℝ) ∞ (G ∘ Subtype.val) (⟨x,hx⟩ : U)
    rw [he]
    exact g.contMDiff _
  · intro x hx
    let y : U := ⟨x,hl x hx⟩
    exact (congrFun he y).trans (hg y hx)

/-- The only local cases needed for the cited assertion preceding (2.5)
are spectra with a repeated coordinate. -/
theorem of_local_repeated (ho : IsOpen Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    (hl : ∀ x ∈ Γ, ¬ Injective x → LocalRep f x) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ EqOn F.Φ f Γ := by
  have he : ∀ p ∈ powerSumMap n '' Γ, Extends (powerSumMap n '' Γ) (desc f) p := by
    rintro _ ⟨x,hx,rfl⟩
    apply local_extends ho hs hx
    by_cases hi : Injective x
    · exact local_simple ho hs hf hx hi
    · exact hl x hx hi
  obtain ⟨U,hu,hsub,g,hg,heq⟩ := glue he
  refine ⟨⟨n,g,U,hu,hg,fun x hx => hsub ⟨x,hx,rfl⟩⟩,rfl,?_⟩
  exact fun x hx => (heq ⟨x,hx,rfl⟩).trans (desc_eq hs hx)

end HarnackFlows.Invariant

