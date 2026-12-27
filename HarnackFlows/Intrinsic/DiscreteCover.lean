import HarnackFlows.Harnack.Quotient
import Mathlib.Topology.Covering.Basic
import TauCeti.Geometry.Manifold.Instances.Comap

/-!
# A cover from locally constant transition functions

The chart indexed by a point contains that point. Over a chart the lifts
are labelled by elements of a group. Multiplication on the left permutes
the lifts transitively in each fibre. The total space may be disconnected.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

/-- Changes of coordinates from the chart at `i` to the chart at `j`. -/
structure Transitions (M : Type*) [TopologicalSpace M] (G : Type*) [Group G] where
  patch : M → Set M
  open_patch : ∀ i, IsOpen (patch i)
  center : ∀ i, i ∈ patch i
  change : M → M → M → G
  diag : ∀ i, ∀ x ∈ patch i, change i i x = 1
  cocycle : ∀ i j k, ∀ x ∈ patch i, x ∈ patch j → x ∈ patch k →
    change j k x * change i j x = change i k x
  constant : ∀ i j, ∀ x ∈ patch i, x ∈ patch j →
    ∀ᶠ y in 𝓝 x, change i j y = change i j x

namespace Transitions

variable {M : Type*} [TopologicalSpace M] {G : Type*} [Group G] (c : Transitions M G)

@[ext] structure Space (c : Transitions M G) where
  proj : M
  label : G

def sheet (i : M) (g : G) (x : M) : c.Space := ⟨x,g * c.change x i x⟩

@[simp] theorem proj_sheet (i : M) (g : G) (x : M) : (c.sheet i g x).proj = x := rfl

theorem at_center (z : c.Space) : c.sheet z.proj z.label z.proj = z := by
  refine Space.ext rfl ?_
  exact (congrArg (z.label * ·) (c.diag _ _ (c.center _))).trans (mul_one _)

theorem overlap (i j : M) (g : G) {x : M} (hi : x ∈ c.patch i) (hj : x ∈ c.patch j) :
    c.sheet j (g * c.change j i x) x = c.sheet i g x := by
  refine Space.ext rfl ?_
  change g * _ * _ = g * _
  rw [mul_assoc, c.cocycle _ _ _ x (c.center x) hj hi]

instance : TopologicalSpace c.Space where
  IsOpen U := ∀ i g, ∀ x ∈ c.patch i, c.sheet i g x ∈ U →
    ∀ᶠ y in 𝓝 x, c.sheet i g y ∈ U
  isOpen_univ := fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  isOpen_inter := fun _ _ hu hv i g x hx h =>
    (hu i g x hx h.1).and (hv i g x hx h.2)
  isOpen_sUnion := by
    intro S hS i g x hx h
    obtain ⟨U,hu,hx'⟩ := h
    exact (hS U hu i g x hx hx').mono fun _ hz => mem_sUnion_of_mem hz hu

theorem continuous_proj : Continuous (Space.proj (c := c)) := by
  apply continuous_def.mpr
  intro U hu i g x _ h
  exact hu.eventually_mem (show x ∈ U from h)

theorem continuous_sheet (i : M) (g : G) {x : M} (hx : x ∈ c.patch i) :
    ContinuousAt (c.sheet i g) x := by
  apply tendsto_nhds.mpr
  intro V ho hV
  exact ho i g x hx hV

def region (i : M) (g : G) : Set c.Space := c.sheet i g '' c.patch i

theorem mem_region (z : c.Space) : z ∈ c.region z.proj z.label :=
  ⟨z.proj,c.center _,c.at_center z⟩

theorem open_region (i : M) (g : G) : IsOpen (c.region i g) := by
  intro j h x hx hm
  obtain ⟨y,hy,he⟩ := hm
  have he' : y = x := congrArg Space.proj he
  subst y
  have hg : g * c.change j i x = h := by
    have hh := (c.overlap i j g hy hx).trans he
    exact mul_right_cancel (congrArg Space.label hh)
  filter_upwards [(c.open_patch i).eventually_mem hy, (c.open_patch j).eventually_mem hx,
    c.constant j i x hx hy] with z hi hj hc
  refine ⟨z,hi,?_⟩
  have hh := c.overlap i j g hi hj
  rw [hc,hg] at hh
  exact hh.symm

def chart (i : M) (g : G) : OpenPartialHomeomorph c.Space M where
  toFun := Space.proj
  invFun := c.sheet i g
  source := c.region i g
  target := c.patch i
  map_source' := by
    rintro z ⟨x,hx,rfl⟩
    exact hx
  map_target' x hx := ⟨x,hx,rfl⟩
  left_inv' := by
    rintro z ⟨x,hx,rfl⟩
    rfl
  right_inv' _ _ := rfl
  open_source := c.open_region i g
  open_target := c.open_patch i
  continuousOn_toFun := c.continuous_proj.continuousOn
  continuousOn_invFun _ hx := (c.continuous_sheet i g hx).continuousWithinAt

theorem proj_local : IsLocalHomeomorph (Space.proj (c := c)) :=
  fun z => ⟨c.chart z.proj z.label,c.mem_region z,rfl⟩

instance [T2Space M] : T2Space c.Space := by
  apply (t2Space_iff _).mpr
  intro z w hne
  by_cases h : z.proj = w.proj
  · have hm : w ∈ c.region z.proj w.label := h.symm ▸ c.mem_region w
    refine ⟨_,_,c.open_region z.proj z.label, c.open_region z.proj w.label,
      c.mem_region z, hm, disjoint_left.mpr ?_⟩
    rintro u ⟨x,_,rfl⟩ ⟨y,_,he⟩
    have he' : y = x := congrArg Space.proj he
    subst y
    apply hne
    exact Space.ext h (mul_right_cancel (congrArg Space.label he.symm))
  obtain ⟨U,V,ho,ho',hu,hv,hd⟩ := t2_separation h
  exact ⟨_,_, ho.preimage c.continuous_proj, ho'.preimage c.continuous_proj, hu, hv,
    hd.preimage _⟩

def translate (g : G) (z : c.Space) : c.Space := ⟨z.proj,g * z.label⟩

theorem translate_sheet (g : G) (i : M) (h : G) (y : M) :
    c.translate g (c.sheet i h y) = c.sheet i (g*h) y :=
  Space.ext rfl (mul_assoc g h _).symm

theorem continuous_translate (g : G) : Continuous (c.translate g) := by
  apply continuous_def.mpr
  intro V hv i h x hx hm
  change c.translate g (c.sheet i h x) ∈ V at hm
  rw [c.translate_sheet] at hm
  filter_upwards [hv i (g*h) x hx hm] with y hy
  change c.translate g (c.sheet i h y) ∈ V
  rw [c.translate_sheet]
  exact hy

/-- Each patch is evenly covered by the mutually disjoint regions indexed
by the group. In particular this is a covering map in the usual sense. -/
theorem covering : IsCoveringMap (Space.proj (c := c)) := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : Nonempty (M → c.Space) := ⟨fun x => ⟨x,1⟩⟩
  intro i
  have he (g : G) : Space.proj '' c.region i g = c.patch i := by
    ext x; constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hs (g : G) {W : Set M} (h : W ⊆ c.patch i) : IsOpen W ↔
      IsOpen (Space.proj ⁻¹' W ∩ c.region i g) := by
    refine ⟨fun ho => (ho.preimage c.continuous_proj).inter (c.open_region i g),fun ho => ?_⟩
    have hu := c.proj_local.isOpenMap _ ho
    rwa [image_preimage_inter,he,inter_eq_self_of_subset_left h] at hu
  have hd : Pairwise (fun g h => Disjoint (c.region i g) (c.region i h)) := by
    intro g h hne
    refine disjoint_left.mpr ?_
    rintro u ⟨x,_,rfl⟩ ⟨y,_,he⟩
    have he' : y = x := congrArg Space.proj he
    subst y
    exact hne (mul_right_cancel (congrArg Space.label he.symm))
  have hall : Space.proj ⁻¹' c.patch i ⊆ ⋃ g, c.region i g := by
    intro z hz
    refine mem_iUnion.mpr ⟨z.label * (c.change z.proj i z.proj)⁻¹,z.proj,hz,?_⟩
    exact Space.ext rfl (inv_mul_cancel_right _ _)
  let t := IsOpen.trivializationDiscrete (f := Space.proj (c := c)) (c.region i)
    (c.patch i) (c.open_patch i) hs (fun g => (c.chart i g).injOn)
    (fun g => (c.chart i g).surjOn) hd hall
  exact (IsEvenlyCovered.of_trivialization (t := t) (x := i) (c.center i)).to_isEvenlyCovered_preimage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M]

instance : ChartedSpace H c.Space := c.proj_local.chartedSpaceComap

instance [IsManifold I ∞ M] : IsManifold I ∞ c.Space :=
  c.proj_local.isManifold_chartedSpaceComap

theorem proj_smooth (I : ModelWithCorners ℝ E H) :
    IsLocalDiffeomorph I I ∞ (Space.proj (c := c)) :=
  c.proj_local.isLocalDiffeomorph_chartedSpaceComap

instance [IsManifold I ∞ M] [BoundarylessManifold I M] : BoundarylessManifold I c.Space :=
  (c.proj_smooth I).boundarylessManifold (by simp)

theorem translate_smooth (I : ModelWithCorners ℝ E H) (g : G) :
    ContMDiff I I ∞ (c.translate g) :=
  c.proj_local.contMDiff_chartedSpaceComap_iff.mpr ⟨c.continuous_translate g,
    (c.proj_smooth I).contMDiff⟩

def deck (I : ModelWithCorners ℝ E H) (g : G) : c.Space ≃ₘ^∞⟮I, I⟯ c.Space where
  toFun := c.translate g
  invFun := c.translate g⁻¹
  left_inv z := Space.ext rfl (inv_mul_cancel_left g z.label)
  right_inv z := Space.ext rfl (mul_inv_cancel_left g z.label)
  contMDiff_toFun := c.translate_smooth I g
  contMDiff_invFun := c.translate_smooth I g⁻¹

theorem projection (I : ModelWithCorners ℝ E H) :
    DeckProjection (range (c.deck I)) I (Space.proj (c := c)) := by
  refine ⟨c.proj_smooth I, fun x => ⟨⟨x,1⟩,rfl⟩, ?_⟩
  intro z w he
  refine ⟨c.deck I (w.label * z.label⁻¹),mem_range_self _,?_,rfl⟩
  exact Space.ext he (inv_mul_cancel_right w.label z.label)

end Transitions
end HarnackFlows.CrossCurvature
