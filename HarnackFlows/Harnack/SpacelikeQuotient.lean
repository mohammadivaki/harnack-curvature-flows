import HarnackFlows.Geometry.ImageSymmetry

/-!
# The quotient in the Minkowski case of Theorem 1.1

The group acts by ambient isometries on the images. We use its action on
one slice to define the quotient of the parameter space. The lift of each
element is independent of the chosen time.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (x : Hypersurface I M (FlatForm.minkowski V).metric) {t : ℝ} {q : M × ℝ}

/-- The orbit relation on a time slice, transported to the given labels. -/
def sliceOrbit (G : Type*) [Group G] [MulAction G (ℝ × V)] (t : ℝ) : Setoid M :=
  Setoid.comap (fun y => x.x (y,t)) (MulAction.orbitRel G (ℝ × V))

variable {x} {G : Type*} [Group G] [MulAction G (ℝ × V)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
theorem orbit_iff {y z : M} :
    Quotient.mk (x.sliceOrbit G t) y = Quotient.mk (x.sliceOrbit G t) z ↔
      ∃ g : G, g • x.x (y,t) = x.x (z,t) := by
  rw [eq_comm, Quotient.eq]
  exact MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff

variable [PreconnectedSpace M] (hc : x.Complete) {a : M → ℝ → ℝ} (hf : x.FlowsBy a)
  (hG : ∀ g : G, x.ImageSymmetry (fun u => g • u))

include hc hG

def groupLift (hc : x.Complete) (hG : ∀ g : G, x.ImageSymmetry (fun u => g • u))
    (ht : t ∈ Ioo 0 x.T) (g : G) : M ≃ₘ^∞⟮I, I⟯ M :=
  (hG g).lift hc (hG g⁻¹) (inv_smul_smul g) (smul_inv_smul g) ht

theorem groupLift_point (ht : t ∈ Ioo 0 x.T) (g : G) (y : M) :
    x.x (groupLift hc hG ht g y,t) = g • x.x (y,t) :=
  (hG g).point (q := (y,t)) ht

theorem orbit_lift (ht : t ∈ Ioo 0 x.T) {y z : M}
    (he : Quotient.mk (x.sliceOrbit G t) y = Quotient.mk (x.sliceOrbit G t) z) :
    ∃ g : G, groupLift hc hG ht g y = z := by
  obtain ⟨g, hg⟩ := orbit_iff.mp he
  exact ⟨g, x.space_injective ht (hc _ ht)
    (congrArg Prod.snd ((groupLift_point hc hG ht g y).trans hg))⟩

theorem quotient_open (ht : t ∈ Ioo 0 x.T) :
    IsOpenMap (Quotient.mk (x.sliceOrbit G t)) := by
  intro U hU
  let ρ := Quotient.mk (x.sliceOrbit G t)
  change IsOpen[TopologicalSpace.coinduced ρ inferInstance] (ρ '' U)
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  rintro z ⟨y,hy,he⟩
  obtain ⟨g,rfl⟩ := orbit_lift hc hG ht he
  have ho : IsOpenMap (groupLift hc hG ht g) :=
    (groupLift hc hG ht g).toHomeomorph.isOpenMap
  refine Filter.mem_of_superset (ho.image_mem_nhds (hU.mem_nhds hy)) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, orbit_iff.mpr ⟨g,(groupLift_point hc hG ht g w).symm⟩⟩

include hf in
/-- Fixed lifts and openness follow from the action on the images.
Compactness is used only after the quotient map has been constructed. -/
theorem quotient_of_images (ht : t ∈ Ioo 0 x.T) :
    x.CompactQuotient (Quotient.mk (x.sliceOrbit G t)) := by
  refine ⟨quotient_open hc hG ht, Quotient.mk_surjective, ?_⟩
  intro y z he
  obtain ⟨g,hg⟩ := orbit_lift hc hG ht he
  exact ⟨groupLift hc hG ht g, (fun u => g • u), hg, (hG g).isometry,
    (hG g).lift_moves hc hf (hG g⁻¹) (inv_smul_smul g) (smul_inv_smul g) ht⟩

end HarnackFlows.Hypersurface
