import HarnackFlows.Geometry.HeightComponents
import HarnackFlows.Geometry.QuadricMotion
import TauCeti.Geometry.Manifold.Connected

/-!
# Connectedness of positive height sets

For fixed x and y the set of linear functionals positive on X(x) and
X(y) is convex. Existence of a path in the corresponding open half-space
does not depend on the functional. Varying y away from the inverse image
of the antipode then proves connectedness of every positive height set.
-/

open Filter Function Set Topology

noncomputable section

namespace HarnackFlows

variable {M A : Type*} [TopologicalSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Two points of the same unit quadric, unless antipodal, belong to a
common open linear half-space. This also covers a null sum. -/
theorem FlatForm.common_positive (b : FlatForm A) {x y : A}
    (hu : b.B x x ^ 2 = 1) (he : b.B y y = b.B x x) (h : y ≠ -x) :
    ∃ ℓ : A →L[ℝ] ℝ, 0 < ℓ x ∧ 0 < ℓ y := by
  have hc : b.B (x+y) x = b.B (x+y) y := by
    simp only [map_add, FunLike.coe_add, Pi.add_apply, he, b.symm y x]
    ring
  by_cases hn : b.B (x+y) x = 0
  · have hs : b.B x y = -b.B x x := by
      simpa only [map_add, FunLike.coe_add, Pi.add_apply, he, add_eq_zero_iff_eq_neg] using hc.symm.trans hn
    obtain ⟨v,hv⟩ : ∃ v, b.B v (x+y) ≠ 0 := by
      by_contra! h0
      apply h
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact b.nondeg _ (fun z => (b.symm _ _).trans (h0 z))
    rw [map_add] at hv
    let a := b.B v x + b.B v y
    let r := (b.B v y - b.B v x) * b.B x x
    refine ⟨a • ((2:ℝ) • b.B v + r • b.B x), ?_, ?_⟩
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply, a, r]
      apply lt_of_lt_of_eq (sq_pos_of_ne_zero hv)
      linear_combination -(b.B v x + b.B v y) * (b.B v y - b.B v x) * hu
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply, a, r, hs]
      apply lt_of_lt_of_eq (sq_pos_of_ne_zero hv)
      linear_combination (b.B v x + b.B v y) * (b.B v y - b.B v x) * hu
  · refine ⟨b.B (x + y) x • b.B (x + y), ?_, ?_⟩
    · exact mul_self_pos.mpr hn
    · change 0 < b.B (x+y) x * b.B (x+y) y
      rw [← hc]
      exact mul_self_pos.mpr hn

namespace Height

variable {X : M → A}

def directions (X : M → A) (x y : M) : Set (A →L[ℝ] ℝ) :=
  {u | 0 < u (X x) ∧ 0 < u (X y)}

omit [TopologicalSpace M] in
theorem directions_connected (X : M → A) (x y : M) :
    IsPreconnected (directions X x y) := by
  have hc (z : M) : Convex ℝ {u : A →L[ℝ] ℝ | 0 < u (X z)} := by
    refine convex_halfSpace_gt ?_ 0
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ((hc x).inter (hc y)).isPreconnected

theorem continuous_family (hx : Continuous X) :
    Continuous (uncurry (fun u : A →L[ℝ] ℝ => u ∘ X)) :=
  continuous_fst.clm_apply (hx.comp continuous_snd)

variable [CompactSpace M] [T2Space M] [LocallyPathConnectedSpace M]

/-- For a fixed pair the linkage is independent of the direction. -/
theorem same_component (hx : Continuous X)
    (hr : ∀ u : A →L[ℝ] ℝ, u ≠ 0 → RegularSide (u ∘ X))
    {x y : M} {u v : A →L[ℝ] ℝ} (hu : u ∈ directions X x y) (hv : v ∈ directions X x y) :
    y ∈ connectedComponentIn (pos (u ∘ X)) x ↔ y ∈ connectedComponentIn (pos (v ∘ X)) x := by
  refine continue_component (f := fun a : A →L[ℝ] ℝ => a ∘ X)
    (continuous_family hx) (directions_connected X x y) ?_ (fun _ h => h) hu hv
  intro w hw
  apply hr
  intro h
  subst w
  exact lt_irrefl (0:ℝ) hw.1

def canJoin (X : M → A) (x y : M) : Prop :=
  ∃ u ∈ directions X x y, y ∈ connectedComponentIn (pos (u ∘ X)) x

/-- Move the second point through the complement of the antipodal fibre. -/
theorem all_components (hx : Continuous X)
    (hr : ∀ u : A →L[ℝ] ℝ, u ≠ 0 → RegularSide (u ∘ X))
    {x : M} {S : Set M} (hs : IsPreconnected S)
    (hdir : ∀ z ∈ S, (directions X x z).Nonempty) (hxS : x ∈ S)
    {y : M} (hyS : y ∈ S) {u : A →L[ℝ] ℝ} (hu : u ∈ directions X x y) :
    y ∈ connectedComponentIn (pos (u ∘ X)) x := by
  have he (z : M) {v : A →L[ℝ] ℝ} (hv : v ∈ directions X x z) :
      canJoin X x z ↔ z ∈ connectedComponentIn (pos (v ∘ X)) x :=
    ⟨fun ⟨_, hw, hh⟩ => (same_component hx hr hw hv).mp hh, fun h => ⟨v,hv,h⟩⟩
  have near (z : M) (hz : z ∈ S) : ∀ᶠ w in 𝓝[S] z, (canJoin X x z ↔ canJoin X x w) := by
    obtain ⟨v,hv⟩ := hdir z hz
    have ho := pos_open (v.continuous.comp hx)
    have hc : IsOpen (connectedComponentIn (pos (v ∘ X)) z) := ho.connectedComponentIn
    have hp : z ∈ pos (v ∘ X) := hv.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.mem_nhds (mem_connectedComponentIn hp))]
      with w hw
    have hpw : v ∈ directions X x w := ⟨hv.1, connectedComponentIn_subset _ _ hw⟩
    rw [he z hv, he w hpw]
    constructor
    · intro h
      rwa [connectedComponentIn_eq h]
    · intro h
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hp
  have eq := hs.induction₂ (fun z w => canJoin X x z ↔ canJoin X x w) near
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hxS hyS
  exact (he y hu).mp (eq.mp ⟨u, ⟨hu.1,hu.1⟩, mem_connectedComponentIn hu.1⟩)

omit [LocallyPathConnectedSpace M] in
/-- An isolated zero which is a strict local maximum cannot have
another nonnegative value at a nonantipodal point. -/
theorem support_of_components (hx : Continuous X) {x y : M} (hne : y ≠ x)
    (hdir : (directions X x y).Nonempty)
    (hc : ∀ u ∈ directions X x y, y ∈ connectedComponentIn (pos (u ∘ X)) x)
    (w : A →L[ℝ] ℝ) (hw : w (X x) = 0) (hmax : ∀ᶠ z in 𝓝[≠] x, w (X z) < 0) :
    w (X y) < 0 := by
  by_contra! hy
  have hd : Disjoint {x} (closure (nonneg (w ∘ X) \ {x})) := by
    rw [Set.disjoint_singleton_left]
    intro h
    obtain ⟨z, hz, hz', hzx⟩ := mem_closure_iff_nhds.mp h _
      (eventually_nhdsWithin_iff.mp hmax)
    exact not_lt_of_ge (show 0 ≤ w (X z) from hz') (hz hzx)
  have ha := apart (f := fun u : A →L[ℝ] ℝ => u ∘ X)
    (continuous_family hx) isClosed_singleton (mem_singleton x)
    (show y ∈ nonneg (w ∘ X) \ {x} from ⟨hy,hne⟩) hd
  obtain ⟨v,hv⟩ := hdir
  have ht : Tendsto (fun r : ℝ => w + r • v) (𝓝[>] 0) (𝓝 w) := by
    have hh : Continuous (fun r : ℝ => w + r • v) := by fun_prop
    simpa using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨r, hr, h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (ht.eventually ha)).exists
  have hh : w + r • v ∈ directions X x y := by
    change 0 < w (X x) + r * v (X x) ∧ 0 < w (X y) + r * v (X y)
    rw [hw, zero_add]
    exact ⟨mul_pos hr hv.1, add_pos_of_nonneg_of_pos hy (mul_pos hr hv.2)⟩
  exact h hh.1 (hc _ hh)

end Height
end HarnackFlows

