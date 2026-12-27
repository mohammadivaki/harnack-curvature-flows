import HarnackFlows.Intrinsic.DiscreteCover
import Mathlib.Topology.Homotopy.Lifting

/-!
# Gluing local parallel frames

The locally constant transition functions define a covering with discrete
fibre. A lift of the identity on the simply connected base selects compatible
frames. On each patch the selected frame differs from the prescribed one
locally by a constant factor on the right.
-/

open Filter Set Topology

namespace HarnackFlows

/-- Local frames with locally constant changes of coordinates determine a
global frame on a simply connected, locally path connected space. -/
theorem parallel_glue {M G : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] [Group G] {U : M → Set M}
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ i, i ∈ U i) (P : M → M → G)
    (hc : ∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, (P j y)⁻¹ * P i y = (P j x)⁻¹ * P i x) :
    ∃ T : M → G, ∀ x : M, ∃ a : G, ∀ᶠ y in 𝓝 x, T y = P x y * a := by
  let c : CrossCurvature.Transitions M G := {
    patch := U
    open_patch := hU
    center := hp
    change := fun i j x => (P j x)⁻¹ * P i x
    diag := fun i x _ => inv_mul_cancel _
    cocycle := fun i j k x _ _ _ => by rw [mul_assoc, mul_inv_cancel_left]
    constant := hc }
  obtain ⟨o⟩ : Nonempty M := inferInstance
  obtain ⟨σ, ⟨_, hσ⟩, _⟩ := c.covering.existsUnique_continuousMap_lifts
    (ContinuousMap.id M) o ⟨o,1⟩ rfl
  have he (y : M) : (σ y).proj = y := congrFun hσ y
  refine ⟨fun y => P y y * (σ y).label⁻¹, fun x => ⟨(σ x).label⁻¹, ?_⟩⟩
  have hx : σ x ∈ c.region x (σ x).label := by
    simpa only [he x] using c.mem_region (σ x)
  filter_upwards [σ.continuous.continuousAt.preimage_mem_nhds
    ((c.open_region _ _).mem_nhds hx)] with y hy
  obtain ⟨z, _, hz⟩ := hy
  have hzy : z = y := (congrArg CrossCurvature.Transitions.Space.proj hz).trans (he y)
  subst z
  rw [← hz]
  change P y y * ((σ x).label * ((P x y)⁻¹ * P y y))⁻¹ = P x y * (σ x).label⁻¹
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end HarnackFlows
