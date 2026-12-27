import HarnackFlows.Curvature.WhitneyWeightsBound
import HarnackFlows.Curvature.WhitneyWeightsNet

/-!
# Whitney weights on a fixed scale

Order the centers of a maximal separated net. At each center take a
bump times the product of the preceding complementary bumps. The sum
telescopes to one minus the full product. On the compact set at least
one factor in that product vanishes.
-/

open Filter Set Function Topology Metric
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Whitney

variable {n : ℕ}

open Net

theorem weights (K : Set (X n)) (hc : IsCompact K) :
    ∃ (N : ℕ) (C : ℕ → ℝ), ∀ r : ℝ, 0 < r → Nonempty (Weights K r N C) := by
  classical
  let o : LinearOrder (X n) := linearOrderOfSTO WellOrderingRel
  obtain ⟨N,hN⟩ := overlap n
  choose C hC using piece_bound n N
  refine ⟨N,C,?_⟩
  intro r hr
  obtain ⟨s,hK,hs,hh⟩ := exists_net K hc hr
  let before := fun a => s.filter fun b => @LT.lt (X n) o.toLT b a
  refine ⟨⟨s,hK,fun a => piece r a (before a),
    fun a _ => piece_smooth _ _ _,fun a _ => piece_nonneg _ _ _,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨a,ha,had⟩ := hh x hx
    have hz : (∏ b ∈ s, (1 - bump r b x)) = 0 :=
      Finset.prod_eq_zero ha (sub_eq_zero.mpr (bump_one hr had).symm)
    rw [Finset.prod_one_sub_ordered s (fun b => bump r b x)] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro k a _ x
    refine hC k hr x a _ (le_trans (Finset.card_le_card ?_) (hN hr hs x))
    intro b hb
    obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,hx⟩
  · intro x
    refine ⟨s.filter fun a => dist x a ≤ 4*r,Finset.filter_subset _ _,hN hr hs x,
      fun a ha => (Finset.mem_filter.mp ha).2,?_⟩
    intro a ha hn
    exact piece_zero hr (lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩))) _

end HarnackFlows.Invariant.Whitney
