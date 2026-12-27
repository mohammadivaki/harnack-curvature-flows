import HarnackFlows.Geometry.Slices
import TauCeti.Geometry.Manifold.Orientation.Sphere
import HarnackFlows.Critical.PrincipalRadii
import HarnackFlows.Harnack.StandardSurface
import HarnackFlows.Harnack.FlatModel

/-!
# The inverse concave case at p = −1

The infimum in Theorem 1.1(i) on p. 4 decreases between two interior
times for a solution in Euclidean four-space. We use `φ = ψ = 1`.
The same calculation applies to Theorem 5.3 in the parametrization
with fixed normal.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Critical

namespace Ellipsoid

open Profile

local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

local instance sphere_rank : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩

def orientation : TauCeti.Manifold.Orientation I S (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation

def weight : UnitWeight g where
  value := fun _ => 1
  pos _ _ := one_pos
  smooth _ _ := ⟨fun _ => 1,contMDiffAt_const,Eventually.of_forall fun _ _ => rfl⟩
  invariant _ _ _ _ _ _ _ _ _ _ _ := rfl

def P := flow.standardParam 0

def standard : Hypersurface I S g :=
  P.surface (flow.standardParam_smooth 0) D.codim

theorem standard_law :
    standard.CurvatureFlow speed (-1) (fun _ => 1) (fun _ => 0) weight :=
  P.surface_law (flow.standardParam_smooth 0) D.codim flow_law weight (fun _ _ _ => rfl)

set_option maxHeartbeats 800000 in
theorem standard_embedded (t : ℝ) : IsEmbedding (fun v => standard.x (v,t)) := by
  change IsEmbedding ((fun v => flow.x (v,t)) ∘ (P.φ t))
  exact (flow_embedded t).comp (P.φ t).toHomeomorph.isEmbedding

theorem standard_min {t : ℝ} (ht : t ∈ Ioo 0 standard.T) :
    (⨅ v : S, standard.ratio v t) = u (start+t) 0 :=
  (iInf_congr fun v => P.surface_ratio (flow.standardParam_smooth 0) D.codim v ht).trans
    ((P.inf_ratio ht).trans (flow_min t ht))

def time₁ : ℝ := t₁ - start
def time₂ : ℝ := t₂ - start

theorem time₁_pos : 0 < time₁ := sub_pos.mpr start_lt
theorem time_lt : time₁ < time₂ := sub_lt_sub_right t₁_lt _
theorem time₂_lt : time₂ < standard.T := sub_lt_sub_right stop_gt _
theorem mem₁ : time₁ ∈ Ioo 0 standard.T := ⟨time₁_pos,time_lt.trans time₂_lt⟩
theorem mem₂ : time₂ ∈ Ioo 0 standard.T := ⟨time₁_pos.trans time_lt,time₂_lt⟩

theorem inf₁ : (⨅ v : S, standard.ratio v time₁) = 27/29 := by
  rw [standard_min mem₁,time₁,add_sub_cancel,u_t₁]

theorem inf₂ : (⨅ v : S, standard.ratio v time₂) = 449/483 := by
  rw [standard_min mem₂,time₂,add_sub_cancel,u_t₂]

theorem drop : (⨅ v : S, standard.ratio v time₂) < ⨅ v : S, standard.ratio v time₁ := by
  rw [inf₁,inf₂]
  norm_num

theorem fixed_drop : (⨅ v : S, flow.u v time₂) < ⨅ v : S, flow.u v time₁ := by
  rw [flow_min time₂ mem₂,flow_min time₁ mem₁,time₁,time₂,add_sub_cancel,add_sub_cancel]
  exact u_drop

/-- The asserted monotonicity of the infimum in the inverse concave
case fails even for a compact, strictly convex Euclidean solution of
(1.2) with the two weights identically one. -/
theorem theorem_1_1_i_counterexample :
    ∃ (x : Hypersurface I S g) (F : OperatorCurvatureFn 3 (posCone 3)) (t₁ t₂ : ℝ),
      ConnectedSpace S ∧ CompactSpace S ∧ Nonempty (TauCeti.Manifold.Orientation I S (Fin 3)) ∧
      x.Complete ∧ (∀ t ∈ Ioo 0 x.T, Manifold.IsSmoothEmbedding I 𝓘(ℝ,V) ∞ (fun v => x.x (v,t))) ∧
      x.CurvatureFlow F (-1) (fun _ => 1) (fun _ => 0) weight ∧
      ConcaveOn ℝ (posCone 3) F.dualΦ ∧ 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < x.T ∧
      (⨅ v : S, x.ratio v t₂) < ⨅ v : S, x.ratio v t₁ :=
  ⟨standard,speed,time₁,time₂,connected,inferInstance,⟨orientation⟩,standard.complete_of_compact,
    fun t ht => standard.smoothEmbedding ht (standard_embedded t),
    standard_law,inverse_concave,time₁_pos,time_lt,time₂_lt,drop⟩

/-- The same failure for (1.1) at fixed normal. -/
theorem theorem_5_3_inverse_concave_counterexample :
    ∃ (x : NormalStaticFlow I S g) (F : OperatorCurvatureFn 3 (posCone 3)) (t₁ t₂ : ℝ),
      (∀ t ∈ Ioo 0 x.T, IsEmbedding (fun v => x.x (v,t))) ∧
      x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) (ParallelWeight.constant g 1) ∧
      ConcaveOn ℝ (posCone 3) F.dualΦ ∧ 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < x.T ∧
      (⨅ v : S, x.u v t₂) < ⨅ v : S, x.u v t₁ :=
  ⟨flow,speed,time₁,time₂,fun t _ => flow_embedded t,
    flow_law,inverse_concave,time₁_pos,time_lt,time₂_lt,fixed_drop⟩

/-- For the same solution the supremum is nonincreasing. -/
theorem corrected_monotonicity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < standard.T) :
    (⨆ v : S, standard.ratio v b) ≤ ⨆ v : S, standard.ratio v a := by
  let : Nonempty S := ⟨equator⟩
  exact (standard.theorem_1_1_critical standard_law standard.identityQuotient
    (FlatForm.euclidean V).flat ha hab hb).1 inverse_concave

end Ellipsoid

end HarnackFlows.Critical
