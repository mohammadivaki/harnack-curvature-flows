import HarnackFlows.InverseConvex.AxialFlow
import HarnackFlows.InverseConvex.Times
import HarnackFlows.Critical.Counterexample

/-!
# The inverse convex case at p = −1

For the speed and anisotropy constructed here the supremum of the
Harnack quantity increases between two interior times. The change
of parametrization preserves the extrema. This contradicts the
assertions on pp. 4 and 34 of the journal advance copy.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.InverseConvex.Axial

open Critical.Ellipsoid (g V y bounds equator connected orientation)
local notation "I" => 𝓡 3

def motion := flow window
def P := motion.standardParam 0

def standard : Hypersurface I Sphere3 g :=
  P.surface (motion.standardParam_smooth 0) (D window).codim

theorem standard_law :
    standard.CurvatureFlow speed (-1) (fun _ => 1) (fun _ => 0) weight :=
  P.surface_law (motion.standardParam_smooth 0) (D window).codim
    (flow_law window) weight (fun v _ ht => flow_weight window v ht)

theorem interior₁ : time₁ ∈ Ioo 0 motion.T := by
  rw [motion,flow_T]
  exact ⟨time₁_pos,time_lt.trans time₂_lt⟩

theorem interior₂ : time₂ ∈ Ioo 0 motion.T := by
  rw [motion,flow_T]
  exact ⟨time₁_pos.trans time_lt,time₂_lt⟩

theorem fixed_rise :
    (⨆ v : Sphere3, motion.u v time₁) < ⨆ v : Sphere3, motion.u v time₂ := by
  unfold motion
  simp_rw [flow_ratio window _ interior₁, flow_ratio window _ interior₂]
  exact rise

theorem standard_sup {t : ℝ} (ht : t ∈ Ioo 0 motion.T) :
    (⨆ v : Sphere3, standard.ratio v t) = ⨆ v : Sphere3, motion.u v t :=
  (iSup_congr fun v => P.surface_ratio (motion.standardParam_smooth 0)
    (D window).codim v ht).trans (P.sup_ratio ht)

theorem standard_rise :
    (⨆ v : Sphere3, standard.ratio v time₁) < ⨆ v : Sphere3, standard.ratio v time₂ := by
  rw [standard_sup interior₁,standard_sup interior₂]
  exact fixed_rise

set_option maxHeartbeats 800000 in
theorem standard_embedded (t : ℝ) : IsEmbedding (fun v => standard.x (v,t)) := by
  change IsEmbedding ((fun v => motion.x (v,t)) ∘ (P.φ t))
  exact (flow_embedded window t).comp (P.φ t).toHomeomorph.isEmbedding

theorem theorem_1_1_ii_counterexample :
    ∃ (x : Hypersurface I Sphere3 g) (F : OperatorCurvatureFn 3 (posCone 3)) (t₁ t₂ : ℝ),
      ConnectedSpace Sphere3 ∧ CompactSpace Sphere3 ∧ Nonempty (TauCeti.Manifold.Orientation I Sphere3 (Fin 3)) ∧
      x.Complete ∧ (∀ t ∈ Ioo 0 x.T, Manifold.IsSmoothEmbedding I 𝓘(ℝ,V) ∞ (fun v => x.x (v,t))) ∧
      x.CurvatureFlow F (-1) (fun _ => 1) (fun _ => 0) weight ∧
      ConvexOn ℝ (posCone 3) F.dualΦ ∧ 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < x.T ∧
      (⨆ v : Sphere3, x.ratio v t₁) < ⨆ v : Sphere3, x.ratio v t₂ :=
  ⟨standard,speed,time₁,time₂,connected,inferInstance,⟨orientation⟩,standard.complete_of_compact,
    fun t ht => standard.smoothEmbedding ht (standard_embedded t),
    standard_law,inverse_convex,time₁_pos,time_lt,interior₂.2,standard_rise⟩

/-- The same failure for (1.1) at fixed normal. -/
theorem theorem_5_3_inverse_convex_counterexample :
    ∃ (x : NormalStaticFlow I Sphere3 g) (F : OperatorCurvatureFn 3 (posCone 3)) (t₁ t₂ : ℝ),
      (∀ t ∈ Ioo 0 x.T, IsEmbedding (fun v => x.x (v,t))) ∧
      x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) parallelWeight ∧
      ConvexOn ℝ (posCone 3) F.dualΦ ∧ 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < x.T ∧
      (⨆ v : Sphere3, x.u v t₁) < ⨆ v : Sphere3, x.u v t₂ :=
  ⟨motion,speed,time₁,time₂,fun t _ => flow_embedded window t,
    flow_law window,inverse_convex,time₁_pos,time_lt,interior₂.2,fixed_rise⟩

/-- For the same solution the infimum is nondecreasing. -/
theorem corrected_monotonicity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < standard.T) :
    (⨅ v : Sphere3, standard.ratio v a) ≤ ⨅ v : Sphere3, standard.ratio v b := by
  let : Nonempty Sphere3 := ⟨equator⟩
  exact (standard.theorem_1_1_critical standard_law standard.identityQuotient
    (FlatForm.euclidean V).flat ha hab hb).2 inverse_convex


end HarnackFlows.InverseConvex.Axial
