import HarnackFlows.Geometry.Slices
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Distance estimates for lifted lines

A bound on the Riemannian speed in the open interval suffices.
Continuity at the endpoints extends the Lipschitz estimate to them.
-/

open Bundle Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology NNReal ENNReal

noncomputable section

namespace HarnackFlows.Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The extended distance of the given metric on the original manifold. -/
@[instance_reducible] def emetric : EMetricSpace M :=
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  EMetricSpace.ofRiemannianMetric I M

def ed (x y : M) : ℝ≥0∞ :=
  let _ := emetric g
  edist x y

theorem complete (h :
    let _ : LocallyCompactSpace H := I.locallyCompactSpace
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    CompleteSpace (WithMetric g)) :
    let _ := emetric g
    CompleteSpace M := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : EMetricSpace M := emetric g
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let _ : IsRiemannianManifold I (WithMetric g) := ⟨fun _ _ => rfl⟩
  let e : WithMetric g ≃ᵢ M := WithMetric.riemannianIsometry g
  exact e.completeSpace_iff.mp h

theorem ed_le_of_speed {γ : ℝ → M} {u v C : ℝ} (huv : u < v)
    (hc : ContinuousOn γ (Icc u v)) (hC : 0 ≤ C)
    (hs : ∀ t ∈ Ioo u v, ContMDiffAt 𝓘(ℝ) I ∞ γ t ∧
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) ≤ C ^ 2) :
    ed g (γ u) (γ v) ≤ ENNReal.ofReal (C * (v-u)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : EMetricSpace M := emetric g
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let c : ℝ≥0 := ⟨C,hC⟩
  have hl : LipschitzOnWith c γ (Ioo u v) := by
    refine TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
      (I := I) ordConnected_Ioo (fun t ht => (hs t ht).1.of_le (by simp)) ?_
    intro t ht
    apply le_of_sq_le_sq _ hC
    rw [← real_inner_self_eq_norm_sq, g.inner_riemannianBundle, Manifold.curveVelocity_apply]
    exact (hs t ht).2
  have hL : LipschitzOnWith c γ (Icc u v) := by
    rw [← closure_Ioo huv.ne] at hc ⊢
    exact hl.closure hc
  have h := hL (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le)
  rw [edist_dist,dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr huv)] at h
  rw [ENNReal.ofReal_mul hC]
  change edist (γ u) (γ v) ≤ ENNReal.ofReal (c : ℝ) * _
  rw [ENNReal.ofReal_coe_nnreal]
  exact h

end HarnackFlows.Null

