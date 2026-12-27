import HarnackFlows.Harnack.InteriorMoser
import HarnackFlows.Harnack.Unweighted

/-!
# Power laws in the path estimate

For both signs of the speed, (1.5) is equivalent to a lower bound for
the time derivative minus the gradient term. We apply the resulting
equivalence to Theorem 1.1 for p > −1 and to Theorem 1.7.
-/

open FiberBundle Bundle CovariantDerivative Filter Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.InteriorFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : InteriorFamily I M gN)


variable [PreconnectedSpace M] {p : ℝ} {n : ℕ}

def PathEstimate (p : ℝ) : Prop :=
  ∀ y z : M, ∀ a b : ℝ, 0 < a → a < b → b < x.T →
    x.f y a ≤ (b / a) ^ (p / (p + 1)) *
      Real.exp ((if 0 < x.f y a then sInf (actionValues I x.f x.secondForm y z a b)
        else sSup (actionValues I x.f x.secondForm y z a b)) / 4) * x.f z b

omit [T2Space M] in
/-- The power law specialization of (1.5)–(1.6), including the converse. -/
theorem theorem_1_10_power (hp : p + 1 ≠ 0) :
    (∀ y, ∀ t ∈ Ioo 0 x.T,
      0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
        p / ((p + 1) * t) * x.f y t) ↔ x.PathEstimate p := by
  have hc : ContinuousOn (fun t => p / ((p + 1) * t)) (Ioo 0 x.T) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_ne_zero hp ht.1.ne')
  refine Iff.trans ?_ ((x.theorem_1_10 hc).trans ?_)
  · refine forall_congr' fun y => forall_congr' fun t => forall_congr' fun ht => ?_
    rcases (x.hf_ne y t ht).lt_or_gt with h | h
    · rw [ite_eq_right h.not_gt, div_le_iff_of_neg h, neg_mul, neg_le_iff_add_nonneg]
    · rw [ite_eq_left h, le_div_iff₀ h, neg_mul, neg_le_iff_add_nonneg]
  · unfold PathEstimate
    refine forall_congr' fun y => forall_congr' fun z => forall_congr' fun a =>
      forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab =>
        forall_congr' fun _ => ?_
    rw [exp_integral_power_law ha hab]

variable {x} {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {A : ParallelWeight gN}

/-- Moser inequality for the signed support speed in flat space. -/
theorem theorem_1_1_moser (hx : x.Standard) {D : Set M} (hK : x.CompactRepresentatives D) (X : x.Position)
    (h : x.SpeedLaw F p φ X.support A) (hflat : IsFlatMetric gN)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (X.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := X.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hp : -1 < p) (hF : ConcaveOn ℝ (posCone n) F.dualΦ) : x.PathEstimate p := by
  apply (x.theorem_1_10_power (by linarith : p + 1 ≠ 0)).mp
  intro y t ht
  simpa only [ite_eq_left hp] using
    theorem_1_1_cocompact hx hK X h hflat hφ hφ₂ (.inl ⟨hp, hF⟩) y t ht

/-- Moser inequality in both cases of Theorem 1.7. -/
theorem theorem_1_7_moser [CompactSpace M] (hx : x.Standard) (h : x.Power F p)
    (hc : HasConstSectCurv gN 1) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, x.shape (y,t) v = k • v → k ≤ 1))
    : x.PathEstimate p := by
  apply (x.theorem_1_10_power (by linarith : p + 1 ≠ 0)).mp
  exact theorem_1_7_power hx h hc hp hp₁ hF hσ

end HarnackFlows.InteriorFamily
