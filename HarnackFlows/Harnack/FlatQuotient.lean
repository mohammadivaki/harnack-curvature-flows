import HarnackFlows.Harnack.CompactQuotient
import HarnackFlows.Harnack.Symmetry

/-!
# Theorem 1.1 on a compact quotient

Each fiber of the projection lies in an orbit of ambient symmetries.
Compactness of the quotient implies the existence of a compact set of
representatives. The symmetries act on the immersion and its normal in (1.2).
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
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
  {x : InteriorFamily I M gN}
  {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] {ρ : M → Q}
  {n : ℕ} {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ} {A : ParallelWeight gN}

/-- Quotient projection together with the action of its symmetries on the motion. -/
structure CompactQuotient (x : InteriorFamily I M gN) (ρ : M → Q) : Prop where
  openMap : IsOpenMap ρ
  onto : Surjective ρ
  lifts : ∀ y z : M, ρ y = ρ z →
    ∃ (L : M ≃ₘ^∞⟮I, I⟯ M) (B : N → N), L y = z ∧ x.OrientedSymmetry L B

omit [BoundarylessManifold I M] [T2Space N] in
theorem CompactQuotient.representatives (hQ : x.CompactQuotient ρ) (hx : x.Standard) :
    ∃ K : Set M, x.CompactRepresentatives K := by
  apply representatives_of_quotient hQ.openMap hQ.onto
  intro y z h
  obtain ⟨L, B, he, hs⟩ := hQ.lifts y z h
  exact ⟨L, he, hs.preservesFlowData hx⟩

/-- The signed support function case. -/
theorem theorem_1_1_quotient (hx : x.Standard) (hQ : x.CompactQuotient ρ) (X : x.Position)
    (h : x.SpeedLaw F p φ X.support A) (hflat : IsFlatMetric gN)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (X.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := X.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Q else Q ≤ 0 := by
  obtain ⟨D, hD⟩ := hQ.representatives hx
  exact theorem_1_1_cocompact hx hD X h hflat hφ hφ₂ hF y t ht

/-- The case of constant support weight, including translational symmetries. -/
theorem theorem_1_1_flat_quotient (hx : x.Standard) (hQ : x.CompactQuotient ρ)
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Q := deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) +
      p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Q else Q ≤ 0 := by
  obtain ⟨D, hD⟩ := hQ.representatives hx
  exact theorem_1_1_flat hx hD h hflat hF y t ht

/-- Monotonicity of the critical ratio on a compact quotient. -/
theorem theorem_1_1_critical_quotient [Nonempty M] (hx : x.Standard)
    (hQ : x.CompactQuotient ρ)
    (h : x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) A) (hflat : IsFlatMetric gN)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) := by
  obtain ⟨D, hD⟩ := hQ.representatives hx
  exact theorem_1_1_critical_cocompact hx hD h hflat ht₁ ht₁₂ ht₂

end HarnackFlows.InteriorFamily
