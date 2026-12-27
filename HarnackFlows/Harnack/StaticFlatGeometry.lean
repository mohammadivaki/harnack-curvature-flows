import HarnackFlows.Harnack.StaticPrincipalSpeed
import HarnackFlows.Harnack.OpenStaticFlat
import HarnackFlows.Harnack.OpenStaticQuotient

/-!
# Theorem 5.3 with the geometric assumptions of Theorem 1.1

We apply the maximum principle in the given parametrization (1.1).
The support function has the factor σ, so the sign of its derivative
in the hypothesis depends on the signature of the ambient space.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

open scoped InnerProductSpace
open Metric

variable {x : Hypersurface I M (FlatForm.euclidean V).metric}
  {F : PrincipalSpeed n} {φ : ℝ → ℝ} {p : ℝ}
  [CompactSpace M]

theorem theorem_5_3_euclidean (ψ : sphere (0 : V) 1 → ℝ)
    (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (h : x.StaticPrincipalFlow F p φ x.support (SphereWeight.unit ψ hp hs))
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, deriv φ (x.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dual) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dual))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := t * (deriv (x.f y) t / x.f y t) + p / (p + 1)
    if -1 < p ∧ p < 0 then Z ≤ 0 else 0 ≤ Z := by
  refine InteriorFamily.theorem_5_3 (x := x.toInterior h.regular) h.motion
    (x.position h.regular) h.law (FlatForm.euclidean V).flat isCompact_univ
    (fun z _ _ => ⟨z,mem_univ _,rfl⟩) ?_ hφ₂ (F.transfer hF) y t ht
  intro z r hr
  change x.σ * deriv φ (x.support (z,r)) ≤ 0
  rw [x.euclidean_sign (q := (z,r)) hr,one_mul]
  exact hφ z r hr

theorem theorem_5_3_euclidean_critical [Nonempty M] (ψ : sphere (0 : V) 1 → ℝ)
    (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (h : x.StaticPrincipalFlow F (-1) (fun _ => 1) (fun _ => 0) (SphereWeight.unit ψ hp hs))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dual →
      (⨆ y : M, deriv (x.f y) t₂ / x.f y t₂) ≤ ⨆ y : M, deriv (x.f y) t₁ / x.f y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dual →
      (⨅ y : M, deriv (x.f y) t₁ / x.f y t₁) ≤ ⨅ y : M, deriv (x.f y) t₂ / x.f y t₂) := by
  obtain ⟨hl, hu⟩ := InteriorFamily.theorem_5_3_critical (x := x.toInterior h.regular)
    h.motion h.law (FlatForm.euclidean V).flat isCompact_univ
    (fun z _ _ => ⟨z,mem_univ _,rfl⟩) ht₁ ht₁₂ ht₂
  exact ⟨fun h => hl (h.congr F.dual_eq), fun h => hu (h.congr F.dual_eq)⟩

end HarnackFlows.Hypersurface

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Hypersurface

variable {x : Hypersurface I M (FlatForm.minkowski V).metric}
  {n : ℕ} {F : PrincipalSpeed n} {φ : ℝ → ℝ} {p : ℝ}
  [PreconnectedSpace M] {G : Type*} [Group G] [MulAction G (ℝ × V)]
  (hc : x.Complete) (hG : ∀ g : G, x.ImageSymmetry (fun u => g • u))
  {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 x.T) [CompactSpace (Quotient (x.sliceOrbit G t₀))]

include hc hG ht₀

theorem theorem_5_3_minkowski (A : Hyperboloid.Weight V)
    (h : x.StaticPrincipalFlow F p φ x.support A.unit)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, 0 ≤ deriv φ (x.support (y,t)))
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dual) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dual))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := t * (deriv (x.f y) t / x.f y t) + p / (p + 1)
    if -1 < p ∧ p < 0 then Z ≤ 0 else 0 ≤ Z := by
  obtain ⟨K,hK,hu⟩ := static_representatives hc h.regular
    (fixedNormal_of_static h.regular h.motion) hG ht₀
  refine InteriorFamily.theorem_5_3 (x := x.toInterior h.regular) h.motion
    (x.position h.regular) h.law (FlatForm.minkowski V).flat hK hu ?_ hφ₂ (F.transfer hF) y t ht
  intro z r hr
  change x.σ * deriv φ (x.support (z,r)) ≤ 0
  rw [x.minkowski_sign (q := (z,r)) hr,neg_one_mul]
  exact neg_nonpos.mpr (hφ z r hr)

theorem theorem_5_3_minkowski_critical [Nonempty M] (A : Hyperboloid.Weight V)
    (h : x.StaticPrincipalFlow F (-1) (fun _ => 1) (fun _ => 0) A.unit)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dual →
      (⨆ y : M, deriv (x.f y) t₂ / x.f y t₂) ≤ ⨆ y : M, deriv (x.f y) t₁ / x.f y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dual →
      (⨅ y : M, deriv (x.f y) t₁ / x.f y t₁) ≤ ⨅ y : M, deriv (x.f y) t₂ / x.f y t₂) := by
  obtain ⟨K,hK,hu⟩ := static_representatives hc h.regular
    (fixedNormal_of_static h.regular h.motion) hG ht₀
  obtain ⟨hl, hu'⟩ := InteriorFamily.theorem_5_3_critical (x := x.toInterior h.regular)
    h.motion h.law (FlatForm.minkowski V).flat hK hu ht₁ ht₁₂ ht₂
  exact ⟨fun h => hl (h.congr F.dual_eq), fun h => hu' (h.congr F.dual_eq)⟩

end Hypersurface
end HarnackFlows
