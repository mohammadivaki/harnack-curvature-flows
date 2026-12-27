import HarnackFlows.Harnack.FlatModel
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Theorem 1.1 in Euclidean space

A smooth function on the unit sphere extends radially to the punctured
ambient space. Thus the original weight requires no extension in the data
of the theorem.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.SphereWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

open scoped InnerProductSpace
open Metric


def punctured (V : Type*) [NormedAddCommGroup V] : TopologicalSpace.Opens V :=
  ⟨{v | v ≠ 0}, isClosed_singleton.isOpen_compl⟩

omit [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = n + 1)] in
theorem radial_mem {v : V} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
  rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

def radial (v : punctured V) : sphere (0 : V) 1 :=
  ⟨‖(v : V)‖⁻¹ • (v : V), radial_mem v.property⟩

omit [FiniteDimensional ℝ V] in
theorem radial_smooth : ContMDiff 𝓘(ℝ,V) (𝓡 n) ∞ (radial (V := V)) := by
  let f := fun v : V => ‖v‖⁻¹ • v
  have h : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun w : punctured V => f w) := by
    intro w
    apply contMDiffAt_subtype_iff.mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    have hw : (w : V) ≠ 0 := w.property
    exact ((contDiffAt_id.norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id
  exact h.codRestrict_sphere (fun w => radial_mem w.property)

def extend (ψ : sphere (0 : V) 1 → ℝ) (v : V) : ℝ :=
  open Classical in
  if hv : v ≠ 0 then ψ (radial (V := V) ⟨v,hv⟩) else 0

omit [FiniteDimensional ℝ V] in
theorem extend_smooth {ψ : sphere (0 : V) 1 → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    {v : V} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (extend ψ) v := by
  have he : (fun w : punctured V => extend ψ w) = ψ ∘ radial := by
    funext w
    rw [extend, dite_eq_left (show (w : V) ≠ 0 from w.property)]
    rfl
  have h : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ) ∞ (fun w : punctured V => extend ψ w) ⟨v,hv⟩ := by
    rw [he]
    exact (hs.comp radial_smooth) _
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp h)

omit [FiniteDimensional ℝ V] in
theorem extend_eq (ψ : sphere (0 : V) 1 → ℝ) (v : sphere (0 : V) 1) :
    extend ψ v = ψ v := by
  have hv : ‖(v : V)‖ = 1 := by simp
  have hn := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero : ‖(v : V)‖ ≠ 0)
  rw [extend, dite_eq_left hn]
  exact congrArg ψ (Subtype.ext (show ‖(v : V)‖⁻¹ • (v : V) = (v : V) by rw [hv, inv_one, one_smul]))

omit [FiniteDimensional ℝ V] in
theorem norm_eq {v : V} (h : |(FlatForm.euclidean V).B v v| = 1) : ‖v‖ = 1 := by
  change |⟪v,v⟫_ℝ| = 1 at h
  rw [abs_of_nonneg real_inner_self_nonneg, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

variable {ψ : sphere (0 : V) 1 → ℝ}

omit [FiniteDimensional ℝ V] in
theorem pos (hp : ∀ u, 0 < ψ u) (v : V) (hv : |(FlatForm.euclidean V).B v v| = 1) :
    0 < extend ψ v := by
  let w : sphere (0 : V) 1 := ⟨v, by rw [mem_sphere, dist_zero_right, norm_eq hv]⟩
  exact (extend_eq ψ w).symm ▸ hp w

omit [FiniteDimensional ℝ V] in
theorem regular (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ) (v : V)
    (hv : |(FlatForm.euclidean V).B v v| = 1) :
    ∃ χ : V → ℝ, ContDiffAt ℝ ∞ χ v ∧
      ∀ᶠ u in 𝓝 v, |(FlatForm.euclidean V).B u u| = 1 → extend ψ u = χ u :=
  ⟨extend ψ, extend_smooth hs (norm_ne_zero_iff.mp (by rw [norm_eq hv]; exact one_ne_zero)),
    Eventually.of_forall fun _ _ => rfl⟩

def unit (ψ : sphere (0 : V) 1 → ℝ) (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ) :
    UnitWeight (FlatForm.euclidean V).metric :=
  (FlatForm.euclidean V).directionWeight (extend ψ) (pos hp) (regular hs)

theorem unit_apply (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (z : V) (u : sphere (0 : V) 1) : (unit ψ hp hs).value ⟨z,u.val⟩ = ψ u :=
  extend_eq ψ u

end HarnackFlows.SphereWeight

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
  {F : OperatorCurvatureFn n (posCone n)} {φ : ℝ → ℝ} {p : ℝ}
  [CompactSpace M]

/-- Theorem 1.1(i) with a smooth positive weight on the sphere. -/
theorem theorem_1_1_euclidean (ψ : sphere (0 : V) 1 → ℝ)
    (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (h : x.CurvatureFlow F p φ x.support (SphereWeight.unit ψ hp hs))
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, deriv φ (x.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := deriv (x.f y) t - x.gradientTerm y t + p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Z else Z ≤ 0 := by
  refine theorem_1_1 identityQuotient (SphereWeight.extend ψ) (SphereWeight.pos hp)
    (SphereWeight.regular hs) h ?_ hφ₂ hF y t ht
  intro z s h₀
  rw [x.euclidean_sign (q := (z,s)) h₀, one_mul]
  exact hφ z s h₀

theorem theorem_1_1_euclidean_critical [Nonempty M] (ψ : sphere (0 : V) 1 → ℝ)
    (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (h : x.CurvatureFlow F (-1) (fun _ => 1) (fun _ => 0) (SphereWeight.unit ψ hp hs))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dualΦ →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) :=
  theorem_1_1_critical h identityQuotient (FlatForm.euclidean V).flat ht₁ ht₁₂ ht₂

end HarnackFlows.Hypersurface
