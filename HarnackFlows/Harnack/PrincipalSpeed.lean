import HarnackFlows.Curvature.SmoothInvariants
import HarnackFlows.Harnack.Euclidean
import HarnackFlows.Harnack.Minkowski
import HarnackFlows.Harnack.Expanding

/-!
# Harnack estimates starting from principal curvatures

In Definition 2.12 and Assumption 2.13 we may start with a smooth symmetric
function on the positive cone. We construct the operator in (2.6) and
use the original velocity equation in a principal frame.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-- Scalar hypotheses on the curvature function in Assumption 2.13. -/
structure PrincipalSpeed (n : ℕ) where
  Φ : (Fin n → ℝ) → ℝ
  smooth : ContDiffOn ℝ ∞ Φ (posCone n)
  symmetric : Invariant.SymmetricOn (posCone n) Φ
  pos : ∀ κ ∈ posCone n, 0 < Φ κ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ Φ κ (Pi.single i 1)
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → Φ (r • κ) = r * Φ κ

namespace PrincipalSpeed

variable {n : ℕ} (F : PrincipalSpeed n)

def dual (κ : Fin n → ℝ) := (F.Φ (fun i => (κ i)⁻¹))⁻¹

theorem representation :
    ∃ G : OperatorCurvatureFn n (posCone n), EqOn G.Φ F.Φ (posCone n) := by
  have h : Invariant.Stable (posCone n) := fun _ hx σ i => hx (σ i)
  obtain ⟨G,_,he,_⟩ :=
    Invariant.eq_2_5_2_6 (isOpen_posCone n) h F.symmetric F.smooth
  exact ⟨G,he⟩

def op : OperatorCurvatureFn n (posCone n) := F.representation.choose

theorem op_eq : EqOn F.op.Φ F.Φ (posCone n) := F.representation.choose_spec

theorem dual_eq : EqOn F.dual F.op.dualΦ (posCone n) := by
  intro κ hκ
  exact congrArg Inv.inv (F.op_eq (show (fun i => (κ i)⁻¹) ∈ posCone n from
    fun i => inv_pos.mpr (hκ i))).symm

theorem op_pos (κ : Fin n → ℝ) (hκ : κ ∈ posCone n) : 0 < F.op.Φ κ := by
  rw [F.op_eq hκ]; exact F.pos _ hκ

theorem op_mono (κ : Fin n → ℝ) (hκ : κ ∈ posCone n) (i : Fin n) :
    0 < fderiv ℝ F.op.Φ κ (Pi.single i 1) := by
  have h : F.op.Φ =ᶠ[𝓝 κ] F.Φ :=
    ((isOpen_posCone n).eventually_mem hκ).mono fun _ hz => F.op_eq hz
  rw [h.fderiv_eq]; exact F.mono _ hκ i

theorem op_hom (κ : Fin n → ℝ) (hκ : κ ∈ posCone n) (r : ℝ) (hr : 0 < r) :
    F.op.Φ (r • κ) = r * F.op.Φ κ := by
  have h : r • κ ∈ posCone n := fun i => mul_pos hr (hκ i)
  rw [F.op_eq h,F.op_eq hκ,F.hom κ hκ r hr]

theorem inverse_convex (h : ConvexOn ℝ (posCone n) F.dual) : InverseConvexSpeed F.op :=
  ⟨F.op_pos,F.op_mono,F.op_hom,h.congr F.dual_eq⟩

theorem transfer {p : ℝ}
    (h : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dual) ∨ (p < -1 ∧ ConvexOn ℝ (posCone n) F.dual)) :
    (-1 < p ∧ ConcaveOn ℝ (posCone n) F.op.dualΦ) ∨ (p < -1 ∧ ConvexOn ℝ (posCone n) F.op.dualΦ) :=
  h.imp (fun a => ⟨a.1,a.2.congr F.dual_eq⟩) (fun a => ⟨a.1,a.2.congr F.dual_eq⟩)

end PrincipalSpeed

namespace Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {D : Hypersurface I M gN} {q : M × ℝ} {n : ℕ}

/-- The principal frame formulation of (1.2), with no choice of an operator or its derivatives. -/
structure PrincipalFlow (D : Hypersurface I M gN) (F : PrincipalSpeed n)
    (p : ℝ) (φ : ℝ → ℝ) (s : M × ℝ → ℝ) (A : UnitWeight gN) : Prop where
  dimension : Module.finrank ℝ E = n
  ne : p ≠ 0
  smooth : ∀ z : M × ℝ, z.2 ∈ Ioo 0 D.T → ContDiffAt ℝ ∞ φ (s z)
  support_pos : ∀ z : M × ℝ, z.2 ∈ Ioo 0 D.T → 0 < φ (s z)
  equation : ∀ z : M × ℝ, z.2 ∈ Ioo 0 D.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I z.1)) (κ : Fin n → ℝ), κ ∈ posCone n →
      (∀ i j, D.first z (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, D.W z (e i) = κ i • e i) →
      D.velocity z =
        (-D.σ * (realSgn p * (φ (s z) * A.value ⟨D.x z,D.ν z⟩) * F.Φ κ ^ p)) • D.ν z

variable {F : PrincipalSpeed n} {φ : ℝ → ℝ} {s : M × ℝ → ℝ}
  {p : ℝ} {A : UnitWeight gN}

omit [BoundarylessManifold I M] [T2Space N] [T2Space M] in
theorem PrincipalFlow.operator (h : D.PrincipalFlow F p φ s A) :
    D.CurvatureFlow F.op p φ s A := by
  refine ⟨h.dimension,F.op_pos,F.op_mono,F.op_hom,h.ne,h.smooth,h.support_pos,?_⟩
  intro z hz e κ ho hw
  have hk : κ ∈ posCone n := by
    intro i
    have hu := D.second_pos (q := z) hz (e i) (e.ne_zero i)
    rw [← D.first_W hz,hw i,map_smul] at hu
    change 0 < κ i * D.first z (e i) (e i) at hu
    rw [ho i i,ite_eq_left rfl,mul_one] at hu
    exact hu
  rw [F.op_eq hk]
  exact h.equation z hz e κ hk ho hw

theorem theorem_1_7_principal [CompactSpace M] (h : D.PrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hc : HasConstSectCurv gN 1) (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : D.σ = 1 ∨ (D.σ = -1 ∧ ∀ y, ∀ t ∈ Ioo 0 D.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, D.W (y,t) v = k • v → k ≤ 1))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t + p / ((p + 1) * t) * D.f y t :=
  theorem_1_7 h.operator hc hp hp₁ (hF.congr F.op_eq.symm) hσ y t ht

end Hypersurface
end HarnackFlows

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

theorem theorem_1_1_euclidean_principal (ψ : sphere (0 : V) 1 → ℝ)
    (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (h : x.PrincipalFlow F p φ x.support (SphereWeight.unit ψ hp hs))
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, deriv φ (x.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dual) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dual))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := deriv (x.f y) t - x.gradientTerm y t + p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Z else Z ≤ 0 :=
  theorem_1_1_euclidean ψ hp hs h.operator hφ hφ₂ (F.transfer hF) y t ht

theorem theorem_1_1_euclidean_critical_principal [Nonempty M] (ψ : sphere (0 : V) 1 → ℝ)
    (hp : ∀ u, 0 < ψ u) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ)
    (h : x.PrincipalFlow F (-1) (fun _ => 1) (fun _ => 0) (SphereWeight.unit ψ hp hs))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dual →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dual →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) := by
  obtain ⟨hl, hu⟩ := theorem_1_1_euclidean_critical ψ hp hs h.operator ht₁ ht₁₂ ht₂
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

theorem theorem_1_1_minkowski_principal (A : Hyperboloid.Weight V)
    (h : x.PrincipalFlow F p φ x.support A.unit)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, 0 ≤ deriv φ (x.support (y,t)))
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := x.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dual) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dual))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    let Z := deriv (x.f y) t - x.gradientTerm y t + p / ((p + 1) * t) * x.f y t
    if -1 < p then 0 ≤ Z else Z ≤ 0 :=
  theorem_1_1_minkowski hc hG ht₀ A h.operator hφ hφ₂ (F.transfer hF) y t ht

theorem theorem_1_1_minkowski_critical_principal [Nonempty M] (A : Hyperboloid.Weight V)
    (h : x.PrincipalFlow F (-1) (fun _ => 1) (fun _ => 0) A.unit)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    (ConcaveOn ℝ (posCone n) F.dual →
      (⨆ y : M, x.ratio y t₂) ≤ ⨆ y : M, x.ratio y t₁) ∧
    (ConvexOn ℝ (posCone n) F.dual →
      (⨅ y : M, x.ratio y t₁) ≤ ⨅ y : M, x.ratio y t₂) := by
  obtain ⟨hl, hu⟩ := theorem_1_1_minkowski_critical hc hG ht₀ A h.operator ht₁ ht₁₂ ht₂
  exact ⟨fun h => hl (h.congr F.dual_eq), fun h => hu (h.congr F.dual_eq)⟩

end Hypersurface
end HarnackFlows

namespace HarnackFlows

namespace QuadricMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b)

  {n : ℕ} {F : PrincipalSpeed n} {p : ℝ}

/-- The signed speed in the paper is the negative of this expansion rate. -/
def HasPrincipalSpeed (F : PrincipalSpeed n) (p : ℝ) : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ), κ ∈ posCone n →
      (∀ i, D.dZ q (e i) = κ i • D.dX q (e i)) → D.f q.1 q.2 = F.Φ κ ^ p

theorem expanding_estimates_principal [CompactSpace M] (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = 1 ∨ (D.σ = -1 ∧ D.Horoconvex))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    (0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t) ∧
      deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  refine D.expanding_estimates he (F := F.op) ?_ (F.inverse_convex hF) hn hp₁ hp hτ hs y t ht
  intro q hq e κ hk hw
  rw [F.op_eq hk]
  exact hsp q hq e κ hk hw

/-- Theorem 1.9 on a unit sphere or in hyperbolic space. -/
theorem theorem_1_9_principal [CompactSpace M] (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = 1 ∨ (D.σ = -1 ∧ D.Horoconvex))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t :=
  (D.expanding_estimates_principal he hsp hF hn hp₁ hp hτ hs y t ht).1

/-- Theorem 5.6. -/
theorem theorem_5_6_principal [CompactSpace M] (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 :=
  (D.expanding_estimates_principal he hsp hF hn hp₁ hp hτ (Or.inl hs) y t ht).2

/-- Theorem 5.9. -/
theorem theorem_5_9_principal [CompactSpace M] (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hτ : D.τ = 1) (hs : D.σ = -1) (hh : D.Horoconvex)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 :=
  (D.expanding_estimates_principal he hsp hF hn hp₁ hp hτ (Or.inr ⟨hs, hh⟩) y t ht).2

end QuadricMotion
end HarnackFlows
