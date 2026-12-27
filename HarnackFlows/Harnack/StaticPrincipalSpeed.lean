import HarnackFlows.Harnack.PrincipalSpeed
import HarnackFlows.Harnack.OpenStatic

/-!
# The scalar speed law for equation (1.1)

We use the principal curvatures of the immersion and the weight on the unit
bundle. The sign of the prescribed speed implies regularity of the affine
metric. The operator representation follows from §2.
-/

open Bundle Filter Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ}

namespace Hypersurface

/-- The velocity and speed in (1.1) for the space forms of §5. -/
structure StaticPrincipalFlow (D : Hypersurface I M gN) (F : PrincipalSpeed n) (p : ℝ)
    (φ : ℝ → ℝ) (s : M × ℝ → ℝ) (A : UnitWeight gN) : Prop where
  dimension : Module.finrank ℝ E = n
  ne : p ≠ 0
  smooth : ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T → ContDiffAt ℝ ∞ φ (s q)
  support_pos : ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T → 0 < φ (s q)
  motion : ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
    D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q - D.dx q (D.V q.1 q.2)
  speed : ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ), κ ∈ posCone n →
      (∀ i j, D.first q (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, D.W q (e i) = κ i • e i) →
      D.f q.1 q.2 = realSgn p * (φ (s q) * A.value ⟨D.x q,D.ν q⟩) * F.Φ κ ^ p

variable {D : Hypersurface I M gN} {F : PrincipalSpeed n} {p : ℝ} {A : UnitWeight gN}
  {φ : ℝ → ℝ} {s : M × ℝ → ℝ}

omit [BoundarylessManifold I M] in
theorem StaticPrincipalFlow.regular (h : D.StaticPrincipalFlow F p φ s A) : D.RegularSpeed := by
  intro y t ht
  obtain ⟨e,κ,hκ,ho,hw⟩ := D.frame (q := (y,t)) h.dimension ht
  have hu : Transport.UnitVector gN ⟨D.x (y,t),D.ν (y,t)⟩ := by
    change |gN (D.x (y,t)) (D.ν (y,t)) (D.ν (y,t))| = 1
    rw [D.hν_unit (y,t) ht, ← Real.sqrt_sq_eq_abs, D.hσ, Real.sqrt_one]
  rw [h.speed (y,t) ht e κ hκ ho hw]
  exact mul_ne_zero (mul_ne_zero (realSgn_ne_zero p)
    (mul_pos (h.support_pos _ ht) (A.pos _ hu)).ne') (Real.rpow_pos_of_pos (F.pos _ hκ) p).ne'

omit [BoundarylessManifold I M] in
theorem StaticPrincipalFlow.law (h : D.StaticPrincipalFlow F p φ s A) :
    (D.toInterior h.regular).SpeedLaw F.op p φ s A.toParallelWeight := by
  refine InteriorFamily.SpeedLaw.ofUnit (D.toInterior h.regular) A
    h.dimension F.op_pos F.op_mono F.op_hom h.ne h.smooth h.support_pos ?_
  intro y t ht e κ ho hw
  change ∀ i j, D.first (y,t) (e i) (e j) = if i = j then 1 else 0 at ho
  change ∀ i, D.W (y,t) (e i) = κ i • e i at hw
  have hk : κ ∈ posCone n := by
    intro i
    have hu := D.second_pos (q := (y,t)) ht (e i) (e.ne_zero i)
    rw [← D.first_W (q := (y,t)) ht, hw i, map_smul] at hu
    change 0 < κ i * D.first (y,t) (e i) (e i) at hu
    rw [ho i i,ite_eq_left rfl,mul_one] at hu
    exact hu
  rw [F.op_eq hk]
  exact h.speed (y,t) ht e κ hk ho hw

end Hypersurface
end HarnackFlows
