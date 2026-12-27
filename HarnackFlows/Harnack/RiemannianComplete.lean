import HarnackFlows.Geometry.Myers
import HarnackFlows.Harnack.PrincipalSpeed

/-!
# Theorem 5.5 on a complete connected hypersurface

Apply Bonnet–Myers to a time slice of (1.1) before taking a spatial
minimum. This also proves the Riemannian part of Theorem 1.7 on a
complete connected hypersurface in the original parametrization.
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
  [I.Boundaryless] [PreconnectedSpace M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ}

namespace NormalStaticFlow

variable (x : NormalStaticFlow I M gN) (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

/-- The hypersurface in the labels of (1.1). -/
def surface : Hypersurface I M gN where
  codim := hd
  T := x.T
  hT := x.hT
  σ := x.σ
  hσ := x.hσ
  x := x.x
  hx_sm := fun q _ => x.hx_sm q
  ν := x.ν
  hν_sm := fun q _ => x.hν_sm q
  hν_unit := x.hν_unit
  hν_orth := x.hν_orth
  spacelike := fun q ht v hv => (x.hg_pos q.2 ht q.1 v hv).trans_eq (x.hgMetric_eq q.2 ht q.1 v v)
  hh_pos := x.hh_pos

variable {F : OperatorCurvatureFn n (posCone n)} {p : ℝ} {A : ParallelWeight gN}

theorem theorem_5_5_complete (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A)
    (hn : 2 ≤ n) (hc : HasConstSectCurv gN 1) (hσ : x.σ = 1)
    (hM : (x.surface hd).Complete) (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ t * x.u y t + p / (p + 1) := by
  let _ := (x.surface hd).compactSpace_of_complete (h.dimension.symm ▸ hn) hc hσ hM
  let L := h.flow ht contMDiff_const (.inr ⟨rfl,hc⟩)
  exact L.theorem_5_5_riem_spaceform hc isCompact_univ
    (fun z _ _ => ⟨z,mem_univ _,rfl⟩) hσ hp hp₁ rfl hF y t ht

end NormalStaticFlow

namespace Hypersurface

variable {D : Hypersurface I M gN} {F : PrincipalSpeed n} {p : ℝ} {A : UnitWeight gN}

/-- Theorem 1.7(i) with completeness in place of compactness. -/
theorem theorem_1_7_riemannian_complete
    (h : D.PrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hn : 2 ≤ n) (hc : HasConstSectCurv gN 1) (hσ : D.σ = 1) (hM : D.Complete)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t + p / ((p + 1) * t) * D.f y t := by
  let _ := D.compactSpace_of_complete (h.dimension.symm ▸ hn) hc hσ hM
  exact theorem_1_7_principal h hc hp hp₁ hF (Or.inl hσ) y t ht

end Hypersurface

end HarnackFlows
