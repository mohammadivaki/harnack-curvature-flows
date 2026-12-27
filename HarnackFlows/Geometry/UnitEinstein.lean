import HarnackFlows.Harnack.PrincipalEvolution

/-!
# Scalar curvature of a unit spaceform
-/

open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace HarnackFlows

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

/-- In dimension $n+1$ the scalar curvature is $n(n+1)$. -/
theorem HasConstSectCurv.einstein_one (h : HasConstSectCurv gN 1)
    (hp : ∀ (y : N) (v : TangentSpace IN y), v ≠ 0 → 0 < gN y v v)
    {n : ℕ} (hd : Module.finrank ℝ EN = n+1) :
    IsRiemannianLocallySymmetricEinsteinNonneg gN ((n : ℝ) * (n + 1)) n := by
  have hn (y : N) (v : TangentSpace IN y) : 0 ≤ gN y v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hp y v hv).le
  simpa only [mul_one] using h.isRiemannianLocallySymmetricEinsteinNonneg zero_le_one hn hd

end HarnackFlows

