import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

/-!
# Pullback of a nondegenerate metric under a change of labels

The differential is a linear equivalence at every point. Thus pulling back
the bilinear form preserves nondegeneracy in either signature.
-/

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (e : M ≃ₘ^(⊤ : ℕ∞)⟮I, I⟯ M)

/-- The pullback e* g of a smooth nondegenerate metric. -/
def pullMetric : ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨fun x => (ContinuousLinearMap.precomp ℝ (mfderiv I I e x)).comp
      ((g (e x)).comp (mfderiv I I e x)),
      fun x => contMDiffAt_bilinearForm_pullback (b := g) (f := e)
        (g.contMDiff (e x)) ((e.contMDiff x).of_le (by simp))⟩
  symm x := ⟨fun v w => g.apply_comm (e x) (mfderiv I I e x v) (mfderiv I I e x w)⟩
  nondegenerate x :=
    (g.nondegenerate (e x)).congr (e.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv

@[simp]
theorem pullMetric_apply (x : M) (v w : TangentSpace I x) :
    pullMetric g e x v w = g (e x) (mfderiv I I e x v) (mfderiv I I e x w) :=
  rfl

theorem pullMetric_isLocalIsometry : (pullMetric g e).IsLocalIsometry g e :=
  ⟨e.contMDiff, fun _ => e.isInvertible_mfderiv (by simp), fun _ _ _ => rfl⟩

end HarnackFlows
