import HarnackFlows.Curvature.InvariantTaylorBound
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Comparing derivatives of Taylor polynomials in the power sums

Differentiating in the polynomial variable lowers both degrees by one.
For each coordinate we apply the comparison estimate to the corresponding
derivative of the symmetric function.
-/

open Filter Set Function Topology Finset
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Sym

variable {n : ℕ}

private def coordForm (i : Fin n) : ℝ →L[ℝ] (Tuple n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj i)

/-- The derivative of the difference in the power sum variable. -/
private theorem derivative_diff (f : Sym n) (j k : ℕ) (x y : Tuple n) :
    fderiv ℝ (fun z => f.poly (j+1) x z - f.poly (k+1) y z) =
      fun z => ∑ i, coordForm i ((f.D i).poly j x z - (f.D i).poly k y z) := by
  funext z
  rw [fderiv_fun_sub ((f.poly_var _ x).differentiable (by simp) z)
    ((f.poly_var _ y).differentiable (by simp) z)]
  ext v
  rw [FunLike.coe_sub, Pi.sub_apply, f.var_derivative, f.var_derivative,
    ← Finset.sum_sub_distrib]
  let ev : (Tuple n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change _ = ev (∑ i, coordForm i ((f.D i).poly j x z - (f.D i).poly k y z))
  rw [map_sum]
  exact sum_congr rfl fun i _ => (sub_mul _ _ (v i)).symm

private theorem next_comparison (f : Sym n) (j k l : ℕ) (x y p : Tuple n) :
    ‖iteratedFDeriv ℝ (l+1) (fun z => f.poly (j+1) x z - f.poly (k+1) y z) p‖ ≤
      ∑ i, ‖coordForm i‖ *
        ‖iteratedFDeriv ℝ l (fun z => (f.D i).poly j x z - (f.D i).poly k y z) p‖ := by
  let d (i : Fin n) (z : Tuple n) := (f.D i).poly j x z - (f.D i).poly k y z
  have hd (i : Fin n) : ContDiff ℝ ∞ (d i) :=
    ((f.D i).poly_var _ _).sub ((f.D i).poly_var _ _)
  have hc (i : Fin n) (_ : i ∈ Finset.univ) :
      ContDiffAt ℝ l (coordForm i ∘ d i) p :=
    ((coordForm i).contDiff.comp ((hd i).of_le (by simp))).contDiffAt
  rw [← norm_iteratedFDeriv_fderiv, derivative_diff]
  change ‖iteratedFDeriv ℝ l (fun z => ∑ i, (coordForm i ∘ d i) z) p‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (coordForm i).norm_iteratedFDeriv_comp_left (hd i).contDiffAt (by simp)

/-- A comparison of order $m$ for the derivatives of order $l$ requires
both polynomial degrees to be at least $m+l$. -/
theorem compare_higher (f : Sym n) (R : ℝ) (hr : 0 < R)
    (m l j k : ℕ) (hj : m+l ≤ j) (hk : m+l ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y p : Tuple n, ∀ δ : ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < δ → δ ≤ 1 →
      ‖x-y‖ ≤ δ → ‖p-P n x‖ ≤ δ → ‖p-P n y‖ ≤ δ →
      ‖iteratedFDeriv ℝ l (fun z => f.poly j x z - f.poly k y z) p‖ ≤ C * δ^m := by
  induction l generalizing f j k with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using compare_value f R hr m j k hj hk
  | succ l ih =>
    obtain _ | j := j
    · omega
    obtain _ | k := k
    · omega
    choose C hC hbound using fun i : Fin n => ih (f.D i) j k (by omega) (by omega)
    refine ⟨∑ i, ‖coordForm i‖ * C i, sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (hC i),?_⟩
    intro x y p δ hx hy hd h1 hxy hpx hpy
    rw [sum_mul]
    refine (next_comparison f j k l x y p).trans (sum_le_sum fun i _ => ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i x y p δ hx hy hd h1 hxy hpx hpy) (norm_nonneg _)

end HarnackFlows.Invariant.Sym

