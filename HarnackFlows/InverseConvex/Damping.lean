import HarnackFlows.InverseConvex.Algebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar equations for the coefficients

For each $a≥0$ the solution with zero initial value of $w' + a w = f$
satisfies both $‖w‖ ≤ T ‖f‖$ and $a ‖w‖ ≤ ‖f‖$. The second bound
controls the unbounded diagonal part of the spatial operator.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


open intervalIntegral

def clip : ℝ → Time := projIcc 0 T T_pos.le

theorem clip_continuous : Continuous clip := continuous_projIcc

@[simp] theorem clip_coe (t : Time) : clip t = t := projIcc_of_mem _ t.property

def extend (f : Coeff) (t : ℝ) : ℝ := f (clip t)

theorem extend_continuous (f : Coeff) : Continuous (extend f) :=
  f.continuous.comp clip_continuous

theorem extend_bound (f : Coeff) (t : ℝ) : ‖extend f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

def source (a : ℝ) (f : Coeff) (t : ℝ) := Real.exp (a*t) * extend f t

theorem source_continuous (a : ℝ) (f : Coeff) : Continuous (source a f) :=
  (continuous_const.mul continuous_id).rexp.mul (extend_continuous f)

def solve (a : ℝ) (f : Coeff) (t : ℝ) :=
  Real.exp (-(a*t)) * ∫ s in (0:ℝ)..t, source a f s

theorem solve_zero (a : ℝ) (f : Coeff) : solve a f 0 = 0 := by simp [solve]

theorem solve_deriv (a : ℝ) (f : Coeff) (t : ℝ) :
    HasDerivAt (solve a f) (extend f t - a * solve a f t) t := by
  have hc := source_continuous a f
  have hd := integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he := ((hasDerivAt_id' t).const_mul a).neg.exp
  convert! he.mul hd using 1
  simp only [source, solve]
  have h : Real.exp (-(a*t)) * Real.exp (a*t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -(extend f t) * h

def damp (a : ℝ) (f : Coeff) : Coeff :=
  ⟨fun t => solve a f t,
    (continuous_iff_continuousAt.mpr fun t => (solve_deriv a f t).continuousAt).comp
      continuous_subtypeVal⟩

theorem damp_sub (a : ℝ) (f g : Coeff) : damp a (f-g) = damp a f - damp a g := by
  ext t
  change solve a (f-g) t = solve a f t - solve a g t
  have hsg : source a (f-g) = fun s => source a f s - source a g s := by
    funext x
    simp [source, extend, mul_sub]
  rw [solve, hsg, integral_sub ((source_continuous a f).intervalIntegrable _ _)
    ((source_continuous a g).intervalIntegrable _ _), mul_sub]
  rfl

theorem damp_norm {a : ℝ} (ha : 0 ≤ a) (f : Coeff) : ‖damp a f‖ ≤ T * ‖f‖ := by
  refine ((damp a f).norm_le (mul_nonneg T_pos.le (norm_nonneg _))).mpr fun t => ?_
  change ‖solve a f t‖ ≤ _
  rw [solve, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hi : ‖∫ s in (0:ℝ)..t.val, source a f s‖ ≤ Real.exp (a*t.val) * ‖f‖ * |t.val-0| := by
    apply norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le t.property.1] at hs
    rw [source, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha))
      (extend_bound f s) (norm_nonneg _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul, sub_zero, abs_of_nonneg t.property.1, mul_comm]
  exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)

theorem scaled_bound {a : ℝ} (ha : 0 ≤ a) (f : Coeff) (t : Time) :
    ‖a * solve a f t‖ ≤ ‖f‖ := by
  let g : ℝ → ℝ := fun s => a * Real.exp (a*s) * ‖f‖
  have hc : Continuous g := (continuous_const.mul
    (continuous_const.mul continuous_id).rexp).mul continuous_const
  have hi : ∫ s in (0:ℝ)..t.val, g s = Real.exp (a*t.val) * ‖f‖ - Real.exp (a*0) * ‖f‖ := by
    refine integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (a*s) * ‖f‖)
      (fun s _ => ?_) (hc.intervalIntegrable _ _)
    convert (((hasDerivAt_id' s).const_mul a).exp.mul_const ‖f‖) using 1
    unfold g
    ring
  have hb : ‖∫ s in (0:ℝ)..t.val, a * source a f s‖ ≤ Real.exp (a*t.val) * ‖f‖ := by
    refine (norm_integral_le_integral_norm t.property.1).trans ?_
    have hca := (continuous_const (y := a) |>.mul (source_continuous a f)).norm
    refine (integral_mono_on t.property.1 (hca.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) ?_).trans (hi.le.trans (sub_le_self _
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))))
    intro s _
    unfold source g
    rw [Pi.mul_apply, ← mul_assoc, norm_mul, Real.norm_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (extend_bound f s) (mul_nonneg ha (Real.exp_pos _).le)
  rw [solve, mul_left_comm, ← integral_const_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem damp_scaled {a : ℝ} (ha : 0 ≤ a) (f : Coeff) : a * ‖damp a f‖ ≤ ‖f‖ := by
  have hh : ‖a • damp a f‖ ≤ ‖f‖ := by
    refine ((a • damp a f).norm_le (norm_nonneg f)).mpr fun t => ?_
    exact scaled_bound ha f t
  rwa [norm_smul, Real.norm_of_nonneg ha] at hh

def primitive (f : Coeff) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, extend f s

theorem primitive_zero (f : Coeff) : primitive f 0 = 0 := by simp [primitive]

theorem primitive_deriv (f : Coeff) (t : ℝ) :
    HasDerivAt (primitive f) (extend f t) t := by
  have hc := extend_continuous f
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem primitive_bound (f : Coeff) (t : ℝ) : ‖primitive f t‖ ≤ ‖f‖ * |t| := by
  simpa [primitive] using
    (norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := extend f)
      (fun s _ => extend_bound f s))

theorem primitive_damped (a : ℝ) (f : Coeff) (t : Time) :
    primitive (f - a • damp a f) t = damp a f t := by
  have hd : ∀ s ∈ uIcc 0 t.val, HasDerivAt (solve a f) (extend (f - a • damp a f) s) s := by
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hu : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.property.2⟩
    convert! solve_deriv a f s using 1
    unfold extend clip
    rw [projIcc_of_mem _ hu]
    rfl
  rw [primitive, integral_eq_sub_of_hasDerivAt hd
    ((extend_continuous _).intervalIntegrable _ _), solve_zero, sub_zero]
  rfl


end HarnackFlows.InverseConvex
