import HarnackFlows.Critical.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv

/-!
# A smooth concave minimum

We integrate a decreasing smooth step function. The resulting function
agrees with the identity up to 1 and is constant from 21/20 onwards.
The perspective of this function will combine the two supporting planes.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical


def slope (t : ℝ) : ℝ := 1 - Real.smoothTransition (20 * (t - 1))

def cap (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, slope t

theorem slope_smooth : ContDiff ℝ ∞ slope :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem cap_hasDeriv (x : ℝ) : HasDerivAt cap (slope x) x :=
  intervalIntegral.integral_hasDerivAt_right (slope_smooth.continuous.intervalIntegrable _ _)
    slope_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    slope_smooth.continuous.continuousAt

theorem cap_smooth : ContDiff ℝ ∞ cap := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (cap_hasDeriv x).differentiableAt,?_⟩
  rw [show deriv cap = slope from funext fun x => (cap_hasDeriv x).deriv]
  exact slope_smooth

theorem slope_anti : Antitone slope := by
  intro x y h
  exact sub_le_sub_left (Real.smoothTransition.monotone (show 20*(x-1) ≤ 20*(y-1) by linarith)) 1

theorem slope_nn (x : ℝ) : 0 ≤ slope x := sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem slope_one {x : ℝ} (hx : x ≤ 1) : slope x = 1 := by
  unfold slope
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem slope_zero {x : ℝ} (hx : 21/20 ≤ x) : slope x = 0 := by
  unfold slope
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem cap_mono : Monotone cap := by
  apply monotone_of_deriv_nonneg (fun x => (cap_hasDeriv x).differentiableAt)
  intro x
  rw [(cap_hasDeriv x).deriv]
  exact slope_nn _

theorem cap_support (x y : ℝ) : cap y ≤ cap x + slope x * (y - x) := by
  have hd : Differentiable ℝ cap := fun t => (cap_hasDeriv t).differentiableAt
  rcases le_total x y with h|h
  · have hh := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
      hd.differentiableOn (C := slope x) (fun u hu => by
        rw [(cap_hasDeriv u).deriv]
        exact slope_anti (interior_subset hu).1) x (left_mem_Icc.mpr h) y (right_mem_Icc.mpr h) h
    linarith
  · have hh := (convex_Icc y x).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
      hd.differentiableOn (C := slope x) (fun u hu => by
        rw [(cap_hasDeriv u).deriv]
        exact slope_anti (interior_subset hu).2) y (left_mem_Icc.mpr h) x (right_mem_Icc.mpr h) h
    linarith

theorem cap_zero : cap 0 = 0 := by simp [cap]

theorem cap_eq {x : ℝ} (hx : x ≤ 1) : cap x = x := by
  have h := cap_support x 0
  have h' := cap_support 0 x
  rw [cap_zero, slope_one hx] at h
  rw [cap_zero, slope_one zero_le_one] at h'
  linarith

theorem cap_const {x : ℝ} (hx : 21/20 ≤ x) : cap x = cap 2 := by
  have h := cap_support x 2
  have h' := cap_support 2 x
  rw [slope_zero hx] at h
  rw [slope_zero (by norm_num)] at h'
  linarith

theorem cap_pos {x : ℝ} (hx : 0 < x) : 0 < cap x := by
  rcases le_total x 1 with h|h
  · exact hx.trans_eq (cap_eq h).symm
  · exact (zero_lt_one.trans_eq (cap_eq le_rfl).symm).trans_le (cap_mono h)

theorem offset_nonneg (x : ℝ) : 0 ≤ cap x - x * slope x := by
  have h := cap_support x 0
  rw [cap_zero] at h
  linarith

end HarnackFlows.Critical
