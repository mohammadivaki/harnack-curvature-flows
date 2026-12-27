import HarnackFlows.InverseConvex.Smooth

/-!
# The continuous extension of the Harnack quantity to the initial sphere
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def meanG (x : Pt) := meanR x.2 (G 0 x) (G 1 x) (G 2 x)
def gapG (x : Pt) := deviation x.2 (G 1 x) (G 2 x)
def variation (h d a b : ℝ) := a + (2*d*b*(4*h)-d^2*(4*a))/(4*h)^2
def u (x : Pt) := variation (mean x) (gap x) (meanG x) (gapG x) / curvature x

theorem u_initial {y : ℝ} (hy : |y| < 2) : u (0,y) = firstL y := by
  simp only [u, variation, curvature, mean_initial, gap_initial, meanG, meanR,
    parallelR, deviation, G_initial _ hy, anis, ψ, firstL]
  ring

theorem curvature_pos {x : Pt} (h : 0 < mean x) : 0 < curvature x :=
  add_pos_of_pos_of_nonneg h (div_nonneg (sq_nonneg _) (by positivity))

theorem G_pos {x : Pt} (h : x ∈ good) (hy : 0 ≤ x.2) : 0 < G 0 x := by
  rw [speed_eq_good h]
  exact mul_pos (ψ_pos hy) (curvature_pos h.2.2)

theorem mean_deriv {t y : ℝ} (h : (t,y) ∈ box) :
    HasDerivAt (fun a => mean (a,y)) (meanG (t,y)) t := by
  have hd := ((S_dt 0 h).sub ((S_dt 1 h).const_mul (2*y))).add
    (((((S_dt 1 h).const_mul 2).add ((S_dt 2 h).const_mul (4*y))).const_mul (1-y)).div_const 3)
  exact hd

theorem gap_deriv {t y : ℝ} (h : (t,y) ∈ box) :
    HasDerivAt (fun a => gap (a,y)) (gapG (t,y)) t :=
  ((((S_dt 1 h).const_mul 2).add ((S_dt 2 h).const_mul (4*y))).const_mul (1-y)).div_const 3

theorem curvature_deriv {t y : ℝ} (hb : (t,y) ∈ box) (hm : 0 < mean (t,y)) :
    HasDerivAt (fun a => curvature (a,y))
      (variation (mean (t,y)) (gap (t,y)) (meanG (t,y)) (gapG (t,y))) t := by
  have hd := mean_deriv hb
  have hh : (4:ℝ) * mean (t,y) ≠ 0 := by positivity
  convert! hd.add (((gap_deriv hb).pow 2).div (hd.const_mul 4) hh) using 1
  unfold variation
  norm_num

theorem G_time {t y : ℝ} (h : (t,y) ∈ good) :
    HasDerivAt (fun a => G 0 (a,y)) (G 0 (t,y) * u (t,y)) t := by
  have he : (fun a => G 0 (a,y)) =ᶠ[𝓝 t] fun a => ψ y * curvature (a,y) := by
    have hc : ContinuousAt (fun a => (a,y)) t := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc (good_open.mem_nhds h)] with a ha using speed_eq_good ha
  have hd := ((curvature_deriv h.1 h.2.2).const_mul (ψ y)).congr_of_eventuallyEq he
  rw [speed_eq_good h, u, mul_assoc, mul_div_cancel₀ _ (curvature_pos h.2.2).ne']
  exact hd

end HarnackFlows.InverseConvex
