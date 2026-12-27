import HarnackFlows.InverseConvex.Ratio
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The time derivative of the Harnack quantity at the equator

The initial speed is the anisotropy $ψ$. By construction
$Lψ=1+8ε-35εy^2$, so $(Lψ)'(0)=0$. At the equator the quadratic
term in the inverse speed gives $u_t(0,0)=32ε^2$. We take time
derivatives of the speed at $t=0$ from the right.
-/

open Filter Function Set Topology

noncomputable section

namespace HarnackFlows.InverseConvex

namespace Equator

def gapY (t : ℝ) := -(2/3) * S 1 (t,0) + 2 * S 2 (t,0)
def meanY (t : ℝ) := -(5/3) * S 1 (t,0) + 2 * S 2 (t,0)

theorem gap_dy {t : ℝ} (ht : (t,0) ∈ box) :
    HasDerivAt (fun y => gap (t,y)) (gapY t) 0 := by
  have he := hasDerivAt_id' (0:ℝ)
  have ha := (S_dy 1 ht).const_mul 2
  have hb := (he.const_mul 4).mul (S_dy 2 ht)
  convert! (((he.const_sub 1).mul (ha.add hb)).div_const 3) using 1
  simp only [gapY, Pi.mul_apply, Pi.add_apply]
  ring

theorem mean_dy {t : ℝ} (ht : (t,0) ∈ box) :
    HasDerivAt (fun y => mean (t,y)) (meanY t) 0 := by
  have he := hasDerivAt_id' (0:ℝ)
  have ha := (he.const_mul 2).mul (S_dy 1 ht)
  convert! ((S_dy 0 ht).sub ha).add (gap_dy ht) using 1
  unfold meanY gapY
  ring

def curvatureY (t : ℝ) := variation (mean (t,0)) (gap (t,0)) (meanY t) (gapY t)

theorem curvature_dy {t : ℝ} (ht : (t,0) ∈ box) (hm : mean (t,0) ≠ 0) :
    HasDerivAt (fun y => curvature (t,y)) (curvatureY t) 0 := by
  have a := mean_dy ht
  have b := gap_dy ht
  convert! a.add ((b.pow 2).div (a.const_mul 4) (mul_ne_zero (by norm_num) hm)) using 1
  simp [curvatureY, variation]

theorem G1_eq (t : Time) (hm : mean (t.val,0) ≠ 0) :
    G 1 (t.val,0) = 12*ε * curvature (t.val,0) + curvatureY t.val := by
  have ht := box_mem t (y := 0) (by norm_num)
  have hc : ContinuousAt (fun y => (t.val,y)) (0:ℝ) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hn : (fun y => G 0 (t.val,y)) =ᶠ[𝓝 (0:ℝ)] fun y => ψ y * curvature (t.val,y) := by
    filter_upwards [hc (box_open.mem_nhds ht),
      ((mean_continuous ht).comp hc).eventually_ne hm] with y hy hne
    exact speed_eq t (box_y hy) hne
  have h := (G_dy 0 t.val (by norm_num : |(0:ℝ)| < 2)).unique
    (((anis_deriv 0 0).mul (curvature_dy ht hm)).congr_of_eventuallyEq hn)
  rw [h]
  simp [anis, ψ, mul_comm]

theorem origin : ((0:ℝ),(0:ℝ)) ∈ box := by norm_num [box]

theorem S_dt_initial (j : ℕ) :
    HasDerivAt (fun t => S j (t,0)) (anis j 0) 0 := by
  rw [← G_initial j (y := 0) (by norm_num)]
  exact S_dt j origin

theorem gapG_initial : gapG (0,0) = 8*ε := by
  simp [gapG, deviation, G_initial _ (y := 0) (by norm_num), anis]
  ring

theorem meanG_initial : meanG (0,0) = 1+8*ε := by
  simp [meanG, meanR, parallelR, deviation, G_initial _ (y := 0) (by norm_num), anis, ψ]
  ring

theorem gap_dt : HasDerivAt (fun t => gap (t,0)) (8*ε) 0 := by
  rw [← gapG_initial]
  exact gap_deriv origin

theorem mean_dt : HasDerivAt (fun t => mean (t,0)) (1+8*ε) 0 := by
  rw [← meanG_initial]
  exact mean_deriv origin

theorem gapY_dt : HasDerivAt gapY (12*ε) 0 := by
  convert! ((S_dt_initial 1).const_mul (-(2/3))).add
    ((S_dt_initial 2).const_mul 2) using 1
  simp [anis]
  ring

theorem meanY_dt : HasDerivAt meanY 0 0 := by
  convert! ((S_dt_initial 1).const_mul (-(5/3))).add
    ((S_dt_initial 2).const_mul 2) using 1
  simp [anis]
  ring

theorem curvature_initial : curvature (0,0) = 1 := by
  simp [curvature, mean_initial, gap_initial]

theorem curvature_dt : HasDerivAt (fun t => curvature (t,0)) (1+8*ε) 0 := by
  convert! curvature_deriv origin (by simp [mean_initial]) using 1
  simp [variation, gap_initial, meanG_initial]

theorem variation_dt {a b : ℝ → ℝ} {a' b' : ℝ}
    (ha : HasDerivWithinAt a a' (Ioi 0) 0) (hb : HasDerivWithinAt b b' (Ioi 0) 0) :
    HasDerivWithinAt (fun t => variation (mean (t,0)) (gap (t,0)) (a t) (b t))
      (a' + 4*ε*b 0) (Ioi 0) 0 := by
  have hh := (mean_dt.const_mul 4).hasDerivWithinAt (s := Ioi 0)
  have hd := gap_dt.hasDerivWithinAt (s := Ioi 0)
  have hl := (((hd.const_mul 2).mul hb).mul hh).sub ((hd.pow 2).mul (ha.const_mul 4))
  convert! ha.add (hl.div (hh.pow 2) (by norm_num [mean_initial])) using 1
  simp [gap_initial, mean_initial]
  ring

theorem curvatureY_dt : HasDerivWithinAt curvatureY 0 (Ioi 0) 0 := by
  convert! variation_dt meanY_dt.hasDerivWithinAt gapY_dt.hasDerivWithinAt using 1
  simp [gapY, S_initial, initial]

theorem mean_eventually : ∀ᶠ t in 𝓝[>] (0:ℝ), mean (t,0) ≠ 0 :=
  (mean_dt.continuousAt.eventually_ne (by simp [mean_initial])).filter_mono nhdsWithin_le_nhds

theorem G0_dt : HasDerivWithinAt (fun t => G 0 (t,0)) (1+8*ε) (Ioi 0) 0 := by
  apply curvature_dt.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [Ioc_mem_nhdsGT T_pos, mean_eventually] with t ht hm
    have h := speed_eq ⟨t,ht.1.le,ht.2⟩ (y := 0) (by norm_num) hm
    simpa [ψ] using h
  · simp [G_initial_zero (y := 0) (by norm_num), ψ, curvature_initial]

theorem G1_dt : HasDerivWithinAt (fun t => G 1 (t,0)) (12*ε*(1+8*ε)) (Ioi 0) 0 := by
  have ha := ((curvature_dt.const_mul (12*ε)).hasDerivWithinAt.add curvatureY_dt)
  rw [add_zero] at ha
  apply ha.congr_of_eventuallyEq
  · filter_upwards [Ioc_mem_nhdsGT T_pos, mean_eventually] with t ht hm
    exact G1_eq ⟨t,ht.1.le,ht.2⟩ hm
  · exact G1_eq ⟨0, le_rfl,T_pos.le⟩ (by simp [mean_initial])

theorem gapG_dt :
    HasDerivWithinAt (fun t => gapG (t,0)) (8*ε*(1+8*ε)) (Ioi 0) 0 := by
  have he : ∀ t, gapG (t,0) = (2/3) * G 1 (t,0) := by
    intro t
    simp [gapG, deviation]
    ring
  simp_rw [he]
  convert! G1_dt.const_mul (2/3) using 1
  ring

theorem meanG_dt :
    HasDerivWithinAt (fun t => meanG (t,0)) ((1+8*ε)^2) (Ioi 0) 0 := by
  have he : ∀ t, meanG (t,0) = G 0 (t,0) + gapG (t,0) := by
    intro t
    simp [meanG, meanR, parallelR, gapG]
  simp_rw [he]
  convert! G0_dt.add gapG_dt using 1
  ring

theorem u_dt : HasDerivWithinAt (fun t => u (t,0)) (32*ε^2) (Ioi 0) 0 := by
  have hd := variation_dt meanG_dt gapG_dt
  convert! hd.div curvature_dt.hasDerivWithinAt (by simp [curvature_initial]) using 1
  simp [curvature_initial, gapG_initial, variation, gap_initial, meanG_initial]
  ring

end Equator

theorem u_rise : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 + 8*ε < u (t,0) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp Equator.u_dt
  have hp : 0 < 32*ε^2 := by have := ε_pos; positivity
  filter_upwards [h.eventually (eventually_gt_nhds hp), self_mem_nhdsWithin] with t ht ht0
  have h₀ : u (0,0) = 1 + 8*ε := by
    rw [u_initial (by norm_num)]
    simp [firstL]
  rw [slope_def_field, sub_zero, h₀] at ht
  have hi := (lt_div_iff₀ (show 0 < t from ht0)).mp ht
  rw [zero_mul] at hi
  exact sub_pos.mp hi

end HarnackFlows.InverseConvex

