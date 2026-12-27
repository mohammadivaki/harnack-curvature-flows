import HarnackFlows.Critical.PowerMean
import HarnackFlows.Critical.SmoothMinimum

/-!
# An inverse concave speed for the critical exponent

The function G on the cone of radii is the perspective of `cap` evaluated
at K and H. It is concave, homogeneous and agrees with K on the ellipsoids.
Near the locus of degenerate triangles it is a constant multiple of H.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical


def G (r : Triple) := H r * cap (K r / H r)

variable {r s : Triple}

theorem ratio_large (hr : r ∈ cone) (ht : T r ≤ 0) : 21/20 < K r / H r := by
  obtain ⟨i,hi⟩ := K_line hr ht
  rw [lt_div_iff₀ (H_pos hr), hi]
  linarith [H_le hr i, hr i]

theorem G_line (hr : r ∈ cone) (ht : T r ≤ 0) : G r = H r * cap 2 := by
  rw [G, cap_const (ratio_large hr ht).le]

theorem G_majorant (hs : s ∈ cone) (z : ℝ) :
    G s ≤ slope z * K s + (cap z - z * slope z) * H s := by
  have hh := H_pos hs
  refine (mul_le_mul_of_nonneg_left (cap_support z (K s / H s)) hh.le).trans_eq ?_
  field_simp
  ring

theorem G_contact (hr : r ∈ cone) :
    let z := K r / H r
    slope z * K r + (cap z - z * slope z) * H r = G r := by
  intro z
  have hh := H_pos hr
  unfold G
  rw [sub_mul, mul_assoc z, mul_left_comm z, show z * H r = K r from div_mul_cancel₀ _ hh.ne']
  ring

theorem score_mix (a b : ℝ) (u v r : Triple) :
    score (a • u + b • v) r = a * score u r + b * score v r := by
  simp only [score_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem G_supports : PositiveSupports G := by
  intro r hr
  obtain ⟨u, ⟨hu, hK⟩, hpos⟩ := K_supports hr
  obtain ⟨v, hv, he, hH⟩ := H_supports r hr
  let z := K r / H r
  let a := slope z
  let b := cap z - z * a
  have ha : 0 ≤ a := slope_nn z
  have hb : 0 ≤ b := offset_nonneg z
  refine ⟨a • u + b • v, ?_, ?_, ?_⟩
  · intro i
    change 0 < a * u i + b * v i
    rcases ha.eq_or_lt with hz|hz
    · have hbn : 0 < b := by
        unfold b
        rw [← hz, mul_zero, sub_zero]
        exact cap_pos (div_pos (K_pos hr) (H_pos hr))
      rw [← hz, zero_mul, zero_add]
      exact mul_pos hbn (hv i)
    · have ht : 0 < T r := by
        by_contra! h
        exact hz.ne' (slope_zero (ratio_large hr h).le)
      exact add_pos_of_pos_of_nonneg (mul_pos hz (hpos ht i)) (mul_nonneg hb (hv i).le)
  · rw [score_mix, hu, he]
    exact G_contact hr
  · intro s hs
    rw [score_mix]
    exact (G_majorant hs z).trans (add_le_add (mul_le_mul_of_nonneg_left (hK s hs) ha)
      (mul_le_mul_of_nonneg_left (hH s hs) hb))

theorem G_special {u : ℝ} (hu : 1 ≤ u) (hv : u ≤ 3/2) :
    G ![u,1,1] = 4/3 - 1/(3*u) := by
  have hr := special_mem hu
  have h : K ![u,1,1] ≤ H ![u,1,1] := by
    refine le_trans ?_ (H_special hu)
    rw [K_special hu]
    have h₀ : 2/9 ≤ 1/(3*u) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  rw [G, cap_eq ((div_le_iff₀ (H_pos hr)).mpr (by rwa [one_mul])), mul_div_cancel₀ _
    (H_pos hr).ne', K_special hu]

end HarnackFlows.Critical
