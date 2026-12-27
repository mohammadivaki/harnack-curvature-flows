import HarnackFlows.Critical.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A comparison function for the cone of radii

The negative power mean used below is at most 5/4 times each radius.
On the ellipsoids it lies above K. Its supporting planes have all
coefficients positive, even near the boundary of the cone.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical


def mass (r : Triple) : ℝ := ∑ i : Fin 3, ((r i)⁻¹) ^ 12

def scale (s : ℝ) : ℝ := (5/4) / s ^ ((↑(12 : ℕ) : ℝ)⁻¹)

def H (r : Triple) : ℝ := scale (mass r)

variable {r s : Triple}

theorem mass_pos (hr : r ∈ cone) : 0 < mass r :=
  Finset.sum_pos (fun i _ => pow_pos (inv_pos.mpr (hr i)) _) Finset.univ_nonempty

theorem scale_pos {s : ℝ} (hs : 0 < s) : 0 < scale s :=
  div_pos (by norm_num) (Real.rpow_pos_of_pos hs _)

theorem H_pos (hr : r ∈ cone) : 0 < H r := scale_pos (mass_pos hr)

theorem mass_H (hr : r ∈ cone) : mass r * H r ^ 12 = (5/4 : ℝ)^12 := by
  rw [H, scale, div_pow, Real.rpow_inv_natCast_pow (mass_pos hr).le (by decide : 12 ≠ 0)]
  exact mul_div_cancel₀ _ (mass_pos hr).ne'

theorem H_le (hr : r ∈ cone) (i : Fin 3) : H r ≤ 5/4 * r i := by
  have hi := hr i
  have hm : (r i)⁻¹ ^ 12 ≤ mass r :=
    Finset.single_le_sum (f := fun j => (r j)⁻¹ ^ 12)
      (fun j _ => (pow_pos (inv_pos.mpr (hr j)) _).le) (Finset.mem_univ i)
  have he := mul_le_mul_of_nonneg_right hm (pow_pos (H_pos hr) 12).le
  rw [mass_H hr, ← mul_pow, inv_mul_eq_div] at he
  exact (div_le_iff₀ hi).mp ((pow_le_pow_iff_left₀ (div_pos (H_pos hr) hi).le
    (by norm_num) (by decide : 12 ≠ 0)).mp he)

theorem bernoulli_inverse {a : ℝ} (ha : 0 < a) : 13 - 12 * a ≤ a⁻¹ ^ 12 := by
  have he := one_add_mul_le_pow (a := a⁻¹ - 1) (by linarith [inv_pos.mpr ha]) 12
  rw [add_sub_cancel, show ((12:ℕ) : ℝ) = 12 by norm_num] at he
  have h : 2 ≤ a + a⁻¹ := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add, mul_inv_cancel₀ ha.ne']
    nlinarith [sq_nonneg (a - 1)]
  linarith

theorem scale_inequality {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hA : 0 < A) (hB : 0 < B) :
    13 * x⁻¹ ^ 12 - (12 * A / B) * (x⁻¹ ^ 13 * y) ≤ (B / A)^12 * y⁻¹ ^ 12 := by
  have h := mul_le_mul_of_nonneg_left (bernoulli_inverse (show 0 < A*y/(B*x) by positivity))
    (pow_pos (inv_pos.mpr hx) 12).le
  convert h using 1 <;> field_simp

theorem power_estimate (hr : r ∈ cone) (hs : s ∈ cone) :
    H s * mass r ≤ H r * ∑ i : Fin 3, (r i)⁻¹ ^ 13 * s i := by
  have ha := H_pos hr
  have hb := H_pos hs
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    scale_inequality (hr i) (hs i) ha hb
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have he : (H s / H r)^12 * mass s = mass r := by
    rw [div_pow, div_mul_eq_mul_div, mul_comm, mass_H hs, ← mass_H hr]
    exact mul_div_cancel_right₀ _ (pow_pos ha _).ne'
  change 13 * mass r - (12 * H r / H s) * (∑ i : Fin 3, (r i)⁻¹ ^ 13 * s i) ≤
    (H s / H r)^12 * mass s at h
  rw [he, div_mul_eq_mul_div] at h
  have hh : 12 * mass r ≤ 12 * H r * (∑ i : Fin 3, (r i)⁻¹ ^ 13 * s i) / H s := by linarith
  linarith [(le_div_iff₀ hb).mp hh]

theorem H_supports : PositiveSupports H := by
  intro r hr
  let w : Triple := fun i => H r / mass r * (r i)⁻¹ ^ 13
  have h := H_pos hr
  have hm := mass_pos hr
  have hw (s : Triple) : score w s = H r / mass r * ∑ i : Fin 3, (r i)⁻¹ ^ 13 * s i := by
    rw [score_apply]
    simp [w, Fin.sum_univ_succ, mul_add, mul_assoc, add_assoc]
  refine ⟨w,fun i => mul_pos (div_pos h hm) (pow_pos (inv_pos.mpr (hr i)) _), ?_, ?_⟩
  · rw [hw]
    have he : ∀ i, (r i)⁻¹ ^ 13 * r i = (r i)⁻¹ ^ 12 := by
      intro i
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ (hr i).ne', mul_one]
    simp_rw [he]
    exact div_mul_cancel₀ _ hm.ne'
  · intro s hs
    rw [hw, div_mul_eq_mul_div, le_div_iff₀ hm]
    exact power_estimate hr hs

theorem special_mem {u : ℝ} (hu : 1 ≤ u) : ![u,1,1] ∈ cone :=
  cone_iff.mpr ⟨lt_of_lt_of_le zero_lt_one hu,one_pos,one_pos⟩

theorem H_special {u : ℝ} (hu : 1 ≤ u) : (10/9:ℝ) ≤ H ![u,1,1] := by
  have hr := special_mem hu
  have hm : mass ![u,1,1] ≤ 3 := by
    have hup : 0 < u := by linarith
    have he := pow_le_pow_left₀ (inv_pos.mpr hup).le (inv_le_one_of_one_le₀ hu) 12
    norm_num [mass, Fin.sum_univ_succ]
    norm_num at he
    linarith
  apply (pow_le_pow_iff_left₀ (by norm_num) (H_pos hr).le (by decide : 12 ≠ 0)).mp
  apply (mul_le_mul_iff_right₀ (mass_pos hr)).mp
  rw [mass_H hr]
  exact (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ (10/9:ℝ)^12)).trans (by norm_num)

end HarnackFlows.Critical
