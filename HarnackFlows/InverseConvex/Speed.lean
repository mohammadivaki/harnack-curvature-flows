import HarnackFlows.Critical.Support

/-!
# An inverse convex speed on the positive cone in dimension three

For principal radii $r_i$, let $s=∑ r_i$ and $q=∑ r_i^2$.
The dual function $7s/24+q/(8s)$ has supporting planes from below
with strictly positive coefficients. In terms of the principal
curvatures, $s$ and $q$ depend only on the first three power sums.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex

open Critical

namespace Radii

def total (r : Triple) := r 0 + r 1 + r 2
def squares (r : Triple) := (r 0)^2 + (r 1)^2 + (r 2)^2

def value (r : Triple) := 7/24 * total r + squares r / (8 * total r)

variable {r s : Triple}

theorem total_pos (hr : r ∈ cone) : 0 < total r :=
  add_pos (add_pos (hr 0) (hr 1)) (hr 2)

theorem squares_le (hr : r ∈ cone) : squares r ≤ (total r)^2 := by
  unfold squares total
  nlinarith [mul_pos (hr 0) (hr 1), mul_pos (hr 1) (hr 2), mul_pos (hr 0) (hr 2)]

theorem value_pos (hr : r ∈ cone) : 0 < value r := by
  have := total_pos hr
  unfold value squares
  positivity

theorem value_hom (hr : r ∈ cone) {c : ℝ} (hc : 0 < c) : value (c • r) = c * value r := by
  have hs : total (c • r) = c * total r := by simp [total, mul_add]
  have hq : squares (c • r) = c^2 * squares r := by simp [squares, mul_add, mul_pow]
  rw [value, hs, hq, value]
  have := total_pos hr
  field_simp

def normalize (r : Triple) : Triple := fun i => r i / total r

theorem normalize_pos (hr : r ∈ cone) : normalize r ∈ cone :=
  fun i => div_pos (hr i) (total_pos hr)

theorem normalize_total (hr : r ∈ cone) : total (normalize r) = 1 := by
  unfold total normalize
  rw [← add_div, ← add_div]
  exact div_self (total_pos hr).ne'

def coeff (p : Triple) : Triple :=
  fun i => 7/24 + (2 * p i - squares p) / 8

theorem coeff_pos (hr : r ∈ cone) : coeff (normalize r) ∈ cone := by
  intro i
  have hs := squares_le (normalize_pos hr)
  rw [normalize_total hr] at hs
  unfold coeff
  linarith [normalize_pos hr i]

theorem distance (p : Triple) (hs : s ∈ cone) :
    value s - score (coeff p) s =
    ((s 0 - total s * p 0)^2 + (s 1 - total s * p 1)^2 + (s 2 - total s * p 2)^2) /
      (8 * total s) := by
  have h := total_pos hs
  rw [value, score_apply]
  field_simp
  unfold coeff squares total
  ring

theorem plane_le (p : Triple) (hs : s ∈ cone) : score (coeff p) s ≤ value s := by
  rw [← sub_nonneg, distance p hs]
  have := total_pos hs
  positivity

theorem plane_eq (hr : r ∈ cone) : score (coeff (normalize r)) r = value r := by
  have hi (i : Fin 3) : total r * normalize r i = r i := by
    exact mul_div_cancel₀ _ (total_pos hr).ne'
  apply Eq.symm
  rw [← sub_eq_zero, distance _ hr]
  simp [hi]

end Radii

namespace PowerSums

def product (p : Triple) : ℝ := ((p 0)^3 - 3 * p 0 * p 1 + 2 * p 2) / 6
def first (p : Triple) : ℝ := ((p 0)^2 - p 1) / (2 * product p)
def second (p : Triple) : ℝ := (first p)^2 - 2 * p 0 / product p
def combined (p : Triple) : ℝ := 7/24 * first p + second p / (8 * first p)

variable {r p : Triple}

theorem sums (r : Triple) :
    let p := powerSumMap 3 r
    p 0 = r 0 + r 1 + r 2 ∧ p 1 = (r 0)^2 + (r 1)^2 + (r 2)^2 ∧
    p 2 = (r 0)^3 + (r 1)^3 + (r 2)^3 := by
  intro p
  simp [p, powerSumMap, powerSumVec, Fin.sum_univ_succ, add_assoc]

theorem product_eq (r : Triple) : product (powerSumMap 3 r) = r 0 * r 1 * r 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := sums r
  rw [product, h₁, h₂, h₃]
  ring

theorem first_eq (hr : r ∈ cone) : first (powerSumMap 3 r) = Radii.total r⁻¹ := by
  obtain ⟨h₁,h₂,_⟩ := sums r
  rw [first, product_eq, h₁, h₂, Radii.total]
  simp only [Pi.inv_apply]
  have h₀ := hr 0
  have h₁' := hr 1
  have h₂' := hr 2
  field_simp
  ring

theorem second_eq (hr : r ∈ cone) : second (powerSumMap 3 r) = Radii.squares r⁻¹ := by
  rw [second, first_eq hr, product_eq, (sums r).1, Radii.squares, Radii.total]
  simp only [Pi.inv_apply]
  have h₀ := hr 0
  have h₁ := hr 1
  have h₂ := hr 2
  field_simp
  ring

theorem combined_eq (hr : r ∈ cone) : combined (powerSumMap 3 r) = Radii.value r⁻¹ := by
  rw [combined, first_eq hr, second_eq hr, Radii.value]

theorem product_smooth : ContDiff ℝ ∞ product := by unfold product; fun_prop

theorem first_smooth (hp : product p ≠ 0) : ContDiffAt ℝ ∞ first p := by
  have hn : ContDiff ℝ ∞ (fun z : Triple => (z 0)^2 - z 1) := by fun_prop
  exact hn.contDiffAt.div (contDiffAt_const.mul product_smooth.contDiffAt)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp)

theorem second_smooth (hp : product p ≠ 0) : ContDiffAt ℝ ∞ second p :=
  ((first_smooth hp).pow 2).sub
    ((contDiffAt_const.mul (contDiff_apply ℝ _ 0).contDiffAt).div
      product_smooth.contDiffAt hp)

theorem combined_smooth (hp : product p ≠ 0) (hf : first p ≠ 0) :
    ContDiffAt ℝ ∞ combined p :=
  (contDiffAt_const.mul (first_smooth hp)).add
    ((second_smooth hp).div (contDiffAt_const.mul (first_smooth hp))
      (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) hf))

def domain : Set Triple := {p | product p ≠ 0 ∧ first p ≠ 0 ∧ combined p ≠ 0}

theorem domain_open : IsOpen domain := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hf,hc⟩
  exact (product_smooth.continuous.continuousAt.eventually_ne hp).and
    (((first_smooth hp).continuousAt.eventually_ne hf).and
      ((combined_smooth hp hf).continuousAt.eventually_ne hc))

theorem mem_domain (hr : r ∈ cone) : powerSumMap 3 r ∈ domain := by
  refine ⟨?_,?_,?_⟩
  · rw [product_eq]
    exact (mul_pos (mul_pos (hr 0) (hr 1)) (hr 2)).ne'
  · rw [first_eq hr]
    exact (Radii.total_pos (inv_mem hr)).ne'
  · rw [combined_eq hr]
    exact (Radii.value_pos (inv_mem hr)).ne'

end PowerSums

def speed : OperatorCurvatureFn 3 (posCone 3) where
  m := 3
  ρ := fun p => (PowerSums.combined p)⁻¹
  Ω_ρ := PowerSums.domain
  isOpen_Ω_ρ := PowerSums.domain_open
  ρ_smooth := fun _ h => ((PowerSums.combined_smooth h.1 h.2.1).inv h.2.2).contDiffWithinAt
  mem_Ω_ρ := fun _ h => PowerSums.mem_domain h

variable {r : Triple}

theorem speed_eq_value (hr : r ∈ cone) : speed.Φ r = (Radii.value r⁻¹)⁻¹ :=
  congrArg Inv.inv (PowerSums.combined_eq hr)

theorem speed_pos (hr : r ∈ cone) : 0 < speed.Φ r := by
  rw [speed_eq_value hr]
  exact inv_pos.mpr (Radii.value_pos (inv_mem hr))

theorem dual_eq (hr : r ∈ cone) : speed.dualΦ r = Radii.value r := by
  change (speed.Φ r⁻¹)⁻¹ = _
  rw [speed_eq_value (inv_mem hr), inv_inv, inv_inv]

theorem dual_supports (hr : r ∈ cone) :
    ∃ w ∈ cone, score w r = speed.dualΦ r ∧ ∀ s ∈ cone, score w s ≤ speed.dualΦ s := by
  refine ⟨_,Radii.coeff_pos hr,(Radii.plane_eq hr).trans (dual_eq hr).symm,fun s hs => ?_⟩
  rw [dual_eq hs]
  exact Radii.plane_le _ hs

theorem inverse_convex : ConvexOn ℝ (posCone 3) speed.dualΦ := by
  refine ⟨convex_cone, ?_⟩
  intro r hr s hs a b ha hb hab
  obtain ⟨w, _, he, hl⟩ := dual_supports (convex_cone hr hs ha hb hab)
  rw [← he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hl r hr) ha) (mul_le_mul_of_nonneg_left (hl s hs) hb)

theorem speed_hom (hr : r ∈ cone) {c : ℝ} (hc : 0 < c) : speed.Φ (c • r) = c * speed.Φ r := by
  have he : (c • r)⁻¹ = c⁻¹ • r⁻¹ := by ext i; simp [mul_comm]
  rw [speed_eq_value (scale_mem hr hc), he, Radii.value_hom (inv_mem hr) (inv_pos.mpr hc),
    speed_eq_value hr, mul_inv, inv_inv]

theorem dual_fderiv_pos (hr : r ∈ cone) (hd : DifferentiableAt ℝ speed.dualΦ r) (i : Fin 3) :
    0 < fderiv ℝ speed.dualΦ r (Pi.single i 1) := by
  obtain ⟨w, hw, he, hl⟩ := dual_supports hr
  have hm : IsLocalMin (fun s => speed.dualΦ s - score w s) r := by
    filter_upwards [(isOpen_posCone 3).mem_nhds hr] with s hs
    exact show speed.dualΦ r - score w r ≤ speed.dualΦ s - score w s from
      (sub_eq_zero.mpr he.symm).trans_le (sub_nonneg.mpr (hl s hs))
  have hz := hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (score w).hasFDerivAt)
  rw [sub_eq_zero.mp hz, score_single]
  exact hw i

theorem speed_mono (hr : r ∈ cone) (i : Fin 3) :
    0 < fderiv ℝ speed.Φ r (Pi.single i 1) := by
  have hp := speed_pos hr
  have hd := speed.contDiffAt_dualΦ hr hr hp.ne'
  have he := dual_fderiv_pos (inv_mem hr) (hd.differentiableAt (by decide)) i
  have ht := speed.fderiv_dualΦ_single hr hr hp.ne' i
  change fderiv ℝ speed.dualΦ r⁻¹ _ = _ at ht
  rw [ht] at he
  exact pos_of_mul_pos_right (pos_of_mul_pos_left he (sq_nonneg _)) (sq_nonneg _)

theorem dual_special {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    speed.dualΦ ![m,r,r] = (r + (m-r)/3) + ((m-r)/3)^2 / (4 * (r + (m-r)/3)) := by
  have h : ![m,r,r] ∈ cone := by rw [cone_iff]; simp [hr,hm]
  rw [dual_eq h, Radii.value, Radii.total, Radii.squares]
  change 7/24 * (m + r + r) + (m^2 + r^2 + r^2) / (8 * (m + r + r)) = _
  rw [show r + (m-r)/3 = (m+r+r)/3 by ring]
  field_simp
  ring

theorem speed_special {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    (speed.Φ (![m,r,r] : Triple)⁻¹)⁻¹ =
      (r + (m-r)/3) + ((m-r)/3)^2 / (4 * (r + (m-r)/3)) :=
  dual_special hr hm

end HarnackFlows.InverseConvex

