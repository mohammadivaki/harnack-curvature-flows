import HarnackFlows.Critical.ConcaveSpeed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Representation by power sums as in (2.5)

Only the first three power sums and the twelfth occur. The triangle
condition is polynomial in the first three. On a neighborhood of its
boundary, the two expressions for the speed coincide.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical


namespace Representation

abbrev Data := Fin 12 → ℝ

def product (p : Data) : ℝ := ((p 0)^3 - 3 * p 0 * p 1 + 2 * p 2) / 6

def test (p : Data) : ℝ :=
  -(p 0)^3 + 2 * (p 0) * ((p 0)^2 - p 1) - 8 * product p

def raw (p : Data) : ℝ := ((p 0)^2 - 2 * p 1) / (3 * product p)

def mean (p : Data) : ℝ := scale (p 11)

def quotient (p : Data) : ℝ := raw p / mean p

def combined (p : Data) : ℝ :=
  if 0 < test p then mean p * cap (quotient p) else mean p * cap 2

def ρ (p : Data) : ℝ := (combined p)⁻¹

variable {p : Data} {r : Triple}

theorem sums (r : Triple) :
    let p := powerSumMap 12 r
    p 0 = r 0 + r 1 + r 2 ∧ p 1 = (r 0)^2 + (r 1)^2 + (r 2)^2 ∧
    p 2 = (r 0)^3 + (r 1)^3 + (r 2)^3 ∧ p 11 = ∑ i : Fin 3, (r i)^12 := by
  intro p
  refine ⟨?_,?_,?_,rfl⟩ <;> simp [p, powerSumMap, powerSumVec, Fin.sum_univ_succ, add_assoc]

theorem product_eq (r : Triple) : product (powerSumMap 12 r) = r 0 * r 1 * r 2 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := sums r
  rw [product, h₁, h₂, h₃]
  ring

theorem test_eq (r : Triple) : test (powerSumMap 12 r) = triangle (r 0) (r 1) (r 2) := by
  obtain ⟨h₁,h₂,_,_⟩ := sums r
  rw [test, h₁, h₂, product_eq, triangle]
  ring

theorem mean_eq (r : Triple) : mean (powerSumMap 12 r) = H r⁻¹ := by
  rw [mean, (sums r).2.2.2, H, mass]
  simp

theorem test_T (r : Triple) : test (powerSumMap 12 r) = T r⁻¹ := by
  simp [test_eq, T]

theorem deficit_triangle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 ≤ triangle x y z) : deficit x y z = 0 := by
  have hn {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : 0 ≤ triangle a b c) :
      a ≤ b + c := by
    by_contra! h'
    have h₀ : triangle a b c < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
    exact h₀.not_ge h
  refine deficit_zero (hn hy hz ht) (hn hz hx ?_) (hn hx hy ?_)
  · rwa [← triangle_cyclic]
  · rwa [triangle_cyclic]

theorem raw_eq (r : Triple) (hr : r ∈ cone) (ht : 0 ≤ test (powerSumMap 12 r)) :
    raw (powerSumMap 12 r) = K r⁻¹ := by
  rw [test_eq] at ht
  obtain ⟨h₁,h₂,_,_⟩ := sums r
  rw [raw, product_eq, h₁, h₂]
  simp only [K, Pi.inv_apply, inv_inv, scalarK, deficit_triangle (hr 0) (hr 1) (hr 2) ht]
  ring

theorem combined_eq (hr : r ∈ cone) : combined (powerSumMap 12 r) = G r⁻¹ := by
  rw [combined]
  split_ifs with h
  · rw [quotient, mean_eq, raw_eq r hr h.le]
    rfl
  · rw [test_T] at h
    rw [mean_eq, G_line (inv_mem hr) (not_lt.mp h)]

theorem product_smooth : ContDiff ℝ ∞ product := by unfold product; fun_prop

theorem test_smooth : ContDiff ℝ ∞ test := by unfold test product; fun_prop

theorem raw_smooth (hp : 0 < product p) : ContDiffAt ℝ ∞ raw p := by
  have hn : ContDiff ℝ ∞ (fun z : Data => (z 0)^2 - 2 * z 1) := by fun_prop
  exact hn.contDiffAt.div (contDiffAt_const.mul product_smooth.contDiffAt)
    (mul_pos (by norm_num : (0:ℝ) < 3) hp).ne'

theorem last_smooth : ContDiff ℝ ∞ (fun z : Data => z 11) := contDiff_apply ℝ _ _

theorem mean_smooth (hl : 0 < p 11) : ContDiffAt ℝ ∞ mean p :=
  contDiffAt_const.div (last_smooth.contDiffAt.rpow_const_of_ne hl.ne')
    (Real.rpow_pos_of_pos hl _).ne'

theorem quotient_smooth (hl : 0 < p 11) (hp : 0 < product p) :
    ContDiffAt ℝ ∞ quotient p :=
  (raw_smooth hp).div (mean_smooth hl) (scale_pos hl).ne'

theorem outside (p : Data) (h : 21/20 < quotient p) : combined p = mean p * cap 2 := by
  rw [combined, cap_const h.le, ite_self]

def Good (p : Data) : Prop :=
  0 < p 11 ∧ 0 < product p ∧ (test p ≠ 0 ∨ 21/20 < quotient p)

theorem Good.near (h : Good p) : ∀ᶠ z in 𝓝 p, Good z := by
  have hl := last_smooth.continuous.continuousAt.eventually (lt_mem_nhds h.1)
  have hp := product_smooth.continuous.continuousAt.eventually (lt_mem_nhds h.2.1)
  rcases h.2.2 with he | he
  · filter_upwards [hl, hp, test_smooth.continuous.continuousAt.eventually_ne he] with z h₁ h₂ h₃
    exact ⟨h₁,h₂,Or.inl h₃⟩
  · filter_upwards [hl, hp, (quotient_smooth h.1 h.2.1).continuousAt.eventually (lt_mem_nhds he)]
      with z h₁ h₂ h₃
    exact ⟨h₁,h₂,Or.inr h₃⟩

theorem Good.smooth (h : Good p) : ContDiffAt ℝ ∞ combined p := by
  have h₀ : ContDiffAt ℝ ∞ (fun z => mean z * cap 2) p :=
    (mean_smooth h.1).mul contDiffAt_const
  rcases h.2.2 with he | he
  · rcases he.lt_or_gt with he|he
    · refine h₀.congr_of_eventuallyEq ?_
      filter_upwards [test_smooth.continuous.continuousAt.eventually (gt_mem_nhds he)] with z hz
      exact ite_eq_right (not_lt.mpr (le_of_lt (show test z < 0 from hz)))
    · have h₁ := (mean_smooth h.1).mul (cap_smooth.contDiffAt.comp p (quotient_smooth h.1 h.2.1))
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [test_smooth.continuous.continuousAt.eventually (lt_mem_nhds he)] with z hz
      exact ite_eq_left (show 0 < test z from hz)
  · refine h₀.congr_of_eventuallyEq ?_
    filter_upwards [(quotient_smooth h.1 h.2.1).continuousAt.eventually (lt_mem_nhds he)] with z hz
    exact outside z hz

theorem good_sums (hr : r ∈ cone) : Good (powerSumMap 12 r) := by
  refine ⟨?_,?_,or_iff_not_imp_left.mpr ?_⟩
  · rw [(sums r).2.2.2]
    exact Finset.sum_pos (fun i _ => pow_pos (hr i) _) Finset.univ_nonempty
  · rw [product_eq]
    exact mul_pos (mul_pos (hr 0) (hr 1)) (hr 2)
  · intro hn
    have hz := not_ne_iff.mp hn
    rw [quotient, mean_eq, raw_eq r hr hz.ge]
    rw [test_T] at hz
    exact ratio_large (inv_mem hr) hz.le

def domain : Set Data := {p | Good p ∧ combined p ≠ 0}

theorem domain_open : IsOpen domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  exact h.1.near.and (h.1.smooth.continuousAt.eventually_ne h.2)

theorem mem_domain (hr : r ∈ cone) : powerSumMap 12 r ∈ domain := by
  refine ⟨good_sums hr,?_⟩
  rw [combined_eq hr]
  exact (G_supports.pos (inv_mem hr)).ne'

end Representation

open Representation

/-- The curvature function on the cone of strictly convex hypersurfaces in ℝ⁴. -/
def speed : OperatorCurvatureFn 3 (posCone 3) where
  m := 12
  ρ := Representation.ρ
  Ω_ρ := domain
  isOpen_Ω_ρ := domain_open
  ρ_smooth := fun _ h => (h.1.smooth.inv h.2).contDiffWithinAt
  mem_Ω_ρ := fun _ h => mem_domain h

variable {r : Triple}

theorem speed_eq (hr : r ∈ cone) : speed.Φ r = (G r⁻¹)⁻¹ :=
  congrArg Inv.inv (combined_eq hr)

theorem speed_pos (hr : r ∈ cone) : 0 < speed.Φ r := by
  rw [speed_eq hr]
  exact inv_pos.mpr (G_supports.pos (inv_mem hr))

theorem dual_eq (hr : r ∈ cone) : speed.dualΦ r = G r := by
  change (speed.Φ r⁻¹)⁻¹ = _
  rw [speed_eq (inv_mem hr), inv_inv, inv_inv]

theorem dual_supports : PositiveSupports speed.dualΦ := by
  intro r hr
  obtain ⟨w, hw, he, hl⟩ := G_supports r hr
  refine ⟨w, hw, he.trans (dual_eq hr).symm, fun s hs => ?_⟩
  rw [dual_eq hs]
  exact hl s hs

theorem inverse_concave : ConcaveOn ℝ (posCone 3) speed.dualΦ := dual_supports.concave

theorem speed_hom (hr : r ∈ cone) {c : ℝ} (hc : 0 < c) : speed.Φ (c • r) = c * speed.Φ r := by
  have he : (c • r)⁻¹ = c⁻¹ • r⁻¹ := by ext i; simp [mul_comm]
  rw [speed_eq (scale_mem hr hc), he, G_supports.hom (inv_mem hr) (inv_pos.mpr hc),
    speed_eq hr, mul_inv, inv_inv]

theorem speed_mono (hr : r ∈ cone) (i : Fin 3) :
    0 < fderiv ℝ speed.Φ r (Pi.single i 1) := by
  have hp := speed_pos hr
  have hd := speed.contDiffAt_dualΦ hr hr hp.ne'
  have he := dual_supports.fderiv_pos (inv_mem hr) (hd.differentiableAt (by decide)) i
  have ht := speed.fderiv_dualΦ_single hr hr hp.ne' i
  change fderiv ℝ speed.dualΦ r⁻¹ _ = _ at ht
  rw [ht] at he
  exact pos_of_mul_pos_right (pos_of_mul_pos_left he (sq_nonneg _)) (sq_nonneg _)

theorem dual_special {u c : ℝ} (hu : 1 ≤ u) (hv : u ≤ 3/2) (hc : 0 < c) :
    speed.dualΦ (c • ![u,1,1]) = c * (4/3 - 1/(3*u)) := by
  have hr : ![u,1,1] ∈ cone := by rw [cone_iff]; simp; linarith
  rw [dual_supports.hom hr hc, dual_eq hr, G_special hu hv]

end HarnackFlows.Critical
