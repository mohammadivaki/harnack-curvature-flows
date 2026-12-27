import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Length estimates for the null chart

A convex function with zero initial derivative is bounded below by its
initial value. If its second derivative is positive at zero, it also
admits a positive linear lower bound for all sufficiently large times.
The resulting inverse square bound on the speed gives a Cauchy ray.
-/

open Set Filter Topology
open scoped ContDiff ENNReal

namespace HarnackFlows.Null

variable {M : Type*} [EMetricSpace M] {γ : ℝ → M} {f : ℝ → ℝ} {a D : ℝ}

private theorem convex_aux {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, ContDiffAt ℝ ∞ f t)
    (h2 : ∀ t ∈ interior s, 0 ≤ deriv (deriv f) t) : ConvexOn ℝ s f :=
  convexOn_of_deriv2_nonneg hs (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => ((hf t (interior_subset ht)).differentiableAt (by simp)).differentiableWithinAt)
    (fun t ht => (((hf t (interior_subset ht)).derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp)).differentiableWithinAt) h2

private theorem linear_support {s : Set ℝ} (hc : ConvexOn ℝ s f)
    (hf : ∀ t ∈ s, ContDiffAt ℝ ∞ f t) {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hlt : u < v) :
    deriv f u * (v-u) ≤ f v - f u := by
  have hh := hc.deriv_le_slope hu hv hlt ((hf u hu).differentiableAt (by simp))
  rw [slope_def_field] at hh
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hh

/-- On a segment the initial estimate on the speed holds throughout. -/
theorem bound_segment (ha : 0 < a) (_hc : ContinuousOn γ (Icc 0 a))
    (hf : ∀ s ∈ Icc 0 a, ContDiffAt ℝ ∞ f s) (h0 : f 0 = 1) (h1 : deriv f 0 = 0)
    (h2 : ∀ s ∈ Ioo 0 a, 0 ≤ deriv (deriv f) s) (hD : 0 ≤ D)
    (hs : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, u < v → ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Ioo u v, D / f t ^ 2 ≤ C) → edist (γ u) (γ v) ≤ ENNReal.ofReal (C * (v-u))) :
    ∀ s ∈ Icc 0 a, ∀ r ∈ Icc 0 a,
      edist (γ s) (γ r) ≤ ENNReal.ofReal D * ENNReal.ofReal |s-r| := by
  have cv := convex_aux (convex_Icc 0 a) hf (by rwa [interior_Icc])
  have bound (u : ℝ) (hu : u ∈ Icc 0 a) (v : ℝ) (hv : v ∈ Icc 0 a) (huv : u < v) :
      edist (γ u) (γ v) ≤ ENNReal.ofReal D * ENNReal.ofReal (v-u) := by
    rw [← ENNReal.ofReal_mul hD]
    refine hs u hu v hv huv D hD ?_
    intro t ht
    have ht0 := hu.1.trans_lt ht.1
    have hh := linear_support cv hf (left_mem_Icc.mpr ha.le)
      ⟨ht0.le,ht.2.le.trans hv.2⟩ ht0
    rw [h1,h0,zero_mul] at hh
    have hl : 1 ≤ f t ^ 2 := one_le_pow₀ (sub_nonneg.mp hh)
    exact (div_le_div_of_nonneg_left hD one_pos hl).trans_eq (div_one D)
  intro s hs' r hr
  rcases lt_trichotomy s r with h|rfl|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    exact bound s hs' r hr h
  · simp
  · rw [edist_comm,abs_of_pos (sub_pos.mpr h)]
    exact bound r hr s hs' h

private theorem linear_lower_bound (hf : ∀ s ∈ Ici 0, ContDiffAt ℝ ∞ f s)
    (h0 : f 0 = 1) (h1 : deriv f 0 = 0) (h2 : ∀ s ∈ Ioi 0, 0 ≤ deriv (deriv f) s)
    (hpos : 0 < deriv (deriv f) 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ t ≥ a, c * t ≤ f t := by
  have cv := convex_aux (convex_Ici 0) hf (by rwa [interior_Ici])
  have hd := ((hf 0 (mem_Ici.mpr le_rfl)).derivWithin (m := ∞)
    (by simp)).differentiableAt (by simp)
  have he := hd.hasDerivAt.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨u,hu,hu'⟩ := (he.and self_mem_nhdsWithin).exists
  have hu0 : 0 < u := hu'
  simp only [zero_add,h1,sub_zero,smul_eq_mul] at hu
  have hd0 := pos_of_mul_pos_right hu (inv_pos.mpr hu0).le
  have hfu := linear_support cv hf (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu0.le) hu0
  rw [h1,h0,zero_mul] at hfu
  refine ⟨deriv f u / 2,half_pos hd0,2*u,by positivity,?_⟩
  intro t ht
  have hut : u < t := by linarith
  have hft := linear_support cv hf (mem_Ici.mpr hu0.le)
    (mem_Ici.mpr (hu0.trans hut).le) hut
  linarith [mul_le_mul_of_nonneg_left ht hd0.le]

/-- For times within a factor of two, the right side is bounded by the
difference of the two reciprocal times, with a factor of two. -/
private theorem short_bound {K u v : ℝ} (hK : 0 ≤ K) (hu : 0 < u)
    (huv : u < v) (hv : v ≤ 2*u) :
    K / u ^ 2 * (v-u) ≤ 2*K/u - 2*K/v := by
  have hv0 := hu.trans huv
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv hK]

/-- Subdivide at twice the initial time. The reciprocal bounds telescope. -/
private theorem reciprocal_tail {K : ℝ} (hK : 0 ≤ K) (ha : 0 < a)
    (hstep : ∀ u ≥ a, ∀ v > u, edist (γ u) (γ v) ≤ ENNReal.ofReal (K/u^2 * (v-u)))
    {u v : ℝ} (hu : a ≤ u) (huv : u < v) :
    edist (γ u) (γ v) ≤ ENNReal.ofReal (2*K/u - 2*K/v) := by
  have hu0 := ha.trans_le hu
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v/u) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hu0] at hn
  induction n generalizing u with
  | zero => simp only [pow_zero,one_mul] at hn; exact False.elim (huv.not_ge hn.le)
  | succ n ih =>
    by_cases h : v ≤ 2*u
    · exact (hstep u hu v huv).trans (ENNReal.ofReal_le_ofReal (short_bound hK hu0 huv h))
    have hu₂ : u < 2*u := by linarith
    have hu₂v := lt_of_not_ge h
    have h₁ := (hstep u hu _ hu₂).trans
      (ENNReal.ofReal_le_ofReal (short_bound hK hu0 hu₂ le_rfl))
    rw [pow_succ,mul_assoc] at hn
    have h₂ := ih (hu.trans hu₂.le) hu₂v (hu0.trans hu₂) hn
    have hp : 0 ≤ 2*K := by positivity
    have h₃ := sub_nonneg.mpr (div_le_div_of_nonneg_left hp hu0 hu₂.le)
    have h₄ := sub_nonneg.mpr (div_le_div_of_nonneg_left hp (hu0.trans hu₂) hu₂v.le)
    refine (edist_triangle (γ u) (γ (2*u)) (γ v)).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← ENNReal.ofReal_add h₃ h₄,sub_add_sub_cancel]

private theorem converges_of_inverse_square [CompleteSpace M] {K : ℝ} (hK : 0 ≤ K) (ha : 0 < a)
    (hstep : ∀ u ≥ a, ∀ v > u, edist (γ u) (γ v) ≤ ENNReal.ofReal (K/u^2 * (v-u))) :
    ∃ q, Tendsto γ atTop (𝓝 q) := by
  apply CompleteSpace.complete (f := map γ atTop)
  refine EMetric.cauchy_iff.mpr ⟨neBot_iff.mp inferInstance, ?_⟩
  intro ε hε
  obtain ⟨r,_,hr,hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr0 := ENNReal.ofReal_pos.mp hr
  let L := max a (2*K/r)
  have tail {u v : ℝ} (hu : L ≤ u) (huv : u < v) : edist (γ u) (γ v) < ε := by
    have hua := (le_max_left a (2*K/r)).trans hu
    have hu0 := ha.trans_le hua
    have hv0 := hu0.trans huv
    have hr₂ := (le_max_right a (2*K/r)).trans hu
    have ht : 2*K/u ≤ r := by
      rw [div_le_iff₀ hr0] at hr₂
      rw [div_le_iff₀ hu0,mul_comm r]
      exact hr₂
    exact (reciprocal_tail hK ha hstep hua huv).trans_lt <|
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        ((sub_le_self _ (show 0 ≤ 2*K/v by positivity)).trans ht)) hrε
  refine ⟨γ '' Ici L, image_mem_map (eventually_ge_atTop L), ?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rcases lt_trichotomy u v with h|rfl|h
  · exact tail hu h
  · simpa using hε
  · rw [edist_comm]
    exact tail hv h

/-- A positive second derivative at the origin forces convergence of the
ray in a complete space. -/
theorem limit_ray [CompleteSpace M] (_hc : ContinuousOn γ (Ici 0))
    (hf : ∀ s ∈ Ici 0, ContDiffAt ℝ ∞ f s) (h0 : f 0 = 1) (h1 : deriv f 0 = 0)
    (h2 : ∀ s ∈ Ioi 0, 0 ≤ deriv (deriv f) s)
    (hpos : 0 < deriv (deriv f) 0) (hD : 0 ≤ D)
    (hs : ∀ u ∈ Ici 0, ∀ v ∈ Ici 0, u < v → ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Ioo u v, D / f t ^ 2 ≤ C) → edist (γ u) (γ v) ≤ ENNReal.ofReal (C * (v-u))) :
    ∃ q, Tendsto γ atTop (𝓝 q) := by
  obtain ⟨c,hc,a,ha,hl⟩ := linear_lower_bound hf h0 h1 h2 hpos
  refine converges_of_inverse_square (K := D / c^2) (by positivity) ha ?_
  intro u hu v huv
  have hu0 := ha.trans_le hu
  refine hs u (mem_Ici.mpr hu0.le) v (mem_Ici.mpr (hu0.trans huv).le) huv _ (by positivity) ?_
  intro t ht
  have hl' : c * u ≤ f t :=
    (mul_le_mul_of_nonneg_left ht.1.le hc.le).trans (hl t (hu.trans ht.1.le))
  rw [show D / c ^ 2 / u ^ 2 = D / (c * u) ^ 2 by field_simp]
  exact div_le_div_of_nonneg_left hD (by positivity)
    (pow_le_pow_left₀ (by positivity) hl' 2)

end HarnackFlows.Null
