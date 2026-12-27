import HarnackFlows.Critical.Cosines

/-!
# Positive supporting planes on the cone of radii

A linear supporting plane at every point implies concavity and homogeneity.
If the coefficients are strictly positive, contact also gives strict
monotonicity of the differential wherever it exists.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical


def cone := posCone 3

theorem cone_iff {r : Triple} : r ∈ cone ↔ 0 < r 0 ∧ 0 < r 1 ∧ 0 < r 2 :=
  ⟨fun h => ⟨h 0,h 1,h 2⟩,fun h i => by fin_cases i; exacts [h.1,h.2.1,h.2.2]⟩

theorem inv_mem {r : Triple} (hr : r ∈ cone) : r⁻¹ ∈ cone :=
  fun i => inv_pos.mpr (hr i)

theorem scale_mem {r : Triple} (hr : r ∈ cone) {c : ℝ} (hc : 0 < c) : c • r ∈ cone :=
  fun i => mul_pos hc (hr i)

theorem convex_cone : Convex ℝ cone := by
  intro r hr s hs a b ha hb h i
  change 0 < a * r i + b * s i
  rcases ha.eq_or_lt with he|he
  · rw [← he, zero_mul, zero_add]
    exact mul_pos (by linarith) (hs i)
  · exact add_pos_of_pos_of_nonneg (mul_pos he (hr i)) (mul_nonneg hb (hs i).le)

def score (w : Triple) : Triple →L[ℝ] ℝ :=
  ∑ i : Fin 3, w i • ContinuousLinearMap.proj i

theorem score_apply (w r : Triple) :
    score w r = w 0 * r 0 + w 1 * r 1 + w 2 * r 2 := by
  simp [score, Fin.sum_univ_succ, add_assoc]

theorem score_pos {w r : Triple} (hw : w ∈ cone) (hr : r ∈ cone) : 0 < score w r := by
  rw [score_apply]
  exact add_pos (add_pos (mul_pos (hw 0) (hr 0)) (mul_pos (hw 1) (hr 1))) (mul_pos (hw 2) (hr 2))

theorem score_single (w : Triple) (i : Fin 3) : score w (Pi.single i 1) = w i := by
  simp [score, Pi.single_apply]

def Supports (f : Triple → ℝ) (r w : Triple) : Prop :=
  score w r = f r ∧ ∀ s ∈ cone, f s ≤ score w s

def PositiveSupports (f : Triple → ℝ) : Prop :=
  ∀ r ∈ cone, ∃ w ∈ cone, Supports f r w

variable {f : Triple → ℝ}

theorem PositiveSupports.pos (h : PositiveSupports f) {r : Triple} (hr : r ∈ cone) :
    0 < f r := by
  obtain ⟨w, hw, he, _⟩ := h r hr
  rw [← he]
  exact score_pos hw hr

theorem PositiveSupports.concave (h : PositiveSupports f) : ConcaveOn ℝ cone f := by
  refine ⟨convex_cone, ?_⟩
  intro r hr s hs a b ha hb hab
  obtain ⟨w, _, he, hl⟩ := h _ (convex_cone hr hs ha hb hab)
  rw [← he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hl r hr) ha) (mul_le_mul_of_nonneg_left (hl s hs) hb)

theorem PositiveSupports.hom (h : PositiveSupports f) {r : Triple} (hr : r ∈ cone)
    {c : ℝ} (hc : 0 < c) : f (c • r) = c * f r := by
  obtain ⟨w, _, hw, hl⟩ := h r hr
  obtain ⟨v, _, hv, hl'⟩ := h _ (scale_mem hr hc)
  apply le_antisymm
  · refine (hl _ (scale_mem hr hc)).trans_eq ?_
    rw [map_smul, hw, smul_eq_mul]
  · rw [← hv, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hl' r hr) hc.le

theorem PositiveSupports.fderiv_pos (h : PositiveSupports f) {r : Triple} (hr : r ∈ cone)
    (hd : DifferentiableAt ℝ f r) (i : Fin 3) : 0 < fderiv ℝ f r (Pi.single i 1) := by
  obtain ⟨w, hw, he, hl⟩ := h r hr
  have hm : IsLocalMin (fun s => score w s - f s) r := by
    filter_upwards [(isOpen_posCone 3).mem_nhds hr] with s hs
    exact show score w r - f r ≤ score w s - f s from
      (sub_eq_zero.mpr he).trans_le (sub_nonneg.mpr (hl s hs))
  have hz := hm.hasFDerivAt_eq_zero ((score w).hasFDerivAt.sub hd.hasFDerivAt)
  rw [← sub_eq_zero.mp hz, score_single]
  exact hw i

/-- K is linear on the three regions where the triangle inequality fails. -/
def K (r : Triple) := scalarK (r 0)⁻¹ (r 1)⁻¹ (r 2)⁻¹

def T (r : Triple) := triangle (r 0)⁻¹ (r 1)⁻¹ (r 2)⁻¹

def weights (a b c : ℝ) : Triple := ![2/3*(1-a),2/3*(1-b),2/3*(1-c)]

theorem gap {r : Triple} (hr : r ∈ cone) (a b c : ℝ) :
    score (weights a b c) r - K r =
      (gram a b c (r 0)⁻¹ (r 1)⁻¹ (r 2)⁻¹ - deficit (r 0)⁻¹ (r 1)⁻¹ (r 2)⁻¹ ^ 2) /
      (3*(r 0)⁻¹*(r 1)⁻¹*(r 2)⁻¹) := by
  rw [score_apply, K]
  have h := plane_gap (inv_pos.mpr (hr 0)) (inv_pos.mpr (hr 1)) (inv_pos.mpr (hr 2)) a b c
  simp only [inv_inv] at h
  exact h

theorem K_supports {r : Triple} (hr : r ∈ cone) :
    ∃ w : Triple, Supports K r w ∧ (0 < T r → w ∈ cone) := by
  obtain ⟨a,b,c,h,h₀,h₁⟩ := exists_contact
    (inv_pos.mpr (hr 0)) (inv_pos.mpr (hr 1)) (inv_pos.mpr (hr 2))
  refine ⟨weights a b c,⟨sub_eq_zero.mp ?_, ?_⟩, ?_⟩
  · rw [gap hr, h₀, sub_self, zero_div]
  · intro s hs
    have hu := inv_pos.mpr (hs 0)
    have hv := inv_pos.mpr (hs 1)
    have hw := inv_pos.mpr (hs 2)
    rw [← sub_nonneg, gap hs]
    exact div_nonneg (sub_nonneg.mpr (h.deficit_sq hu hv hw)) (by positivity)
  · intro ht
    obtain ⟨ha,hb,hc⟩ := h₁ ht
    rw [cone_iff]
    exact ⟨mul_pos (by norm_num) (sub_pos.mpr ha), mul_pos (by norm_num) (sub_pos.mpr hb),
      mul_pos (by norm_num) (sub_pos.mpr hc)⟩

theorem K_line {r : Triple} (hr : r ∈ cone) (ht : T r ≤ 0) :
    ∃ i : Fin 3, K r = 4/3 * r i := by
  have hx := inv_pos.mpr (hr 0)
  have hy := inv_pos.mpr (hr 1)
  have hz := inv_pos.mpr (hr 2)
  by_cases h₁ : (r 1)⁻¹ + (r 2)⁻¹ ≤ (r 0)⁻¹
  · exact ⟨0, by rw [K, scalarK_line hx hy hz h₁, inv_inv]⟩
  by_cases h₂ : (r 2)⁻¹ + (r 0)⁻¹ ≤ (r 1)⁻¹
  · exact ⟨1, by rw [K, scalarK_cyclic, scalarK_line hy hz hx h₂, inv_inv]⟩
  have h₃ : (r 0)⁻¹ + (r 1)⁻¹ ≤ (r 2)⁻¹ := by
    by_contra hf
    exact ht.not_gt ((triangle_pos_iff hx hy hz).mpr
      ⟨not_le.mp h₁,not_le.mp h₂,not_le.mp hf⟩)
  refine ⟨2, ?_⟩
  rw [K, scalarK_cyclic, scalarK_cyclic (r 1)⁻¹, scalarK_line hz hx hy h₃, inv_inv]

theorem K_pos {r : Triple} (hr : r ∈ cone) : 0 < K r := by
  by_cases ht : 0 < T r
  · obtain ⟨w,⟨he,_⟩,hp⟩ := K_supports hr
    rw [← he]
    exact score_pos (hp ht) hr
  obtain ⟨i,hi⟩ := K_line hr (not_lt.mp ht)
  rw [hi]
  exact mul_pos (by norm_num) (hr i)

theorem K_special {u : ℝ} (hu : 1 ≤ u) : K ![u,1,1] = 4/3 - 1/(3*u) := by
  have hx : 0 < u := by linarith
  have h₁ : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have h₂ := inv_pos.mpr hx
  have ht := (triangle_pos_iff h₂ one_pos one_pos).mpr ⟨by linarith, by linarith, by linarith⟩
  change scalarK u⁻¹ (1:ℝ)⁻¹ (1:ℝ)⁻¹ = _
  rw [inv_one, scalarK_strict h₂ one_pos one_pos ht]
  field_simp
  ring

end HarnackFlows.Critical
