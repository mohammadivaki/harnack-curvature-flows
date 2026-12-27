import HarnackFlows.Curvature.InvariantEstimate

/-!
# Smoothness on the image of the power sums

The differential on the simple spectrum has a continuous extension to
multiple coordinates. To verify differentiability within the image,
we estimate the derivative of the power sums along a short line segment
in the coordinates. The quadratic inverse bound controls the remainder.
Iteration gives smoothness within the image in the sense of
`ContDiffOn`. This alone does not give a smooth function on an open set.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


open Metric Asymptotics
open scoped NNReal

abbrev P (n : ℕ) : Tuple n → Tuple n := powerSumMap n

theorem segment_near {x : Tuple n} {U : Set (Tuple n)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, segment ℝ x y ⊆ U := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hrU

theorem along_segment {x y : Tuple n} {f : Tuple n → ℝ} {C : ℝ}
    (hd : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z (y-x)‖ ≤ C) :
    ‖f y - f x‖ ≤ C := by
  let g := (AffineMap.lineMap x y : ℝ → Tuple n)
  have hs : MapsTo g (Icc 0 1 : Set ℝ) (segment ℝ x y) :=
    (convex_segment x y).mapsTo_lineMap (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hD (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (f ∘ g) (fderiv ℝ f (g t) (y-x)) (Icc 0 1) t := by
    exact (hd _ (hs ht)).hasFDerivAt.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hD
    (fun t ht => hb _ (hs (Ico_subset_Icc_self ht)))

theorem derivative_bound (x : Tuple n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ (P n) z (y-x)‖ ≤ B * ‖P n y - P n x‖ := by
  have hp : ContDiff ℝ ∞ (P n) := contDiff_powerSumMap n
  obtain ⟨K,U,hU,hK⟩ := (hp.fderiv_right (m := 1) (by simp)).contDiffAt
    (x := x) |>.exists_lipschitzOnWith
  obtain ⟨C,hC,hb⟩ := (displacement x).exists_pos
  refine ⟨2*K*C+1,by positivity,?_⟩
  filter_upwards [segment_near hU,hb.bound] with y hy hxy
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hxy
  intro z hz
  have hl (w) (hw : w ∈ segment ℝ x y) : ‖w-x‖ ≤ ‖y-x‖ := by
    simpa [Metric.mem_closedBall,dist_comm x y,dist_eq_norm] using segment_subset_closedBall_left x y hw
  have hh (w) (hw : w ∈ segment ℝ x y) :
      ‖fderiv ℝ (P n) w - fderiv ℝ (P n) z‖ ≤ 2*K*‖y-x‖ := by
    refine (hK.norm_sub_le (hy hw) (hy hz)).trans ?_
    have : ‖w-z‖ ≤ 2*‖y-x‖ := by
      have h := norm_sub_le (w-x) (z-x)
      rw [sub_sub_sub_cancel_right] at h
      linarith [hl w hw,hl z hz]
    exact (mul_le_mul_of_nonneg_left this K.coe_nonneg).trans_eq (by ring)
  have ht := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hp.differentiable (by simp) w) hh
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [norm_sub_rev] at ht
  refine (norm_le_norm_sub_add _ (P n y - P n x)).trans ?_
  have h₀ : ‖y-x‖^2 ≤ C * ‖P n y-P n x‖ := hxy
  linarith [mul_le_mul_of_nonneg_left h₀ K.coe_nonneg]

abbrev Form (n : ℕ) := Tuple n →L[ℝ] ℝ

variable {Γ : Set (Tuple n)} {f : Tuple n → ℝ}

theorem derivative_within (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) {A : Tuple n → Form n} (ha : ContinuousOn A Γ)
    (he : ∀ z ∈ Γ, ∀ v, fderiv ℝ f z v = A z (fderiv ℝ (P n) z v))
    {x : Tuple n} (hx : x ∈ Γ) :
    HasFDerivWithinAt (desc f) (A x) (P n '' Γ) (P n x) := by
  obtain ⟨B,hB,hb⟩ := derivative_bound x
  apply HasFDerivWithinAt.of_isLittleO
  rw [isLittleO_iff]
  intro ε hε
  have hc := (ha.continuousAt (ho.mem_nhds hx))
    (Metric.ball_mem_nhds (A x) (div_pos hε hB))
  have h₁ := segment_near (inter_mem (ho.mem_nhds hx) hc)
  have h₂ := image_nhds (inter_mem h₁ hb)
  have h₃ : powerSumMap n '' _ ∈ 𝓝[P n '' Γ] (P n x) :=
    nhdsWithin_mono _ (image_subset_range _ Γ) h₂
  filter_upwards [h₃] with p hp
  obtain ⟨y,⟨hy,hxy⟩,rfl⟩ := hp
  have hy' : y ∈ Γ := (hy (right_mem_segment ℝ x y)).1
  change ‖desc f (powerSumMap n y) - desc f (powerSumMap n x) -
    A x (P n y - P n x)‖ ≤ ε * ‖P n y - P n x‖
  rw [desc_eq hs hy',desc_eq hs hx]
  let R (z : Tuple n) := f z - A x (P n z)
  have hd (z) (hz : z ∈ segment ℝ x y) :
      HasFDerivAt R (fderiv ℝ f z - (A x).comp (fderiv ℝ (P n) z)) z := by
    have d := (hf.contDiffAt (ho.mem_nhds (hy hz).1)).differentiableAt (by simp)
    exact d.hasFDerivAt.sub ((A x).hasFDerivAt.comp z
      ((contDiff_powerSumMap n).differentiable (by simp) z).hasFDerivAt)
  rw [map_sub,sub_sub_sub_comm]
  apply along_segment (f := R) (fun z hz => (hd z hz).differentiableAt)
  intro z hz
  rw [(hd z hz).fderiv, sub_apply, ContinuousLinearMap.comp_apply,
    he _ (hy hz).1, ← sub_apply]
  have hz' : A z ∈ ball (A x) (ε/B) := (hy hz).2
  rw [mem_ball,dist_eq_norm] at hz'
  refine ((A z - A x).le_opNorm _).trans ((mul_le_mul hz'.le (hxy z hz)
    (norm_nonneg _) (div_pos hε hB).le).trans ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ hB.ne']

def form (a : Data n) (x : Tuple n) : Form n :=
  ∑ i : Fin n, a i x • ContinuousLinearMap.proj i

theorem form_apply (a : Data n) (x v : Tuple n) :
    form a x v = ∑ i, a i x * v i := by
  simp [form,sum_apply]

theorem form_smooth {k : WithTop ℕ∞} {a : Data n} (ha : ∀ i, ContDiffOn ℝ k (a i) Γ) :
    ContDiffOn ℝ k (form a) Γ :=
  ContDiffOn.sum fun i _ => (ha i).smul contDiffOn_const

theorem desc_contDiffOn (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) : ContDiffOn ℝ ∞ (desc f) (P n '' Γ) := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuous_descent ho hs hf.continuousOn
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := gradient ho hΓ hs hf
    let d : Data n := fun i => desc (a i)
    have hd : ContDiffOn ℝ k (form d) (P n '' Γ) :=
      form_smooth fun i => ih (ha i).2 (ha i).1
    have hu : ∀ x ∈ P n '' Γ, HasFDerivWithinAt (desc f) (form d x) (P n '' Γ) x := by
      rintro _ ⟨x,hx,rfl⟩
      have hh : form d (P n x) = form a x := by
        unfold form
        exact Finset.sum_congr rfl fun i _ => by rw [show d i (P n x) = a i x from desc_eq (ha i).2 hx]
      rw [hh]
      exact derivative_within ho hs hf (form_smooth (fun i => (ha i).1)).continuousOn
        (fun z hz v => (he z hz v).trans (form_apply a z _).symm) hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    exact ⟨P n '' Γ,by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
      by simp,form d,hu,hd⟩

theorem smooth_on_image (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ ρ : Tuple n → ℝ, ContDiffOn ℝ ∞ ρ (P n '' Γ) ∧ EqOn (ρ ∘ P n) f Γ :=
  ⟨desc f, desc_contDiffOn ho hΓ hs hf, fun _ hx => desc_eq hs hx⟩

end HarnackFlows.Invariant

