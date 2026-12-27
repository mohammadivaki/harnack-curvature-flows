import HarnackFlows.Curvature.WhitneyData

/-!
# Comparing the two scales in the Whitney estimates

The common radius must dominate both the displacement of the roots
and the radius of a patch. An extra power of the latter absorbs the
fixed constant in the derivative estimate.
-/

open Filter Topology

noncomputable section

namespace HarnackFlows.Invariant.Whitney

theorem radius_control {d : ℕ} (hd : 0 < d) {C : ℝ} (hc : 0 < C) (k : ℕ)
    {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ i in atTop, ∀ a : ℝ, 0 ≤ a → a^d ≤ C*(8*radius i) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ a ≤ δ ∧ 4*radius i ≤ δ ∧
        B*δ^(d*(k+3)) ≤ (radius i)^(k+2) := by
  let A := 8*C + 4
  have ht : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hsmall (D : ℝ) : ∀ᶠ i in atTop, D * radius i < 1 := by
    have hu : Tendsto (fun i => D * radius i) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul D
    exact hu.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall A,hsmall (B*A^(k+3))] with i hi hi'
  intro a ha h
  have hr : 0 < radius i := by unfold radius; positivity
  have h₄ : 4*radius i ≤ A*radius i :=
    mul_le_mul_of_nonneg_right (by unfold A; linarith) hr.le
  let δ := max a (4*radius i)
  have hδ : 0 < δ := lt_max_of_lt_right (by positivity)
  have hpow : δ^d ≤ A*radius i := by
    rcases le_total a (4*radius i) with h'|h'
    · have hle : (4*radius i)^d ≤ (4*radius i)^1 :=
        pow_le_pow_of_le_one (by positivity) (h₄.trans hi.le) hd
      rw [pow_one] at hle
      rw [show δ = 4*radius i from max_eq_right h']
      exact hle.trans h₄
    · rw [show δ = a from max_eq_left h']
      unfold A
      linarith
  refine ⟨δ,hδ,?_,le_max_left _ _,le_max_right _ _,?_⟩
  · by_contra! hbig
    have hu := pow_le_pow_right₀ hbig.le (show 1 ≤ d from hd)
    rw [pow_one] at hu
    exact (hbig.trans_le (hu.trans hpow)).not_ge hi.le
  · calc
      B*δ^(d*(k+3)) = B*(δ^d)^(k+3) := by rw [pow_mul]
      _ ≤ B*(A*radius i)^(k+3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hδ.le d) hpow _) hb
      _ = (B*A^(k+3)*radius i)*(radius i)^(k+2) := by rw [mul_pow]; ring
      _ ≤ (radius i)^(k+2) := mul_le_of_le_one_left (by positivity) hi'.le

end HarnackFlows.Invariant.Whitney
