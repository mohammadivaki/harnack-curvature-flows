import HarnackFlows.PDE.Localization

/-!
# The scalar maximum principle in Section 6

Apply the maximum principle to `(t - a) u + 3/4` on a closed interior slab.
Only the value of the evolution at a spatial minimum is needed. Sending
`a` to zero gives the estimate on the open time interval.
-/

open Filter Set Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {M : Type*} [TopologicalSpace M] {T : ℝ}

/-- The scalar part of Theorem 1.1 at `p = 3`, allowing a compact set of
representatives for a noncompact manifold. -/
theorem gauss_minimum {u : M → ℝ → ℝ} {K : Set M} (hK : IsCompact K)
    (hfund : ∀ x, ∀ t ∈ Ioo 0 T, ∃ y ∈ K, u x t = u y t)
    (hcont : ∀ x, ∀ t ∈ Ioo 0 T, ContinuousAt (fun p : M × ℝ => u p.1 p.2) (x,t))
    (hdiff : ∀ x, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hmin : ∀ x, ∀ t ∈ Ioo 0 T, IsLocalMin (fun y => u y t) x →
      4 / 3 * u x t ^ 2 ≤ deriv (u x) t)
    (x : M) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    0 ≤ u x t + 3 / (4 * t) := by
  suffices hh : u x t + 3 / ((3 + 1) * t) * 1 ∈ Ici (0 : ℝ) by
    simpa only [show (3:ℝ) + 1 = 4 by norm_num, mul_one, mem_Ici] using hh
  apply speed_estimate_limit ht.1 isClosed_Ici
  intro a ha
  have ha' : 0 < t - a := sub_pos.mpr ha.2
  have hs : ∀ s ∈ Icc 0 (t-a), a+s ∈ Ioo 0 T := by
    rintro s ⟨hl,hr⟩
    exact ⟨by linarith [ha.1], by linarith [ht.2]⟩
  let q : M → ℝ → ℝ := fun y s => s * u y (a+s) + 3/4
  have hq (y : M) (s : ℝ) (h : s ∈ Ioc 0 (t-a)) :
      HasDerivAt (q y) (u y (a+s) + s * deriv (u y) (a+s)) s := by
    have hu := (hdiff y _ (hs s (Ioc_subset_Icc_self h))).hasDerivAt
    have hu' := hu.comp s ((hasDerivAt_id' s).const_add a)
    simpa only [one_mul, mul_one, Function.comp_def, Pi.mul_apply, q] using
      ((hasDerivAt_id' s).mul hu').add_const (3/4)
  have hc : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Icc 0 (t-a)) := by
    intro p hp
    have hu := (hcont p.1 _ (hs p.2 hp.2)).comp (x := p)
      (continuousAt_fst.prodMk_nhds (continuousAt_const.add continuousAt_snd))
    exact ((continuousAt_snd.mul hu).add continuousAt_const).continuousWithinAt
  have hf : ∀ y, ∀ s ∈ Icc 0 (t-a), ∃ z ∈ K, q y s = q z s := by
    intro y s h
    obtain ⟨z,hz,he⟩ := hfund y _ (hs s h)
    exact ⟨z,hz,by simp only [q, he]⟩
  have hi : ∀ y, 0 ≤ q y 0 := by intro y; norm_num [q]
  have hp : ∀ y, ∀ s ∈ Ioc 0 (t-a), IsMinOn (fun z => q z s) univ y → q y s < 0 →
      -(0 : ℝ) * |q y s| ≤ deriv (q y) s := by
    intro y s h hqmin hn
    have hu : IsLocalMin (fun z => u z (a+s)) y := by
      filter_upwards with z
      have hh : q y s ≤ q z s := hqmin (mem_univ z)
      exact le_of_mul_le_mul_left (le_of_add_le_add_right hh) h.1
    have hr := hmin y _ (hs s (Ioc_subset_Icc_self h)) hu
    change s * u y (a+s) + 3/4 < 0 at hn
    have hneg : u y (a+s) < 0 := by
      by_contra! hz
      linarith [mul_nonneg h.1.le hz]
    have hm := mul_nonneg_of_nonpos_of_nonpos hn.le hneg.le
    rw [(hq y s h).deriv, neg_zero, zero_mul]
    nlinarith [mul_le_mul_of_nonneg_left hr h.1.le]
  have h := parabolic_mp_nonneg_of_fundamental hK ha'.le hc hf
    (fun y s h => (hq y s h).differentiableAt) hi 0 le_rfl hp x _ (right_mem_Icc.mpr ha'.le)
  simp only [q, add_sub_cancel] at h
  rw [mem_Ici, mul_one, show (3:ℝ)+1 = 4 by norm_num, div_mul_eq_div_div]
  exact nonneg_of_mul_nonneg_right (by rw [mul_add, mul_div_cancel₀ _ ha'.ne']; exact h) ha'

end HarnackFlows.CrossCurvature
