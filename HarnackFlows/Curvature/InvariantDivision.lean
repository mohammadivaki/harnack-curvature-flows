import HarnackFlows.Curvature.InvariantDescent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth division by a difference of two coordinates

At a collision the quotient has an integral expression. The line
changes one coordinate at a time and stays inside the domain for
points sufficiently close to that collision.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


open MeasureTheory

def path (i j : Fin n) (x : Tuple n) (t : ℝ) : Tuple n :=
  x + (t * (x j - x i)) • Pi.single i 1

def partialAt (f : Tuple n → ℝ) (i : Fin n) (x : Tuple n) :=
  fderiv ℝ f x (Pi.single i 1)

def integralQ (f : Tuple n → ℝ) (i j : Fin n) (x : Tuple n) :=
  ∫ t in (0:ℝ)..1, partialAt f i (path i j x t)

def divide (f : Tuple n → ℝ) (i j : Fin n) (x : Tuple n) :=
  if x i = x j then integralQ f i j x else f x / (x i - x j)

variable {Γ : Set (Tuple n)} {f : Tuple n → ℝ} {i j : Fin n}

theorem path_smooth (i j : Fin n) : ContDiff ℝ ∞ (uncurry (path i j)) := by
  unfold path uncurry
  fun_prop

theorem partial_smooth (ho : IsOpen Γ) (hf : ContDiffOn ℝ ∞ f Γ) (i : Fin n) :
    ContDiffOn ℝ ∞ (partialAt f i) Γ :=
  (hf.fderiv_of_isOpen ho (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem integralQ_smooth (ho : IsOpen Γ) (hf : ContDiffOn ℝ ∞ f Γ)
    {U : Set (Tuple n)} (hu : IsOpen U)
    (hpath : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, path i j x t ∈ Γ) :
    ContDiffOn ℝ ∞ (integralQ f i j) U := by
  unfold integralQ
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine ContDiffOn.parametric_integral (n := ⊤)
    (f := fun x t => partialAt f i (path i j x t)) hu isCompact_Icc
    Ioc_subset_Icc_self ?_ (by simp)
  exact (partial_smooth ho hf i).comp (path_smooth i j).contDiffOn
    (fun p hp => hpath p.1 hp.1 p.2 hp.2)

theorem integralQ_eq (ho : IsOpen Γ) (hf : ContDiffOn ℝ ∞ f Γ)
    (hz : ∀ x ∈ Γ, x i = x j → f x = 0) {x : Tuple n}
    (hpath : ∀ t ∈ Icc (0:ℝ) 1, path i j x t ∈ Γ) :
    f x = (x i - x j) * integralQ f i j x := by
  have he : path i j x 1 i = path i j x 1 j := by
    by_cases h : i = j
    · rw [h]
    simp [path, Ne.symm h]
  have hp : Continuous (path i j x) := by unfold path; fun_prop
  have ht : ContinuousOn (fun t => (x j - x i) * partialAt f i (path i j x t))
      (Icc (0:ℝ) 1) :=
    continuousOn_const.mul ((partial_smooth ho hf i).continuousOn.comp hp.continuousOn hpath)
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => f (path i j x t))
      ((x j-x i) * partialAt f i (path i j x t)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have d := (((hasDerivAt_id' t).mul_const (x j - x i)).smul_const
      (Pi.single i (1:ℝ))).const_add x
    have h := (hf.contDiffAt (ho.mem_nhds (hpath t ht))).differentiableAt (by simp)
    simpa [partialAt, smul_eq_mul] using! h.hasFDerivAt.comp_hasDerivAt
      (f := path i j x) t d
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ht.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul, hz _ (hpath 1 (by simp)) he,
    show path i j x 0 = x by simp [path]] at h
  unfold integralQ
  linear_combination h

theorem divide_eq (hz : ∀ x ∈ Γ, x i = x j → f x = 0) {x : Tuple n} (hx : x ∈ Γ) :
    f x = (x i-x j) * divide f i j x := by
  rw [divide]
  split
  · rename_i h
    rw [hz x hx h, h, sub_self, zero_mul]
  · rename_i h
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr h)).symm

theorem divide_smooth (ho : IsOpen Γ) (hf : ContDiffOn ℝ ∞ f Γ)
    (hz : ∀ x ∈ Γ, x i = x j → f x = 0) :
    ContDiffOn ℝ ∞ (divide f i j) Γ := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases he : x i = x j
  · have hs : {x} ×ˢ Icc (0:ℝ) 1 ⊆ (uncurry (path i j)) ⁻¹' Γ := by
      rintro ⟨y,t⟩ ⟨h,_⟩
      change y = x at h
      simpa [h, path, he] using hx
    obtain ⟨U,V,hu,_,hxU,hV,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
      (ho.preimage (path_smooth i j).continuous) hs
    have hpath (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (0:ℝ) 1) : path i j x t ∈ Γ :=
      hsub (show (x,t) ∈ U ×ˢ V from ⟨hx,hV ht⟩)
    have hu' := hu.mem_nhds (hxU (Set.mem_singleton x))
    refine ((integralQ_smooth ho hf hu hpath).contDiffAt hu').congr_of_eventuallyEq ?_
    filter_upwards [hu'] with y hy
    rw [divide]
    split
    · rfl
    · rename_i h
      rw [integralQ_eq ho hf hz (hpath y hy), mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]
  · have hq : ContDiffAt ℝ ∞ (fun z : Tuple n => z i - z j) x := by fun_prop
    refine ((hf.contDiffAt (ho.mem_nhds hx)).div hq
      (sub_ne_zero.mpr he)).congr_of_eventuallyEq ?_
    filter_upwards [hq.continuousAt.eventually_ne (sub_ne_zero.mpr he)] with y hy
    exact ite_eq_right (sub_ne_zero.mp hy)

/-- If two coordinates agree, equality of smooth quotients away from
a third coordinate extends to the triple collision. -/
theorem cancel_divisor (ho : IsOpen Γ) {a b : Tuple n → ℝ} (ha : ContinuousOn a Γ)
    (hb : ContinuousOn b Γ) {k : Fin n} (hji : j ≠ i) (hki : k ≠ i)
    (he : ∀ x ∈ Γ, x j = x k → (x j - x i) * a x = (x j - x i) * b x)
    {x : Tuple n} (hx : x ∈ Γ) (h : x j = x k) : a x = b x := by
  by_cases hn : x j = x i
  · let γ : ℝ → Tuple n := fun t => x + t • Pi.single i 1
    have hc : Continuous γ := by unfold γ; fun_prop
    have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 x) := by
      simpa [γ] using (hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
    have h₁ := (ha.continuousAt (ho.mem_nhds hx)).tendsto.comp ht
    have h₂ := (hb.continuousAt (ho.mem_nhds hx)).tendsto.comp ht
    refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
    filter_upwards [ht (ho.mem_nhds hx), self_mem_nhdsWithin] with t hγ ht0
    have hne : t ≠ 0 := ht0
    have heq : γ t j = γ t k := by simp [γ,hji,hki,h]
    have hn' : γ t j - γ t i ≠ 0 := by simp [γ,hji,hn,hne]
    exact mul_left_cancel₀ hn' (he _ hγ heq)
  · exact mul_left_cancel₀ (sub_ne_zero.mpr hn) (he _ hx h)

/-- The derivatives of a symmetric function agree on a collision. -/
theorem partial_coincide (ho : IsOpen Γ) (hf : ContDiffOn ℝ ∞ f Γ)
    (hs : SymmetricOn Γ f) {x : Tuple n} (hx : x ∈ Γ) (he : x i = x j) :
    partialAt f i x = partialAt f j x := by
  let γ (k : Fin n) (t : ℝ) : Tuple n := x + t • Pi.single k 1
  have hd (k : Fin n) : HasDerivAt (γ k) (Pi.single k 1) 0 := by
    simpa [γ] using! (((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single k (1:ℝ))).const_add x)
  have hp (k : Fin n) : HasDerivAt (f ∘ γ k) (partialAt f k x) 0 := by
    have h := (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd k) (by simp [γ])
  have ht : Tendsto (γ j) (𝓝 0) (𝓝 x) := by
    simpa [γ] using (hd j).continuousAt.tendsto
  refine (hp i).unique ((hp j).congr_of_eventuallyEq ?_)
  filter_upwards [ht (ho.mem_nhds hx)] with t ht
  have hσ : γ i t = γ j t ∘ Equiv.swap i j := by
    ext k
    by_cases hki : k = i
    · simp [γ,hki,he]
    by_cases hkj : k = j
    · subst k
      simp [γ,hki,Ne.symm hki,he]
    simp [γ,hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]
  exact (congrArg f hσ).trans (hs _ ht _)

end HarnackFlows.Invariant

