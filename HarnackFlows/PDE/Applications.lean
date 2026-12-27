import HarnackFlows.PDE.MoserHarnack
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Optimized Moser inequalities and homothetic solutions

The action in (1.6) is the infimum for positive speed and the supremum for
negative speed. We take these extrema over all smooth paths joining the
two points, without assuming that any path realizes the extremum.
The speed need only be differentiable on the open time interval.
-/

open Filter Metric Set Topology MeasureTheory intervalIntegral
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-- Under strict convexity, equality in the square completion on page 8
holds exactly for `X = -2 grad_h f`. -/
theorem bilin_complete_square_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, h u v = h v u) (hpos : ∀ u, u ≠ 0 → 0 < h u u)
    (g X : V) :
    h g X + (1 / 4 : ℝ) * h X X = -(h g g) ↔ X = (-2 : ℝ) • g := by
  constructor
  · intro heq
    have hz : X + (2 : ℝ) • g = 0 := by
      by_contra hn
      have hh := hpos _ hn
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsym X g] at hh
      linarith
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hz
  · rintro rfl
    exact bilin_complete_square_eq h g

section Moser

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every pair of points in a connected smooth manifold can be joined in any positive time. -/
theorem smoothPathBetween_nonempty [PreconnectedSpace M] (x₁ x₂ : M) {a b : ℝ} (hab : a < b) :
    (SmoothPathBetween I x₁ x₂ a b).Nonempty := by
  obtain ⟨γ, hγ, h₀, h₁⟩ := TauCeti.exists_contMDiff_curve (I := I) (n := ⊤) x₁ x₂
  let θ := fun t : ℝ => (t - a) / (b - a)
  have hθ : ContDiff ℝ ∞ θ := by unfold θ; fun_prop
  refine ⟨γ ∘ θ, hγ.comp hθ.contMDiff, h₀ _ (by simp [θ]), h₁ _ ?_⟩
  simp [θ, ne_of_gt (sub_pos.mpr hab)]

omit [IsManifold I ∞ M] in
private lemma path_derivative {f : M → ℝ → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun p : M × ℝ => f p.1 p.2) (γ t, t))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    HasDerivAt (fun s => f (γ s) s)
      (deriv (f (γ t)) t + mvfderiv I (fun y => f y t) (γ t) (curveVelocity I γ t)) t := by
  have hh : DifferentiableAt ℝ (fun s => f (γ s) s) t :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp (f := fun s => (γ s, s)) t (hγ.prodMk mdifferentiableAt_id))
  refine hh.hasDerivAt.congr_deriv ?_
  have h := TauCeti.mvfderiv_comp_prodMk_apply (S := fun p : M × ℝ => f p.1 p.2)
    (g := id) hf hγ mdifferentiableAt_id ((1 : ℝ) : TangentSpace 𝓘(ℝ) t)
  rw [mfderiv_id, (hasMFDerivAt_curveVelocity hγ).mfderiv] at h
  rw [add_comm]
  have hvel : ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t))
      ((1 : ℝ) : TangentSpace 𝓘(ℝ) t) = curveVelocity I γ t := one_smul ℝ _
  rw [← hvel]
  simp only [mvfderiv_eq_fderiv] at h
  exact h

variable {T : ℝ} {f : M → ℝ → ℝ}
  (h : ∀ (x : M) (_t : ℝ), TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
  (g : ∀ (x : M) (_t : ℝ), TangentSpace I x) {q : ℝ → ℝ}

/-- The values of the action in (1.6) for fixed endpoints. -/
def actionValues (f : M → ℝ → ℝ)
    (h : ∀ (x : M) (_t : ℝ), TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (x₁ x₂ : M) (a b : ℝ) : Set ℝ :=
  harnackPathAction I f h a b '' SmoothPathBetween I x₁ x₂ a b

omit [IsManifold I ∞ M] in
private lemma actionValues_bddBelow
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, 0 < f x t)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    {x₁ x₂ : M} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) :
    BddBelow (actionValues I f h x₁ x₂ a b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, -, rfl⟩
  apply intervalIntegral.integral_nonneg hab.le
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  exact mul_nonneg (inv_nonneg.mpr (hf _ _ ht').le) (hpsd _ _ ht' _)

omit [IsManifold I ∞ M] in
private lemma actionValues_bddAbove
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, f x t < 0)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    {x₁ x₂ : M} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) :
    BddAbove (actionValues I f h x₁ x₂ a b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, -, rfl⟩
  unfold harnackPathAction
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg hab.le
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (inv_nonpos.mpr (hf _ _ ht').le) (hpsd _ _ ht' _))

private lemma optimize_action {x y A : ℝ} {S : Set ℝ}
    {δ : ℝ} (hδ : δ ∈ closure S)
    (hord : ∀ c ∈ S, Real.exp (δ / 4) * y ≤ Real.exp (c / 4) * y) :
    (∀ c ∈ S, x ≤ Real.exp A * Real.exp (c / 4) * y) ↔
      x ≤ Real.exp A * Real.exp (δ / 4) * y := by
  constructor
  · intro hall
    have hclosed : IsClosed {z : ℝ | x ≤ Real.exp A * Real.exp (z / 4) * y} :=
      isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (fun z hz => hall z hz) hclosed hδ
  · intro hb c hc
    rw [mul_assoc] at hb ⊢
    exact hb.trans (mul_le_mul_of_nonneg_left (hord c hc) (Real.exp_pos A).le)

private lemma curve_bound_iff
    {F F' A : ℝ → ℝ}
    (hF : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t)
    (hA : ContinuousOn A (Ioo 0 T)) (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ t ∈ Ioo 0 T, 0 ≤ F' t + (q t + A t / 4) * F t) ↔
      ∀ a b : ℝ, 0 < a → a < b → b < T →
        F a ≤ Real.exp (∫ t in a..b, q t) * Real.exp ((∫ t in a..b, A t) / 4) * F b := by
  let W := fun a b => (∫ t in a..b, q t) + (∫ t in a..b, A t) / 4
  let P := fun a b => Real.exp (W a b) * F b
  have hd : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
      HasDerivAt (P a) (Real.exp (W a b) * (F' b + (q b + A b / 4) * F b)) b := by
    intro a ha b hb
    have hu := ordConnected_Ioo.uIcc_subset ha hb
    have hint (r : ℝ → ℝ) (hr : ContinuousOn r (Ioo 0 T)) :
        HasDerivAt (fun s => ∫ t in a..s, r t) (r b) b :=
      intervalIntegral.integral_hasDerivAt_right (hr.mono hu).intervalIntegrable
        (hr.stronglyMeasurableAtFilter isOpen_Ioo b hb)
        (hr.continuousAt (isOpen_Ioo.mem_nhds hb))
    have hw : HasDerivAt (W a) (q b + A b / 4) b :=
      (hint q hq).fun_add ((hint A hA).div_const 4)
    refine (hw.exp.fun_mul (hF _ hb)).congr_deriv ?_
    ring
  have hself (a : ℝ) : P a a = F a := by simp [P, W]
  have hcmp (a b : ℝ) : P a b =
      Real.exp (∫ t in a..b, q t) * Real.exp ((∫ t in a..b, A t) / 4) * F b := by
    simp only [P, W, Real.exp_add]
  constructor
  · intro hn a b ha hab hb
    have ha' : a ∈ Ioo 0 T := ⟨ha, hab.trans hb⟩
    have hb' : b ∈ Ioo 0 T := ⟨ha.trans hab, hb⟩
    have hm : MonotoneOn (P a) (Ioo 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        (fun t ht => (hd a ha' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd a ha' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hd a ha' t (interior_subset ht)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hn _ (interior_subset ht))
    rw [← hcmp, ← hself a]
    exact hm ha' hb' hab.le
  · intro hm a ha
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hd a ha a ha)).mono_left
      (nhdsWithin_mono a (fun s (hs : s ∈ Ioi a) => ne_of_gt hs))
    have hslpos : ∀ᶠ s in 𝓝[>] a, 0 ≤ slope (P a) a s := by
      filter_upwards [Ioo_mem_nhdsGT ha.2] with s hs
      rw [slope_def_field]
      apply div_nonneg _ (sub_nonneg.mpr hs.1.le)
      rw [sub_nonneg, hself, hcmp]
      exact hm _ _ ha.1 hs.1 hs.2
    exact nonneg_of_mul_nonneg_right (ge_of_tendsto hsl hslpos) (Real.exp_pos _)

/-- The pathwise form of Theorem 1.10. Multiplication by the sign of the speed
puts both cases of (1.5) into the same inequality. Along each smooth curve
we differentiate the speed times the exponential factor from (1.6). -/
theorem moser_pathwise_iff [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : M × ℝ => f p.1 p.2) (x, t))
    (hfne : ∀ x, ∀ t ∈ Ioo 0 T, f x t ≠ 0)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ x, ∀ t ∈ Ioo 0 T, -(q t) * f x t ≤ deriv (f x) t - h x t (g x t) (g x t)) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        ∀ γ ∈ SmoothPathBetween I x₁ x₂ a b,
          f x₁ a ≤ Real.exp (∫ t in a..b, q t) * Real.exp (harnackPathAction I f h a b γ / 4) *
            f x₂ b := by
  have step (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) :
      (∀ t ∈ Ioo 0 T, 0 ≤ deriv (f (γ t)) t + h (γ t) t (g (γ t) t) (curveVelocity I γ t) +
        q t * f (γ t) t + (1 / 4 : ℝ) * h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) ↔
      ∀ a b : ℝ, 0 < a → a < b → b < T →
        f (γ a) a ≤ Real.exp (∫ t in a..b, q t) * Real.exp (harnackPathAction I f h a b γ / 4) *
          f (γ b) b := by
    let F := fun t => f (γ t) t
    let G := fun t => deriv (f (γ t)) t + h (γ t) t (g (γ t) t) (curveVelocity I γ t)
    let A := fun t => (f (γ t) t)⁻¹ * h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)
    have hF : ∀ t ∈ Ioo 0 T, HasDerivAt F (G t) t := by
      intro t ht
      dsimp only [G]
      rw [hg _ _ ht]
      exact path_derivative I (hf (γ t) t ht) ((hγ t).mdifferentiableAt (by simp))
    have hFc : ContinuousOn F (Ioo 0 T) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
    have hA : ContinuousOn A (Ioo 0 T) := (hFc.inv₀ (fun t ht => hfne _ _ ht)).mul (hc hγ)
    refine Iff.trans ?_ (curve_bound_iff hF hA hq)
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    dsimp only [A, F, G]
    have hε := hfne (γ t) t ht
    have hEq (u v : ℝ) : (q t + ((f (γ t) t)⁻¹ * v) / 4) * f (γ t) t + u =
        u + q t * f (γ t) t + (1 / 4 : ℝ) * v := by
      field_simp [hε]
      ring
    rw [← hEq, add_comm ((q t + _) * f (γ t) t)]
  constructor
  · intro hdiff x₁ x₂ a b ha hab hb γ hpath
    obtain ⟨hγ, rfl, rfl⟩ := hpath
    refine (step γ hγ).mp ?_ a b ha hab hb
    intro t ht
    linarith only [hdiff (γ t) t ht, bilin_complete_square (h (γ t) t) (hsym _ _ ht)
      (hpsd _ _ ht) (g (γ t) t) (curveVelocity I γ t)]
  · intro hall x t ht
    obtain ⟨γ, hγt, hγ, hvel⟩ :=
      TauCeti.Manifold.exists_contMDiff_curveVelocity_eq (I := I) (n := ∞) x
        BoundarylessManifold.isInteriorPoint ((-2 : ℝ) • g x t) t
    have hz := (step γ hγ).mpr
      (fun a b ha hab hb => hall (γ a) (γ b) a b ha hab hb γ ⟨hγ, rfl, rfl⟩) t ht
    subst hγt
    rw [hvel] at hz
    linarith only [hz, bilin_complete_square_eq (h (γ t) t) (g (γ t) t)]

private theorem optimize_pos [PreconnectedSpace M]
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, 0 < f x t)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u) :
    (∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
      ∀ γ ∈ SmoothPathBetween I x₁ x₂ a b,
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (harnackPathAction I f h a b γ / 4) * f x₂ b) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (sInf (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  refine forall_congr' fun x₁ => forall_congr' fun x₂ => forall_congr' fun a =>
    forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab => forall_congr' fun hb => ?_
  have hS : (actionValues I f h x₁ x₂ a b).Nonempty :=
    (smoothPathBetween_nonempty I x₁ x₂ hab).image _
  have hB := actionValues_bddBelow I h hs hpsd (x₁ := x₁) (x₂ := x₂) ha hab hb
  have hopt := optimize_action (x := f x₁ a) (A := ∫ t in a..b, q t) (y := f x₂ b)
    (csInf_mem_closure hS hB) (fun c hmem =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (csInf_le hB hmem) (by norm_num))) (hs x₂ b ⟨ha.trans hab, hb⟩).le)
  simpa only [actionValues, Set.forall_mem_image] using hopt

/-- The logarithmic proof of Theorem 1.10 via (1.7) and (1.8), followed by
optimization over all smooth space-time paths. -/
theorem theorem_1_10_log_pos [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun z : M × ℝ => f z.1 z.2))
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, 0 < f x t)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ x, ∀ t ∈ Ioo 0 T, -q t ≤ (deriv (f x) t - h x t (g x t) (g x t)) / f x t) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (sInf (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  exact (theorem_1_10_moser_equiv_pos I hf hs h hsym hpsd hc g hg hq).trans
    (optimize_pos I h hs hpsd)

/-- Theorem 1.10 for positive speeds, with the infimum over smooth curves as in (1.6). -/
theorem theorem_1_10_moser_pos [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : M × ℝ => f p.1 p.2) (x, t))
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, 0 < f x t)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ x, ∀ t ∈ Ioo 0 T, -q t ≤ (deriv (f x) t - h x t (g x t) (g x t)) / f x t) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (sInf (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  have hn : ∀ x, ∀ t ∈ Ioo 0 T, f x t ≠ 0 := fun x t ht => ne_of_gt (hs x t ht)
  refine Iff.trans ?_ ((moser_pathwise_iff I h g hf hn hsym hpsd hc hg hq).trans ?_)
  · exact forall_congr' fun x => forall_congr' fun t => forall_congr' fun ht =>
      le_div_iff₀ (hs x t ht)
  · exact optimize_pos I h hs hpsd

/-- The power-law form of Theorem 1.10 for positive speeds. -/
theorem theorem_1_10_moser_power_pos [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : M × ℝ => f p.1 p.2) (x, t))
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, 0 < f x t)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (p : ℝ) (hp : p + 1 ≠ 0) :
    (∀ x, ∀ t ∈ Ioo 0 T, -(p / ((p + 1) * t)) ≤ (deriv (f x) t - h x t (g x t) (g x t)) / f x t) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ (b / a) ^ (p / (p + 1)) *
          Real.exp (sInf (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  have hq : ContinuousOn (fun t => p / ((p + 1) * t)) (Ioo 0 T) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_ne_zero hp (ne_of_gt ht.1))
  refine (theorem_1_10_moser_pos I h g hf hs hsym hpsd hc hg hq).trans ?_
  refine forall_congr' fun x₁ => forall_congr' fun x₂ => forall_congr' fun a =>
    forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab => forall_congr' fun hb => ?_
  rw [exp_integral_power_law ha hab]

private theorem optimize_neg [PreconnectedSpace M]
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, f x t < 0)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u) :
    (∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
      ∀ γ ∈ SmoothPathBetween I x₁ x₂ a b,
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (harnackPathAction I f h a b γ / 4) * f x₂ b) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (sSup (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  refine forall_congr' fun x₁ => forall_congr' fun x₂ => forall_congr' fun a =>
    forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab => forall_congr' fun hb => ?_
  have hS : (actionValues I f h x₁ x₂ a b).Nonempty :=
    (smoothPathBetween_nonempty I x₁ x₂ hab).image _
  have hB := actionValues_bddAbove I h hs hpsd (x₁ := x₁) (x₂ := x₂) ha hab hb
  have hopt := optimize_action (x := f x₁ a) (A := ∫ t in a..b, q t) (y := f x₂ b)
    (csSup_mem_closure hS hB) (fun c hmem =>
      mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_csSup hB hmem) (by norm_num))) (hs x₂ b ⟨ha.trans hab, hb⟩).le)
  simpa only [actionValues, Set.forall_mem_image] using hopt

/-- The logarithmic proof of Theorem 1.10 via (1.7) and (1.8), followed by
optimization over all smooth space-time paths. -/
theorem theorem_1_10_log_neg [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun z : M × ℝ => f z.1 z.2))
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, f x t < 0)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ x, ∀ t ∈ Ioo 0 T, (deriv (f x) t - h x t (g x t) (g x t)) / f x t ≤ -q t) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (sSup (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  exact (theorem_1_10_moser_equiv_neg I hf hs h hsym hpsd hc g hg hq).trans
    (optimize_neg I h hs hpsd)

/-- Theorem 1.10 for negative speeds, with the supremum over smooth curves as in (1.6). -/
theorem theorem_1_10_moser_neg [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : M × ℝ => f p.1 p.2) (x, t))
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, f x t < 0)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ x, ∀ t ∈ Ioo 0 T, (deriv (f x) t - h x t (g x t) (g x t)) / f x t ≤ -q t) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp (sSup (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  have hn : ∀ x, ∀ t ∈ Ioo 0 T, f x t ≠ 0 := fun x t ht => ne_of_lt (hs x t ht)
  refine Iff.trans ?_ ((moser_pathwise_iff I h g hf hn hsym hpsd hc hg hq).trans ?_)
  · exact forall_congr' fun x => forall_congr' fun t => forall_congr' fun ht =>
      div_le_iff_of_neg (hs x t ht)
  · exact optimize_neg I h hs hpsd

/-- The power-law form of Theorem 1.10 for negative speeds. -/
theorem theorem_1_10_moser_power_neg [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : M × ℝ => f p.1 p.2) (x, t))
    (hs : ∀ x, ∀ t ∈ Ioo 0 T, f x t < 0)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (p : ℝ) (hp : p + 1 ≠ 0) :
    (∀ x, ∀ t ∈ Ioo 0 T, (deriv (f x) t - h x t (g x t) (g x t)) / f x t ≤ -(p / ((p + 1) * t))) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ (b / a) ^ (p / (p + 1)) *
          Real.exp (sSup (actionValues I f h x₁ x₂ a b) / 4) * f x₂ b := by
  have hq : ContinuousOn (fun t => p / ((p + 1) * t)) (Ioo 0 T) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_ne_zero hp (ne_of_gt ht.1))
  refine (theorem_1_10_moser_neg I h g hf hs hsym hpsd hc hg hq).trans ?_
  refine forall_congr' fun x₁ => forall_congr' fun x₂ => forall_congr' fun a =>
    forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab => forall_congr' fun hb => ?_
  rw [exp_integral_power_law ha hab]


/-- Theorem 1.10. On the connected open space-time domain a continuous
nonvanishing speed has one sign. Thus its sign at the first endpoint
selects the infimum or supremum in (1.6). -/
theorem theorem_1_10 [FiniteDimensional ℝ E] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hf : ∀ x, ∀ t ∈ Ioo 0 T, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : M × ℝ => f p.1 p.2) (x, t))
    (hfne : ∀ x, ∀ t ∈ Ioo 0 T, f x t ≠ 0)
    (hsym : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u v, h x t u v = h x t v u)
    (hpsd : ∀ x, ∀ t ∈ Ioo 0 T, ∀ u, 0 ≤ h x t u u)
    (hc : ∀ {γ : ℝ → M}, ContMDiff 𝓘(ℝ) I ∞ γ →
      ContinuousOn (fun t => h (γ t) t (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo 0 T))
    (hg : ∀ x, ∀ t ∈ Ioo 0 T, ∀ X, h x t (g x t) X = mvfderiv I (fun y => f y t) x X)
    (hq : ContinuousOn q (Ioo 0 T)) :
    (∀ x, ∀ t ∈ Ioo 0 T,
      if 0 < f x t then -q t ≤ (deriv (f x) t - h x t (g x t) (g x t)) / f x t
      else (deriv (f x) t - h x t (g x t) (g x t)) / f x t ≤ -q t) ↔
      ∀ x₁ x₂ : M, ∀ a b : ℝ, 0 < a → a < b → b < T →
        f x₁ a ≤ Real.exp (∫ t in a..b, q t) *
          Real.exp ((if 0 < f x₁ a then sInf (actionValues I f h x₁ x₂ a b)
            else sSup (actionValues I f h x₁ x₂ a b)) / 4) * f x₂ b := by
  have hsign : (∀ x, ∀ t ∈ Ioo 0 T, 0 < f x t) ∨ ∀ x, ∀ t ∈ Ioo 0 T, f x t < 0 := by
    by_contra! h
    obtain ⟨⟨x, a, ha, hx⟩, y, b, hb, hy⟩ := h
    have hc' : ContinuousOn (fun p : M × ℝ => f p.1 p.2) (univ ×ˢ Ioo 0 T) :=
      fun z hz => (hf z.1 z.2 hz.2).continuousAt.continuousWithinAt
    obtain ⟨z, hz, he⟩ := (isPreconnected_univ.prod isPreconnected_Ioo).intermediate_value
      (a := (x, a)) (b := (y, b)) ⟨mem_univ _, ha⟩ ⟨mem_univ _, hb⟩ hc' ⟨hx, hy⟩
    exact hfne z.1 z.2 hz.2 he
  rcases hsign with hs | hs
  · refine Iff.trans ?_ ((theorem_1_10_moser_pos I h g hf hs hsym hpsd hc hg hq).trans ?_)
    · refine forall_congr' fun x => forall_congr' fun t => forall_congr' fun ht => ?_
      rw [ite_eq_left (hs _ _ ht)]
    · refine forall_congr' fun x₁ => forall_congr' fun x₂ => forall_congr' fun a =>
        forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab => forall_congr' fun hb => ?_
      rw [ite_eq_left (hs _ _ ⟨ha, hab.trans hb⟩)]
  · refine Iff.trans ?_ ((theorem_1_10_moser_neg I h g hf hs hsym hpsd hc hg hq).trans ?_)
    · refine forall_congr' fun x => forall_congr' fun t => forall_congr' fun ht => ?_
      rw [ite_eq_right (hs _ _ ht).not_gt]
    · refine forall_congr' fun x₁ => forall_congr' fun x₂ => forall_congr' fun a =>
        forall_congr' fun b => forall_congr' fun ha => forall_congr' fun hab => forall_congr' fun hb => ?_
      rw [ite_eq_right (hs _ _ ⟨ha, hab.trans hb⟩).not_gt]

end Moser

/-! ## Homothetic solutions -/

section Solitons

/-- Integration of the scaling equation with the initial scale equal to one. -/
theorem soliton_scale {l : ℝ → ℝ} {p T C₀ : ℝ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0)
    (hl₀ : l 0 = 1) (hl : ∀ t ∈ Ico 0 T, 0 < l t) (hcont : ContinuousOn l (Ico 0 T)) :
    (∀ t ∈ Ioo 0 T, HasDerivAt l (-C₀ * l t ^ (-p)) t) ↔
      ∀ t ∈ Ico 0 T, 0 < 1 - (p + 1) * C₀ * t ∧
        l t = (1 - (p + 1) * C₀ * t) ^ ((1 : ℝ) / (p + 1)) := by
  constructor
  · intro hd t ht
    have hc : ContinuousOn (fun s => l s ^ (p + 1)) (Icc 0 t) :=
      (hcont.rpow_const (p := p + 1) (fun s hs => Or.inl (hl s hs).ne')).mono
        (fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)
    have hpower : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => l r ^ (p + 1)) (-(p + 1) * C₀) s := by
      intro s hs
      have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hl' := hl s ⟨hs'.1.le, hs'.2⟩
      refine ((hd s hs').rpow_const (p := p + 1) (Or.inl hl'.ne')).congr_deriv ?_
      rw [add_sub_cancel_right, Real.rpow_neg hl'.le]
      have hne := (Real.rpow_pos_of_pos hl' p).ne'
      field_simp [hne]
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun _ => -(p + 1) * C₀) ht.1 hc hpower intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hl₀, Real.one_rpow] at hInt
    have he : l t ^ (p + 1) = 1 - (p + 1) * C₀ * t := by linarith
    rw [← he, one_div, Real.rpow_rpow_inv (hl t ht).le hp1]
    exact ⟨Real.rpow_pos_of_pos (hl t ht) _, rfl⟩
  · intro h t ht
    obtain ⟨hpos, he⟩ := h t ⟨ht.1.le, ht.2⟩
    rw [he]
    refine (soliton_ode_eq_1_13 hp hp1 hpos).1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (h r ⟨hr.1.le, hr.2⟩).2

/-- The characterization following (1.12). Here `s₀` is the initial support function
and `f₀` is the initial speed. The speed at time `t` is `l t ^ (-p) * f₀`. -/
theorem soliton_characterization {M : Type*} [Nonempty M] {s₀ f₀ : M → ℝ}
    {l : ℝ → ℝ} {p T : ℝ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) (hT : 0 < T)
    (hl₀ : l 0 = 1) (hl : ∀ t ∈ Ico 0 T, 0 < l t) (hcont : ContinuousOn l (Ico 0 T))
    (hdiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ l t) (hf₀ : ∀ y, f₀ y ≠ 0) :
    (∀ y : M, ∀ t ∈ Ioo 0 T, deriv l t * s₀ y = -(l t ^ (-p) * f₀ y)) ↔
    ∃ C₀ : ℝ, (∀ y : M, f₀ y = C₀ * s₀ y) ∧
      ∀ t ∈ Ico 0 T, 0 < 1 - (p + 1) * C₀ * t ∧
        l t = (1 - (p + 1) * C₀ * t) ^ ((1 : ℝ) / (p + 1)) := by
  constructor
  · intro hv
    obtain ⟨r, hr⟩ := Set.nonempty_Ioo.mpr hT
    let C₀ := -(deriv l r) * (l r) ^ p
    have hs : ∀ y : M, f₀ y = C₀ * s₀ y := by
      intro y
      have hr' := hl r ⟨hr.1.le, hr.2⟩
      have he := hv y r hr
      rw [Real.rpow_neg hr'.le] at he
      field_simp [(Real.rpow_pos_of_pos hr' p).ne'] at he
      unfold C₀
      linarith
    refine ⟨C₀, hs, (soliton_scale hp hp1 hl₀ hl hcont).mp ?_⟩
    obtain ⟨y⟩ := ‹Nonempty M›
    have hsne : s₀ y ≠ 0 := by
      intro hz
      exact hf₀ y (by rw [hs, hz, mul_zero])
    intro t ht
    refine (hdiff t ht).hasDerivAt.congr_deriv ?_
    apply mul_right_cancel₀ hsne
    rw [hv y t ht, hs]
    ring
  · rintro ⟨C₀, hs, hsol⟩ y t ht
    rw [((soliton_scale hp hp1 hl₀ hl hcont).mpr hsol t ht).deriv, hs]
    ring

/-- On a homothetic solution, the logarithmic speed derivative in (1.3)
is independent of the spatial point and satisfies (1.13). -/
theorem soliton_log_speed {p C₀ t f₀ : ℝ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0)
    (hf₀ : f₀ ≠ 0) (hpos : 0 < 1 - (p + 1) * C₀ * t) :
    let l := fun s : ℝ => (1 - (p + 1) * C₀ * s) ^ ((1 : ℝ) / (p + 1))
    let f := fun s => l s ^ (-p) * f₀
    let u := fun s => deriv f s / f s
    u t = p * C₀ * l t ^ (-(p + 1)) ∧
      HasDerivAt u (((p + 1) / p) * u t ^ 2) t ∧ u 0 = p * C₀ := by
  intro l f u
  let v := fun s => p * C₀ * l s ^ (-(p + 1))
  have huv (s : ℝ) (hs : 0 < 1 - (p + 1) * C₀ * s) : u s = v s := by
    have hl : 0 < l s := Real.rpow_pos_of_pos hs _
    have hd : HasDerivAt l (-C₀ * l s ^ (-p)) s := (soliton_ode_eq_1_13 hp hp1 hs).1
    have hf := (hd.rpow_const (p := -p) (Or.inl hl.ne')).mul_const f₀
    change deriv f s / f s = _
    rw [hf.deriv]
    change _ / (l s ^ (-p) * f₀) = _
    rw [Real.rpow_sub_one hl.ne']
    refine Eq.trans ?_ (soliton_ode_eq_1_13 hp hp1 hs).2.1
    change _ = -p * (-C₀ * l s ^ (-p)) / l s
    field_simp [hl.ne', hf₀, (Real.rpow_pos_of_pos hl (-p)).ne']
  have he : u =ᶠ[𝓝 t] v := by
    have ho : IsOpen {s : ℝ | 0 < 1 - (p + 1) * C₀ * s} :=
      isOpen_lt continuous_const (show Continuous (fun s : ℝ => 1 - (p + 1) * C₀ * s) by fun_prop)
    filter_upwards [ho.mem_nhds hpos] with s hs using huv s hs
  refine ⟨huv t hpos, ?_, ?_⟩
  · rw [huv t hpos]
    exact (soliton_ode_eq_1_13 hp hp1 hpos).2.2.1.congr_of_eventuallyEq he
  · exact (huv 0 (by simp)).trans (soliton_ode_eq_1_13 hp hp1 hpos).2.2.2


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  (G : N →L[ℝ] N →L[ℝ] ℝ)
  (x₀ ν₀ : M → N)
  (W₀ : ∀ y : M, Module.End ℝ (TangentSpace I y))
  (F : ∀ y : M, Module.End ℝ (TangentSpace I y) → ℝ)

private lemma speed_scale {l p : ℝ} (hl : 0 < l)
    (hF : ∀ y, ∀ r : ℝ, 0 < r → F y (r • W₀ y) = r ^ p * F y (W₀ y)) (y : M) :
    F y (l⁻¹ • W₀ y) = l ^ (-p) * F y (W₀ y) := by
  rw [hF _ _ (inv_pos.mpr hl), Real.inv_rpow hl.le, Real.rpow_neg hl.le]

/-- Equation (1.12). A positive dilation preserves the unit normal.
The inverse dilation of the Weingarten map satisfies the Weingarten equation. -/
theorem soliton_scaling {l p σ : ℝ} (hl : 0 < l)
    (hunit : ∀ y, G (ν₀ y) (ν₀ y) = σ)
    (horth : ∀ y v, G (mvfderiv I x₀ y v) (ν₀ y) = 0)
    (hW : ∀ y v, mvfderiv I ν₀ y v = mvfderiv I x₀ y (W₀ y v))
    (hF : ∀ y, ∀ r : ℝ, 0 < r → F y (r • W₀ y) = r ^ p * F y (W₀ y)) (y : M) :
    G (ν₀ y) (ν₀ y) = σ ∧
    (∀ v, G (mvfderiv I (fun z => l • x₀ z) y v) (ν₀ y) = 0) ∧
    (∀ v, mvfderiv I ν₀ y v = mvfderiv I (fun z => l • x₀ z) y ((l⁻¹ • W₀ y) v)) ∧
    F y (l⁻¹ • W₀ y) = l ^ (-p) * F y (W₀ y) := by
  refine ⟨hunit y, ?_, ?_, speed_scale I W₀ F hl hF y⟩
  · intro v
    simp [mvfderiv_fun_const_smul, horth]
  · intro v
    simp [mvfderiv_fun_const_smul, hW, smul_smul, hl.ne']

/-- The normal velocity condition in (1.11) is equivalent to the equation
for the initial immersion and the explicit positive scale on page 10. -/
theorem soliton_normal_velocity_iff [Nonempty M] {l : ℝ → ℝ} {p T : ℝ}
    (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) (hT : 0 < T)
    (hl₀ : l 0 = 1) (hl : ∀ t ∈ Ico 0 T, 0 < l t) (hcont : ContinuousOn l (Ico 0 T))
    (hdiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ l t)
    (hF : ∀ y, ∀ r : ℝ, 0 < r → F y (r • W₀ y) = r ^ p * F y (W₀ y))
    (hf₀ : ∀ y, F y (W₀ y) ≠ 0) :
    (∀ y : M, ∀ t ∈ Ioo 0 T,
      G (deriv (fun s => l s • x₀ y) t) (ν₀ y) = -F y ((l t)⁻¹ • W₀ y)) ↔
    ∃ C₀ : ℝ, (∀ y : M, F y (W₀ y) = C₀ * G (x₀ y) (ν₀ y)) ∧
      ∀ t ∈ Ico 0 T, 0 < 1 - (p + 1) * C₀ * t ∧
        l t = (1 - (p + 1) * C₀ * t) ^ ((1 : ℝ) / (p + 1)) := by
  refine Iff.trans ?_ (soliton_characterization (s₀ := fun y => G (x₀ y) (ν₀ y))
    (f₀ := fun y => F y (W₀ y)) hp hp1 hT hl₀ hl hcont hdiff hf₀)
  refine forall_congr' fun y => forall_congr' fun t => forall_congr' fun ht => ?_
  rw [((hdiff t ht).hasDerivAt.smul_const (x₀ y)).deriv,
    speed_scale I W₀ F (hl t ⟨ht.1.le, ht.2⟩) hF]
  simp

/-- On a homothetic solution, the tangential velocity in the decomposition
of the velocity is the gradient of the speed with respect to the second
fundamental form. The derivative of the normal in time vanishes. -/
theorem soliton_tangential_velocity {l l' σ : ℝ}
    (V : ∀ y : M, TangentSpace I y) (f : M → ℝ)
    (hsym : ∀ v w, G v w = G w v)
    (hx : MDifferentiable I 𝓘(ℝ, N) x₀) (hν : MDifferentiable I 𝓘(ℝ, N) ν₀)
    (horth : ∀ y v, G (mvfderiv I x₀ y v) (ν₀ y) = 0)
    (hW : ∀ y v, mvfderiv I ν₀ y v = mvfderiv I x₀ y (W₀ y v))
    (hf : ∀ y, f y = -G (l' • x₀ y) (ν₀ y))
    (hvel : ∀ y, l' • x₀ y =
      (-σ * f y) • ν₀ y - mvfderiv I (fun z => l • x₀ z) y (V y))
    (y : M) (v : TangentSpace I y) :
    G (mvfderiv I ν₀ y v) (mvfderiv I (fun z => l • x₀ z) y (V y)) =
      mvfderiv I f y v := by
  have hd : MDifferentiableAt I 𝓘(ℝ, N) (fun z => l' • x₀ z) y := (hx y).const_smul _
  have hg := (G.mdifferentiable _).comp y hd
  have h₁ : G (mvfderiv I ν₀ y v) (ν₀ y) = 0 := by rw [hW, horth]
  have h₂ : G (mvfderiv I (fun z => l' • x₀ z) y v) (ν₀ y) = 0 := by
    simp [mvfderiv_fun_const_smul, horth]
  rw [funext hf, mvfderiv_fun_neg]
  change _ = -(mvfderiv I (fun z => (G ∘ fun w => l' • x₀ w) z (ν₀ z)) y v)
  rw [TauCeti.mvfderiv_clm_apply hg (hν y), G.mvfderiv_comp_apply hd, h₂]
  simp only [Function.comp_apply, zero_add]
  rw [hsym (l' • x₀ y), hvel]
  simp [h₁]

end Solitons

/-- Dilation of the Weingarten map multiplies every principal curvature by
the inverse scale. -/
theorem soliton_principal_curvature {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : Module.End ℝ V} {v : V} {κ : ℝ} (h : W v = κ • v) (l : ℝ) :
    (l⁻¹ • W) v = (l⁻¹ * κ) • v := by
  rw [LinearMap.smul_apply, h, smul_smul]

/-- The ratio of the largest to the smallest principal curvature is constant
under homothetic expansion or contraction. -/
theorem soliton_curvature_ratio {ι : Type*} {κ : ι → ℝ} {a b l : ℝ}
    (hl : 0 < l) (ha : IsLeast (range κ) a) (hb : IsGreatest (range κ) b) :
    IsLeast (range (fun i => l⁻¹ * κ i)) (l⁻¹ * a) ∧
    IsGreatest (range (fun i => l⁻¹ * κ i)) (l⁻¹ * b) ∧
    (l⁻¹ * b) / (l⁻¹ * a) = b / a := by
  obtain ⟨i, hi⟩ := ha.1
  obtain ⟨j, hj⟩ := hb.1
  refine ⟨⟨⟨i, by simp [hi]⟩, ?_⟩, ⟨⟨j, by simp [hj]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact mul_le_mul_of_nonneg_left (ha.2 (mem_range_self k)) (inv_nonneg.mpr hl.le)
  · rintro _ ⟨k, rfl⟩
    exact mul_le_mul_of_nonneg_left (hb.2 (mem_range_self k)) (inv_nonneg.mpr hl.le)
  · exact mul_div_mul_left _ _ (inv_ne_zero hl.ne')

/-! ## Support functions and the expanding hyperboloid -/

section Minkowski

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  (G : N →L[ℝ] N →L[ℝ] ℝ)

/-- Remark 1.3. Equivariance of the unit normal under an ambient linear
isometry implies invariance of the support function. -/
theorem remark_1_3_support_invariant (L : N →ₗ[ℝ] N) (ν : N → N)
    (hL : ∀ v w, G (L v) (L w) = G v w) (hν : ∀ x, ν (L x) = L (ν x)) (x : N) :
    -G (L x) (ν (L x)) = -G x (ν x) := by
  rw [hν, hL]

/-- Remark 1.4. The support function is positive for a point and a normal
in the interior of the future cone. -/
theorem remark_1_4_support_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ ν₀ : ℝ} {x ν : E} (hx : ‖x‖ < x₀) (hν : ‖ν‖ < ν₀) :
    0 < -(inner ℝ x ν - x₀ * ν₀) := by
  exact neg_pos.mpr (sub_neg.mpr ((real_inner_le_norm x ν).trans_lt
    ((mul_le_mul_of_nonneg_left hν.le (norm_nonneg x)).trans_lt (mul_lt_mul_of_pos_right hx ((norm_nonneg ν).trans_lt hν)))))

/-- Remark 1.5. The position vector of the unit hyperboloid is its future
unit normal. Dilation by the support function solves the expanding normal
flow and attains equality in the differential Harnack estimate. -/
theorem remark_1_5_hyperboloid {p c t : ℝ} (hp1 : 0 < 1 + p) (hc : 0 < c)
    (ht : 0 < t) (y : N) (hy : G y y = -1) :
    let s := fun r : ℝ => ((1 + p) * c * r) ^ ((1 : ℝ) / (1 + p))
    let x := fun r => s r • y
    let f := fun r => c * s r ^ (-p)
    0 < s t ∧ -G (x t) y = s t ∧ HasDerivAt x (f t • y) t ∧
      deriv f t + p / ((p + 1) * t) * f t = 0 := by
  intro s x f
  obtain ⟨hs, hf⟩ := remark_1_5_minkowski_equality hp1 hc ht
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, ?_, hs.smul_const y, ?_⟩
  · simp [x, hy]
  · have he : deriv f t = -(p / ((p + 1) * t)) * f t := hf.deriv
    rw [he]
    ring


/-- The derivatives of every parametrization of the unit hyperboloid are
orthogonal to the position vector. -/
theorem hyperboloid_orthogonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Y : M → N) (hsym : ∀ v w, G v w = G w v)
    (hY : MDifferentiable I 𝓘(ℝ, N) Y) (hunit : ∀ y, G (Y y) (Y y) = -1)
    (y : M) (v : TangentSpace I y) :
    G (mvfderiv I Y y v) (Y y) = 0 := by
  have hg := (G.mdifferentiable _).comp y (hY y)
  have he := TauCeti.mvfderiv_clm_apply hg (hY y) v
  rw [G.mvfderiv_comp_apply (hY y)] at he
  simp [Function.comp_apply, hunit, mvfderiv_const,
    hsym (Y y) (mvfderiv I Y y v)] at he
  linarith

/-- Remark 1.5 for an arbitrary parametrization `Y` of the unit hyperboloid.
Here the normal is `Y` and the Weingarten map is `s⁻¹ • 1`. We compute the speed
from a positive one-homogeneous curvature function and verify the normal flow
and the equality case, including the spatial derivative. -/
theorem hyperboloid_flow_equality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Y : M → N) (hsym : ∀ v w, G v w = G w v)
    (hY : MDifferentiable I 𝓘(ℝ, N) Y) (hunit : ∀ y, G (Y y) (Y y) = -1)
    (F : ∀ y : M, Module.End ℝ (TangentSpace I y) → ℝ)
    {p a t : ℝ} (hp1 : 0 < 1 + p) (ha : 0 < a) (ht : 0 < t)
    (hF : ∀ y, ∀ r : ℝ, 0 < r → F y (r • (1 : Module.End ℝ (TangentSpace I y))) = r * F y 1)
    (haF : ∀ y, F y 1 = a) (y : M) :
    let s := fun r : ℝ => ((1 + p) * (a ^ p) * r) ^ ((1 : ℝ) / (1 + p))
    let x := fun r z => s r • Y z
    let W := fun r (z : M) => (s r)⁻¹ • (1 : Module.End ℝ (TangentSpace I z))
    let f := fun z r => F z (W r z) ^ p
    (∀ v, G (mvfderiv I (x t) y v) (Y y) = 0) ∧
    (∀ v, mvfderiv I Y y v = mvfderiv I (x t) y (W t y v)) ∧
    HasDerivAt (fun r => x r y) (f y t • Y y) t ∧
    mvfderiv I (fun z => f z t) y = 0 ∧
    deriv (f y) t + p / ((p + 1) * t) * f y t = 0 := by
  intro s x W f
  have hc := Real.rpow_pos_of_pos ha p
  have hs : ∀ r : ℝ, 0 < r → 0 < s r := fun r hr => Real.rpow_pos_of_pos (by positivity) _
  have hf (z : M) (r : ℝ) (hr : 0 < r) : f z r = a ^ p * s r ^ (-p) := by
    change F z ((s r)⁻¹ • 1) ^ p = _
    rw [hF _ _ (inv_pos.mpr (hs _ hr)), haF, Real.mul_rpow (by exact (inv_pos.mpr (hs _ hr)).le) ha.le,
      Real.inv_rpow (hs _ hr).le, Real.rpow_neg (hs _ hr).le, mul_comm]
  obtain ⟨_, horth, hW, _⟩ := soliton_scaling I G Y Y (fun _ => 1) F (p := 1) (hs t ht)
    hunit (hyperboloid_orthogonal G I Y hsym hY hunit) (by simp)
    (fun z r hr => by rw [Real.rpow_one]; exact hF z r hr) y
  obtain ⟨_, _, hv, he⟩ := remark_1_5_hyperboloid G hp1 hc ht (Y y) (hunit y)
  refine ⟨horth, hW, ?_, ?_, ?_⟩
  · rw [hf y t ht]
    exact hv
  · rw [funext (fun z => hf z t ht), mvfderiv_const]
  · have hev : f y =ᶠ[𝓝 t] (fun r => a ^ p * s r ^ (-p)) := by
      filter_upwards [lt_mem_nhds ht] with r hr using hf y r hr
    rw [hev.deriv_eq, hf _ _ ht]
    exact he

/-- The scale of the expanding hyperboloid vanishes as time tends to zero. -/
theorem hyperboloid_support_tendsto_zero {p : ℝ} (hp1 : 0 < 1 + p) (c : ℝ) :
    Tendsto (fun r : ℝ => ((1 + p) * c * r) ^ ((1 : ℝ) / (1 + p))) (𝓝[>] 0) (𝓝 0) := by
  have he := one_div_pos.mpr hp1
  have h := (Real.continuous_rpow_const he.le).comp
    (show Continuous (fun r : ℝ => (1 + p) * c * r) by fun_prop)
  simpa only [Function.comp_def, mul_zero, Real.zero_rpow he.ne'] using
    (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- The time coordinate of the future hyperboloid of radius `s` is the graph
of `sqrt (s² + ‖z‖²)`. This graph lies at height at most `s` above the light cone. -/
theorem hyperboloid_cone_bound {E : Type*} [NormedAddCommGroup E] (z : E)
    {s : ℝ} (hs : 0 < s) :
    let a := Real.sqrt (s ^ 2 + ‖z‖ ^ 2)
    0 < a ∧ ‖z‖ ^ 2 - a ^ 2 = -(s ^ 2) ∧ |a - ‖z‖| ≤ s := by
  intro a
  have hsq : a ^ 2 = s ^ 2 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hlo : ‖z‖ ≤ a := by
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith)
  have hhi : a ≤ s + ‖z‖ := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [mul_nonneg hs.le (norm_nonneg z)]⟩
  refine ⟨Real.sqrt_pos.mpr (by positivity), by linarith, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith


/-- As time decreases to zero the expanding hyperboloids converge uniformly,
as graphs over the spatial coordinates, to the future light cone. -/
theorem hyperboloid_tendsto_cone (E : Type*) [NormedAddCommGroup E]
    {p c : ℝ} (hp1 : 0 < 1 + p) (hc : 0 < c) :
    let s := fun r : ℝ => ((1 + p) * c * r) ^ ((1 : ℝ) / (1 + p))
    TendstoUniformly (fun t (z : E) => Real.sqrt (s t ^ 2 + ‖z‖ ^ 2))
      (fun z => ‖z‖) (𝓝[>] 0) := by
  intro s
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(hyperboloid_support_tendsto_zero hp1 c).eventually (gt_mem_nhds hε),
    self_mem_nhdsWithin] with t ht ht'
  have htpos : 0 < t := ht'
  have hs : 0 < s t := Real.rpow_pos_of_pos (by positivity) _
  intro z
  rw [dist_comm, Real.dist_eq]
  exact (hyperboloid_cone_bound z hs).2.2.trans_lt ht

end Minkowski

end HarnackFlows
