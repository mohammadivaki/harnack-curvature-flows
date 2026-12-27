import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Connection Hessian & Classical Parabolic Maximum Principle on Manifolds

This module provides:
1. `connHessian I cov u x v w`: the intrinsic second covariant derivative `(∇² u)_x(v, w)` with
   respect to ANY covariant derivative `cov` on `TM` (including the Levi-Civita connection of a
   time-dependent or negative-definite nondegenerate metric `g̃ = h / f`).
2. `mvfderiv_eq_zero_of_isLocalMin` and `connHessian_self_nonneg_of_isLocalMin`: at any local
   minimum `x₀` of a `C²` function `u : M → ℝ` on a boundaryless manifold `M`, `du_{x₀} = 0` and
   `(∇² u)_{x₀}(v, v) ≥ 0` for all `v ∈ T_{x₀} M` (independent of the connection!).
3. `parabolic_mp_nonneg` & `parabolic_mp_nonpos`: classical parabolic maximum principle on compact
   manifolds `M × [0, T]` and on non-compact manifolds admitting a compact fundamental domain
   `K ⊆ M` (covering co-compact quotients `M / G` in Minkowski space `ℝ^{n,1}`!).
4. `parabolic_mp_inf_mono` & `parabolic_mp_sup_anti`: monotonicity of `inf_x u(x, t)` (when
   `ℒ u ≥ 0`) and antitonicity of `sup_x u(x, t)` (when `ℒ u ≤ 0`).
-/

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

section ConnectionHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Intrinsic connection Hessian `(∇² u)_x(v, w) := v(y ↦ du_y(W y)) - du_x(∇_v W)` for ANY
covariant derivative `cov` on `TM`, where `W` is the canonical smooth extension of `w`. -/
def connHessian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ mvfderiv I u y (FiberBundle.extend E w y)) x v -
    mvfderiv I u x (cov (FiberBundle.extend E w) x v)

/-- For a `C²` real function `g : ℝ → ℝ` with a local minimum at `0`, `g'(0) = 0` and `g''(0) ≥ 0`. -/
theorem deriv2_nonneg_of_isLocalMin {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g t₀) (hmin : IsLocalMin g t₀) :
    deriv g t₀ = 0 ∧ 0 ≤ deriv (deriv g) t₀ := by
  have hd0 : deriv g t₀ = 0 := hmin.deriv_eq_zero
  refine ⟨hd0, ?_⟩
  have h1 : ContDiffAt ℝ (1 : ℕ∞) g t₀ := by exact_mod_cast hg.of_le (by norm_num)
  have hdiff_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g t :=
    (h1.eventually (by simp)).mono fun t ht => ht.differentiableAt one_ne_zero
  have hd1_diff : DifferentiableAt ℝ (deriv g) t₀ := by
    let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have h1 : DifferentiableAt ℝ (fderiv ℝ g) t₀ :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : deriv g = fun t => ev (fderiv ℝ g t) := by
      funext t; rfl
    rw [heq]
    exact ev.differentiableAt.comp t₀ h1
  -- Suppose for contradiction `deriv (deriv g) t₀ < 0`.
  by_contra hlt
  push Not at hlt
  -- Then `deriv g` is strictly decreasing near `t₀` and `deriv g t₀ = 0`, so `deriv g t < 0` for `t > t₀` near `t₀`!
  have htend : Tendsto (fun t : ℝ => (deriv g t - deriv g t₀) / (t - t₀)) (𝓝[>] t₀)
      (𝓝 (deriv (deriv g) t₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd1_diff.hasDerivAt).mono_left
      (nhdsWithin_mono t₀ (fun t (ht : t ∈ Set.Ioi t₀) => ne_of_gt ht))
    have hfun : (fun t : ℝ => (deriv g t - deriv g t₀) / (t - t₀)) = slope (deriv g) t₀ := by
      funext t; simp [slope_def_field]
    rw [hfun]; exact h
  have hneg_slope : ∀ᶠ t in 𝓝[>] t₀, (deriv g t - deriv g t₀) / (t - t₀) < 0 :=
    htend.eventually (gt_mem_nhds hlt)
  have hmin_ev : ∀ᶠ t in 𝓝[>] t₀, g t₀ ≤ g t :=
    hmin.filter_mono nhdsWithin_le_nhds
  have hdiff_gt : ∀ᶠ t in 𝓝[>] t₀, DifferentiableAt ℝ g t :=
    hdiff_ev.filter_mono nhdsWithin_le_nhds
  -- Pick `δ > 0` so on `(t₀, t₀ + δ)` we have `deriv g < 0`, `DifferentiableAt`, and `g t₀ ≤ g t`!
  have hall : ∀ᶠ t in 𝓝[>] t₀,
      (deriv g t - deriv g t₀) / (t - t₀) < 0 ∧ g t₀ ≤ g t ∧ DifferentiableAt ℝ g t :=
    hneg_slope.and (hmin_ev.and hdiff_gt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ_pos, hδ⟩ := hall
  let b : ℝ := t₀ + δ / 2
  have hb : b = t₀ + δ / 2 := rfl
  have htb : t₀ < b := by linarith
  have hcont : ContinuousOn g (Set.Icc t₀ b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt'
    · exact (hg.continuousAt).continuousWithinAt
    · have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt')]; linarith [ht.2, hb]
      exact (hδ hdist hlt').2.2.continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ g (Set.Ioo t₀ b) := by
    intro t ht
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hb]
    exact (hδ hdist ht.1).2.2.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g htb hcont hdiff_on
  have hc_dist : dist c t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2, hb]
  have hc_neg : (deriv g c - deriv g t₀) / (c - t₀) < 0 := (hδ hc_dist hc.1).1
  rw [hd0, sub_zero] at hc_neg
  have hdc_neg : deriv g c < 0 := by
    have hpos : 0 < c - t₀ := sub_pos.mpr hc.1
    have hmul := mul_neg_of_neg_of_pos hc_neg hpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
  have hb_dist : dist b t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htb)]; linarith [hb]
  have hgb_ge : g t₀ ≤ g b := (hδ hb_dist htb).2.1
  have hslope_nn : 0 ≤ (g b - g t₀) / (b - t₀) :=
    div_nonneg (sub_nonneg.mpr hgb_ge) (le_of_lt (sub_pos.mpr htb))
  linarith

/-- At a local minimum `x₀` of a `C¹` function `u : M → ℝ` on a boundaryless manifold `M`,
`mvfderiv I u x₀ = 0`. -/
theorem mvfderiv_eq_zero_of_isLocalMin [BoundarylessManifold I M] {u : M → ℝ} {x₀ : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x₀) (hmin : IsLocalMin u x₀) :
    mvfderiv I u x₀ = 0 := by
  ext v
  obtain ⟨γ, hγ0, hγ_sm, hγ_vel⟩ :=
    TauCeti.Manifold.exists_contMDiff_curveVelocity_eq (I := I) (n := 2) x₀
      BoundarylessManifold.isInteriorPoint v 0
  have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 0 := (hγ_sm 0).mdifferentiableAt (by norm_num)
  have hu' : MDifferentiableAt I 𝓘(ℝ) u (γ 0) := by rwa [hγ0]
  have huγ : HasDerivAt (u ∘ γ) (mvfderiv I u (γ 0) (TauCeti.Manifold.curveVelocity I γ 0)) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve hu' (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)
  have hmin_γ : IsLocalMin (u ∘ γ) 0 :=
    (hγ_sm 0).continuousAt.eventually (by rwa [hγ0] : ∀ᶠ y in 𝓝 (γ 0), u (γ 0) ≤ u y)
  have h0 : deriv (u ∘ γ) 0 = 0 := hmin_γ.deriv_eq_zero
  rw [huγ.deriv, hγ_vel] at h0
  subst hγ0; exact h0

/-- At a local minimum `x₀` of a `C²` function `u : M → ℝ` on a boundaryless manifold `M`,
the connection Hessian `connHessian I cov u x₀ v v ≥ 0` for ANY covariant derivative `cov`! -/
theorem connHessian_self_nonneg_of_isLocalMin [BoundarylessManifold I M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} {x₀ : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x₀) (hmin : IsLocalMin u x₀)
    (v : TangentSpace I x₀) :
    0 ≤ connHessian I cov u x₀ v v := by
  have hdu0 : mvfderiv I u x₀ = 0 :=
    mvfderiv_eq_zero_of_isLocalMin I (hu.mdifferentiableAt (by norm_num)) hmin
  unfold connHessian
  rw [hdu0, show (0 : TangentSpace I x₀ →L[ℝ] ℝ) _ = 0 from rfl, sub_zero,
    TauCeti.mvfderiv_mvfderiv_extend_eq_criticalHessian hu BoundarylessManifold.isInteriorPoint]
  exact (hu.of_le (by norm_num)).criticalHessian_self_nonneg_of_isLocalMin
    BoundarylessManifold.isInteriorPoint hmin v

/-- At a local maximum `x₀` of a `C¹` function `u : M → ℝ` on a boundaryless manifold `M`,
`mvfderiv I u x₀ = 0`. -/
theorem mvfderiv_eq_zero_of_isLocalMax [BoundarylessManifold I M] {u : M → ℝ} {x₀ : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x₀) (hmax : IsLocalMax u x₀) :
    mvfderiv I u x₀ = 0 := by
  ext v
  obtain ⟨γ, hγ0, hγ_sm, hγ_vel⟩ :=
    TauCeti.Manifold.exists_contMDiff_curveVelocity_eq (I := I) (n := 2) x₀
      BoundarylessManifold.isInteriorPoint v 0
  have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 0 := (hγ_sm 0).mdifferentiableAt (by norm_num)
  have hu' : MDifferentiableAt I 𝓘(ℝ) u (γ 0) := by rwa [hγ0]
  have huγ : HasDerivAt (u ∘ γ) (mvfderiv I u (γ 0) (TauCeti.Manifold.curveVelocity I γ 0)) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve hu' (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)
  have hmax_γ : IsLocalMax (u ∘ γ) 0 :=
    (hγ_sm 0).continuousAt.eventually (by rwa [hγ0] : ∀ᶠ y in 𝓝 (γ 0), u y ≤ u (γ 0))
  have h0 : deriv (u ∘ γ) 0 = 0 := hmax_γ.deriv_eq_zero
  rw [huγ.deriv, hγ_vel] at h0
  subst hγ0; exact h0

/-- At a local maximum `x₀` of a `C²` function `u : M → ℝ` on a boundaryless manifold `M`,
the connection Hessian `connHessian I cov u x₀ v v ≤ 0` for ANY covariant derivative `cov`! -/
theorem connHessian_self_nonpos_of_isLocalMax [BoundarylessManifold I M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} {x₀ : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x₀) (hmax : IsLocalMax u x₀)
    (v : TangentSpace I x₀) :
    connHessian I cov u x₀ v v ≤ 0 := by
  have hdu0 : mvfderiv I u x₀ = 0 :=
    mvfderiv_eq_zero_of_isLocalMax I (hu.mdifferentiableAt (by norm_num)) hmax
  unfold connHessian
  rw [hdu0, show (0 : TangentSpace I x₀ →L[ℝ] ℝ) _ = 0 from rfl, sub_zero,
    TauCeti.mvfderiv_mvfderiv_extend_eq_criticalHessian hu BoundarylessManifold.isInteriorPoint]
  exact (hu.of_le (by norm_num)).criticalHessian_self_nonpos_of_isLocalMax
    BoundarylessManifold.isInteriorPoint hmax v

end ConnectionHessian

/-! ## Classical Parabolic Maximum Principle (Compact & Co-Compact Manifolds) -/

section ParabolicMaximumPrinciple

/-- **Left-derivative sign at a minimum on `[0, T]`**:
if `g : ℝ → ℝ` is differentiable at `t₀ ∈ (0, T]` and attains a minimum on `[0, T]` at `t₀`,
then `deriv g t₀ ≤ 0`. -/
theorem deriv_nonpos_of_isMinOn_Icc {g : ℝ → ℝ} {T t₀ : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hdiff : DifferentiableAt ℝ g t₀) (hmin : IsMinOn g (Set.Icc 0 T) t₀) :
    deriv g t₀ ≤ 0 := by
  have htend : Tendsto (fun t : ℝ => (g t - g t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 (deriv g t₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono t₀ (fun t (ht : t ∈ Set.Iio t₀) => ne_of_lt ht))
    have hfun : (fun t : ℝ => (g t - g t₀) / (t - t₀)) = slope g t₀ := by
      funext t; simp [slope_def_field]
    rw [hfun]; exact h
  have hnp : ∀ᶠ t in 𝓝[<] t₀, (g t - g t₀) / (t - t₀) ≤ 0 := by
    have hmem : Set.Ioo (0 : ℝ) t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT ht₀_pos
    filter_upwards [hmem] with t ht
    have hge : g t₀ ≤ g t := hmin ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) ht₀_le⟩
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (le_of_lt (sub_neg.mpr ht.2))
  exact le_of_tendsto htend hnp

/-- **Parabolic Maximum Principle (Co-Compact / Compact Fundamental Domain Form)**:
Let `M` be a topological space with a compact subset `K ⊆ M` such that at every time `t ∈ [0, T]`,
every value `q(x, t)` is realized at some `y ∈ K` (e.g., `K = M` when `M` is compact, or a compact
fundamental domain `K` of a co-compact group action `M / G`!).
Assume:
1. `q : M → ℝ → ℝ` is jointly continuous on `M × [0, T]` and differentiable in `t` on `M × (0, T]`,
2. `0 ≤ q x 0` for all `x ∈ M`,
3. There exists a constant `C₀ ≥ 0` such that at every `(x, t) ∈ M × (0, T]` where `x` is a global
   spatial minimum of `y ↦ q y t` with `q x t < 0`, we have `deriv (q x) t ≥ -C₀ * |q x t|`
   (equivalently `deriv (q x) t ≥ c(x, t) * q x t` with `|c(x, t)| ≤ C₀`).
Then **`0 ≤ q x t` for all `x ∈ M` and all `t ∈ [0, T]`**! -/
theorem parabolic_mp_nonneg_of_fundamental {M : Type*} [TopologicalSpace M]
    {K : Set M} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T)
    {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T))
    (hfund : ∀ x : M, ∀ t ∈ Set.Icc 0 T, ∃ y ∈ K, q x t = q y t)
    (hdiff_t : ∀ x : M, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (q x) t)
    (hinit : ∀ x : M, 0 ≤ q x 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hpde_min : ∀ x : M, ∀ t ∈ Set.Ioc 0 T,
      IsMinOn (fun y => q y t) Set.univ x → q x t < 0 →
      -C₀ * |q x t| ≤ deriv (q x) t) :
    ∀ x : M, ∀ t ∈ Set.Icc 0 T, 0 ≤ q x t := by
  intro x_arg t_arg ht_arg
  by_contra hlt_arg
  push Not at hlt_arg
  obtain ⟨y_arg, hy_argK, hy_eq⟩ := hfund x_arg t_arg ht_arg
  have hK_ne : (K ×ˢ Set.Icc 0 T).Nonempty := ⟨(y_arg, 0), hy_argK, le_rfl, hT⟩
  let lam : ℝ := C₀ + 1
  have hlam_pos : 0 < lam := by linarith
  let w : M × ℝ → ℝ := fun p => Real.exp (-lam * p.2) * q p.1 p.2
  have hw_cont : ContinuousOn w (K ×ˢ Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hcont
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀K, ht₀Icc⟩, hw_min⟩ := (hK.prod isCompact_Icc).exists_isMinOn hK_ne hw_cont
  -- Check `w (x₀, t₀) < 0`!
  have hw_neg : w (x₀, t₀) < 0 := by
    have hle : w (x₀, t₀) ≤ w (y_arg, t_arg) := hw_min ⟨hy_argK, ht_arg⟩
    have hneg_arg : w (y_arg, t_arg) < 0 := by
      simp only [w, ← hy_eq]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hlt_arg
    exact lt_of_le_of_lt hle hneg_arg
  have hq0_neg : q x₀ t₀ < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ w (x₀, t₀) := mul_nonneg (le_of_lt (Real.exp_pos _)) hge
    linarith
  -- Since `q x₀ 0 ≥ 0`, we MUST have `t₀ > 0`!
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀Icc.1 with h0 | hpos
    · exfalso
      have h0' : t₀ = 0 := h0.symm
      have := hinit x₀
      rw [h0'] at hq0_neg
      linarith
    · exact hpos
  -- Show `x₀` is a GLOBAL spatial minimum of `y ↦ q y t₀` on ALL of `M`!
  have hmin_space : IsMinOn (fun y => q y t₀) Set.univ x₀ := by
    intro y _
    obtain ⟨yK, hyKK, hyK_eq⟩ := hfund y t₀ ht₀Icc
    have hle : w (x₀, t₀) ≤ w (yK, t₀) := hw_min ⟨hyKK, ht₀Icc⟩
    simp only [w, ← hyK_eq] at hle
    exact le_of_mul_le_mul_left hle (Real.exp_pos _)
  -- Show `t₀` is a minimum of `t ↦ w (x₀, t)` on `[0, T]`, hence `deriv (t ↦ w (x₀, t)) t₀ ≤ 0`!
  have hmin_time : IsMinOn (fun t => w (x₀, t)) (Set.Icc 0 T) t₀ := fun t ht =>
    hw_min ⟨hx₀K, ht⟩
  have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-lam * t)) (-lam * Real.exp (-lam * t₀)) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ => -lam * t) (-lam) t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (-lam)
    have h := hlin.exp
    simpa only [mul_comm (Real.exp _)] using h
  have hq_d : HasDerivAt (q x₀) (deriv (q x₀) t₀) t₀ :=
    (hdiff_t x₀ t₀ ⟨ht₀_pos, ht₀Icc.2⟩).hasDerivAt
  have hw_d : HasDerivAt (fun t => w (x₀, t))
      ((-lam * Real.exp (-lam * t₀)) * q x₀ t₀ + Real.exp (-lam * t₀) * deriv (q x₀) t₀) t₀ :=
    hexp_d.fun_mul hq_d
  have hw_d_np : deriv (fun t => w (x₀, t)) t₀ ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_pos ht₀Icc.2 hw_d.differentiableAt hmin_time
  rw [hw_d.deriv] at hw_d_np
  have hdt_le : deriv (q x₀) t₀ ≤ lam * q x₀ t₀ := by
    have hexp_pos : 0 < Real.exp (-lam * t₀) := Real.exp_pos _
    have h1 : Real.exp (-lam * t₀) * (deriv (q x₀) t₀ - lam * q x₀ t₀) ≤ 0 := by linarith
    have h2 : deriv (q x₀) t₀ - lam * q x₀ t₀ ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 hexp_pos
    linarith
  have hpde := hpde_min x₀ t₀ ⟨ht₀_pos, ht₀Icc.2⟩ hmin_space hq0_neg
  rw [abs_of_neg hq0_neg] at hpde
  -- `hpde : C₀ * q x₀ t₀ ≤ deriv (q x₀) t₀`, while `hdt_le : deriv (q x₀) t₀ ≤ (C₀ + 1) * q x₀ t₀`,
  -- contradicting `q x₀ t₀ < 0`!
  nlinarith

/-- **Compact-manifold specialization** of `parabolic_mp_nonneg_of_fundamental` (`K = Set.univ`). -/
theorem parabolic_mp_nonneg {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {T : ℝ} (hT : 0 ≤ T) {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hdiff_t : ∀ x : M, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (q x) t)
    (hinit : ∀ x : M, 0 ≤ q x 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hpde_min : ∀ x : M, ∀ t ∈ Set.Ioc 0 T,
      IsMinOn (fun y => q y t) Set.univ x → q x t < 0 →
      -C₀ * |q x t| ≤ deriv (q x) t) :
    ∀ x : M, ∀ t ∈ Set.Icc 0 T, 0 ≤ q x t :=
  parabolic_mp_nonneg_of_fundamental isCompact_univ hT hcont
    (fun x _ _ => ⟨x, Set.mem_univ x, rfl⟩) hdiff_t hinit C₀ hC₀ hpde_min

/-- **Reversed Parabolic Maximum Principle (`q ≤ 0`)** (for `-1 < p < 0` in Theorem 1.1 / 5.3!):
follows immediately by applying `parabolic_mp_nonneg_of_fundamental` to `-q`. -/
theorem parabolic_mp_nonpos_of_fundamental {M : Type*} [TopologicalSpace M]
    {K : Set M} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T)
    {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T))
    (hfund : ∀ x : M, ∀ t ∈ Set.Icc 0 T, ∃ y ∈ K, q x t = q y t)
    (hdiff_t : ∀ x : M, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (q x) t)
    (hinit : ∀ x : M, q x 0 ≤ 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hpde_max : ∀ x : M, ∀ t ∈ Set.Ioc 0 T,
      IsMaxOn (fun y => q y t) Set.univ x → 0 < q x t →
      deriv (q x) t ≤ C₀ * |q x t|) :
    ∀ x : M, ∀ t ∈ Set.Icc 0 T, q x t ≤ 0 := by
  have hneg := parabolic_mp_nonneg_of_fundamental hK hT (q := fun x t => -q x t) hcont.neg
    (fun x t ht => by obtain ⟨y, hyK, hy⟩ := hfund x t ht; exact ⟨y, hyK, by simp [hy]⟩)
    (fun x t ht => (hdiff_t x t ht).neg)
    (fun x => by simpa using hinit x) C₀ hC₀
    (fun x t ht hmin hneg_x => by
      have hmax : IsMaxOn (fun y => q y t) Set.univ x := isMaxOn_iff.mpr fun y _ => by
        have := isMinOn_iff.mp hmin y (Set.mem_univ y); linarith
      have hpos : 0 < q x t := by linarith
      have h := hpde_max x t ht hmax hpos
      have hd : deriv (fun s => -q x s) t = -deriv (q x) t := by
        exact (hdiff_t x t ht).hasDerivAt.fun_neg.deriv
      rw [hd, abs_neg]
      linarith)
  intro x t ht
  have := hneg x t ht
  linarith

/-- **Monotonicity of `inf_x u(x, t)`** (for `p = -1`, inverse-convex `F` in Theorem 1.1 / 5.3!):
if `deriv (u x) t ≥ 0` at every spatial minimum `(x, t)` on `M × (t₁, t₂]`, then
`∀ x ∈ M, (⨅ y, u y t₁) ≤ u x t₂` (hence `t ↦ ⨅ y, u y t` is nondecreasing!). -/
theorem parabolic_mp_inf_mono_of_fundamental {M : Type*} [TopologicalSpace M] [Nonempty M]
    {K : Set M} (hK : IsCompact K) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {u : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => u p.1 p.2) (K ×ˢ Set.Icc t₁ t₂))
    (hfund : ∀ x : M, ∀ t ∈ Set.Icc t₁ t₂, ∃ y ∈ K, u x t = u y t)
    (hdiff_t : ∀ x : M, ∀ t ∈ Set.Ioc t₁ t₂, DifferentiableAt ℝ (u x) t)
    (hpde_min : ∀ x : M, ∀ t ∈ Set.Ioc t₁ t₂,
      IsMinOn (fun y => u y t) Set.univ x → 0 ≤ deriv (u x) t) :
    ∀ x : M, (⨅ y : M, u y t₁) ≤ u x t₂ := by
  let m : ℝ := ⨅ y : M, u y t₁
  have hbdd : BddBelow (Set.range (fun y : M => u y t₁)) := by
    have hx_ex : ∃ y₀ ∈ K, u (Classical.arbitrary M) t₁ = u y₀ t₁ :=
      hfund (Classical.arbitrary M) t₁ ⟨le_rfl, ht₁₂⟩
    have hK_ne : K.Nonempty := ⟨hx_ex.choose, hx_ex.choose_spec.1⟩
    have hcu : ContinuousOn (fun y => u y t₁) K :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, ⟨le_rfl, ht₁₂⟩⟩)
    obtain ⟨y_min, _, hy_min⟩ := hK.exists_isMinOn hK_ne hcu
    refine ⟨u y_min t₁, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨yK, hyKK, hy_eq⟩ := hfund x t₁ ⟨le_rfl, ht₁₂⟩
    change u y_min t₁ ≤ u x t₁
    rw [hy_eq]; exact hy_min hyKK
  let q : M → ℝ → ℝ := fun x s => u x (t₁ + s) - m
  have hq_nn := parabolic_mp_nonneg_of_fundamental hK (sub_nonneg.mpr ht₁₂) (q := q)
    (by
      have hmap : ContinuousOn (fun p : M × ℝ => (p.1, t₁ + p.2)) (K ×ˢ Set.Icc 0 (t₂ - t₁)) :=
        (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
      have hcomp := hcont.comp hmap (fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      exact hcomp.sub continuousOn_const)
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x s hs => by
      have h1 : HasDerivAt (fun r : ℝ => t₁ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₁
      have h2 := (hdiff_t x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt.comp s h1
      exact (h2.sub_const m).differentiableAt)
    (fun x => by
      simp only [q, add_zero, sub_nonneg, m]
      exact ciInf_le hbdd x)
    0 le_rfl
    (fun x s hs hmin _ => by
      have hmin_u : IsMinOn (fun y => u y (t₁ + s)) Set.univ x := isMinOn_iff.mpr fun y _ => by
        have := isMinOn_iff.mp hmin y (Set.mem_univ y)
        change u x (t₁ + s) - m ≤ u y (t₁ + s) - m at this; linarith
      have h1 : HasDerivAt (fun r : ℝ => t₁ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₁
      have h2 := (hdiff_t x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt.comp s h1
      have hd : deriv (q x) s = deriv (u x) (t₁ + s) := by
        change deriv (fun r => (u x ∘ HAdd.hAdd t₁) r - m) s = _
        rw [(h2.sub_const m).deriv, mul_one]
      rw [hd, neg_zero, zero_mul]
      exact hpde_min x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hmin_u)
  intro x
  have h := hq_nn x (t₂ - t₁) ⟨sub_nonneg.mpr ht₁₂, le_rfl⟩
  simp only [q, add_sub_cancel, sub_nonneg, m] at h
  exact h

/-- **Antitonicity of `sup_x u(x, t)`** (for `p = -1`, inverse-concave `F` in Theorem 1.1 / 5.3!):
if `deriv (u x) t ≤ 0` at every spatial maximum `(x, t)` on `M × (t₁, t₂]`, then
`∀ x ∈ M, u x t₂ ≤ ⨆ y, u y t₁` (hence `t ↦ ⨆ y, u y t` is nonincreasing!). -/
theorem parabolic_mp_sup_anti_of_fundamental {M : Type*} [TopologicalSpace M] [Nonempty M]
    {K : Set M} (hK : IsCompact K) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {u : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => u p.1 p.2) (K ×ˢ Set.Icc t₁ t₂))
    (hfund : ∀ x : M, ∀ t ∈ Set.Icc t₁ t₂, ∃ y ∈ K, u x t = u y t)
    (hdiff_t : ∀ x : M, ∀ t ∈ Set.Ioc t₁ t₂, DifferentiableAt ℝ (u x) t)
    (hpde_max : ∀ x : M, ∀ t ∈ Set.Ioc t₁ t₂,
      IsMaxOn (fun y => u y t) Set.univ x → deriv (u x) t ≤ 0) :
    ∀ x : M, u x t₂ ≤ ⨆ y : M, u y t₁ := by
  let M₀ : ℝ := ⨆ y : M, u y t₁
  have hbdd : BddAbove (Set.range (fun y : M => u y t₁)) := by
    have hx_ex : ∃ y₀ ∈ K, u (Classical.arbitrary M) t₁ = u y₀ t₁ :=
      hfund (Classical.arbitrary M) t₁ ⟨le_rfl, ht₁₂⟩
    have hK_ne : K.Nonempty := ⟨hx_ex.choose, hx_ex.choose_spec.1⟩
    have hcu : ContinuousOn (fun y => u y t₁) K :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, ⟨le_rfl, ht₁₂⟩⟩)
    obtain ⟨y_max, _, hy_max⟩ := hK.exists_isMaxOn hK_ne hcu
    refine ⟨u y_max t₁, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨yK, hyKK, hy_eq⟩ := hfund x t₁ ⟨le_rfl, ht₁₂⟩
    change u x t₁ ≤ u y_max t₁
    rw [hy_eq]; exact hy_max hyKK
  let q : M → ℝ → ℝ := fun x s => u x (t₁ + s) - M₀
  have hq_np := parabolic_mp_nonpos_of_fundamental hK (sub_nonneg.mpr ht₁₂) (q := q)
    (by
      have hmap : ContinuousOn (fun p : M × ℝ => (p.1, t₁ + p.2)) (K ×ˢ Set.Icc 0 (t₂ - t₁)) :=
        (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
      have hcomp := hcont.comp hmap (fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      exact hcomp.sub continuousOn_const)
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x s hs => by
      have h1 : HasDerivAt (fun r : ℝ => t₁ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₁
      have h2 := (hdiff_t x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt.comp s h1
      exact (h2.sub_const M₀).differentiableAt)
    (fun x => by
      simp only [q, add_zero, sub_nonpos, M₀]
      exact le_ciSup hbdd x)
    0 le_rfl
    (fun x s hs hmax _ => by
      have hmax_u : IsMaxOn (fun y => u y (t₁ + s)) Set.univ x := isMaxOn_iff.mpr fun y _ => by
        have := isMaxOn_iff.mp hmax y (Set.mem_univ y)
        change u y (t₁ + s) - M₀ ≤ u x (t₁ + s) - M₀ at this; linarith
      have h1 : HasDerivAt (fun r : ℝ => t₁ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₁
      have h2 := (hdiff_t x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt.comp s h1
      have hd : deriv (q x) s = deriv (u x) (t₁ + s) := by
        change deriv (fun r => (u x ∘ HAdd.hAdd t₁) r - M₀) s = _
        rw [(h2.sub_const M₀).deriv, mul_one]
      rw [hd, zero_mul]
      exact hpde_max x (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hmax_u)
  intro x
  have h := hq_np x (t₂ - t₁) ⟨sub_nonneg.mpr ht₁₂, le_rfl⟩
  simp only [q, add_sub_cancel, sub_nonpos, M₀] at h
  exact h

end ParabolicMaximumPrinciple

end HarnackFlows
