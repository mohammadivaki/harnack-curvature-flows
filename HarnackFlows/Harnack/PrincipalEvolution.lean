import HarnackFlows.Curvature.OperatorFunctions
import HarnackFlows.PDE.ParabolicMP
import HarnackFlows.PDE.MoserHarnack
import HarnackFlows.Geometry.FlowCalculus
import HarnackFlows.Geometry.EvolutionEqs

/-!
# Principal frames and the evolution inequality in the Einstein case

The derivation of the estimate at a spatial minimum uses the general
identity in Lemma 3.7. We keep the curvature term from differentiating
the weight throughout this calculation.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

/-! ## 1. Parabolic Maximum Principle on Fundamental Compact Domain `K` -/

section FundamentalMP

/-- Variant of `parabolic_mp_nonneg_of_fundamental` where the PDE inequality is only required at
points `x ∈ K` (since the space-time minimum `(x₀, t₀)` is selected inside `K × [0, T]`). -/
theorem parabolic_mp_nonneg_of_fundamental_onK {M : Type*} [TopologicalSpace M]
    {K : Set M} (hK : IsCompact K) {T : ℝ} (_hT : 0 ≤ T)
    {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T))
    (hfund : ∀ x : M, ∀ t ∈ Set.Icc 0 T, ∃ y ∈ K, q x t = q y t)
    (hdiff_t : ∀ x ∈ K, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (q x) t)
    (hinit : ∀ x ∈ K, 0 ≤ q x 0)
    (C₀ : ℝ) (_hC₀ : 0 ≤ C₀)
    (hpde_min : ∀ x ∈ K, ∀ t ∈ Set.Ioc 0 T,
      IsMinOn (fun y => q y t) Set.univ x → q x t < 0 →
      -C₀ * |q x t| ≤ deriv (q x) t) :
    ∀ x : M, ∀ t ∈ Set.Icc 0 T, 0 ≤ q x t := by
  intro x_arg t_arg ht_arg
  by_contra hlt_arg
  push Not at hlt_arg
  obtain ⟨y_arg, hy_argK, hy_eq⟩ := hfund x_arg t_arg ht_arg
  have hK_ne : (K ×ˢ Set.Icc 0 T).Nonempty := ⟨(y_arg, t_arg), hy_argK, ht_arg⟩
  let lam : ℝ := C₀ + 1
  let w : M × ℝ → ℝ := fun p => Real.exp (-lam * p.2) * q p.1 p.2
  have hw_cont : ContinuousOn w (K ×ˢ Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hcont
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀K, ht₀Icc⟩, hw_min⟩ := (hK.prod isCompact_Icc).exists_isMinOn hK_ne hw_cont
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
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀Icc.1 with h0 | hpos
    · exfalso
      have h0' : t₀ = 0 := h0.symm
      have := hinit x₀ hx₀K
      rw [h0'] at hq0_neg
      linarith
    · exact hpos
  have hmin_space : IsMinOn (fun y => q y t₀) Set.univ x₀ := by
    intro y _
    obtain ⟨yK, hyKK, hyK_eq⟩ := hfund y t₀ ht₀Icc
    have hle : w (x₀, t₀) ≤ w (yK, t₀) := hw_min ⟨hyKK, ht₀Icc⟩
    simp only [w, ← hyK_eq] at hle
    exact le_of_mul_le_mul_left hle (Real.exp_pos _)
  have hmin_time : IsMinOn (fun t => w (x₀, t)) (Set.Icc 0 T) t₀ := fun t ht =>
    hw_min ⟨hx₀K, ht⟩
  have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-lam * t)) (-lam * Real.exp (-lam * t₀)) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ => -lam * t) (-lam) t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (-lam)
    simpa only [mul_comm (Real.exp _)] using hlin.exp
  have hq_d : HasDerivAt (q x₀) (deriv (q x₀) t₀) t₀ :=
    (hdiff_t x₀ hx₀K t₀ ⟨ht₀_pos, ht₀Icc.2⟩).hasDerivAt
  have hw_d := hexp_d.fun_mul hq_d
  have hw_d_np : deriv (fun t => w (x₀, t)) t₀ ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_pos ht₀Icc.2 hw_d.differentiableAt hmin_time
  rw [hw_d.deriv] at hw_d_np
  have hdt_le : deriv (q x₀) t₀ ≤ lam * q x₀ t₀ := by
    have h1 : Real.exp (-lam * t₀) * (deriv (q x₀) t₀ - lam * q x₀ t₀) ≤ 0 := by linarith
    have h2 : deriv (q x₀) t₀ - lam * q x₀ t₀ ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
    linarith
  have hpde := hpde_min x₀ hx₀K t₀ ⟨ht₀_pos, ht₀Icc.2⟩ hmin_space hq0_neg
  rw [abs_of_neg hq0_neg] at hpde
  nlinarith

/-- Reversed `onK` maximum principle (`q ≤ 0` on `M × [0, T]`). -/
theorem parabolic_mp_nonpos_of_fundamental_onK {M : Type*} [TopologicalSpace M]
    {K : Set M} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T)
    {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T))
    (hfund : ∀ x : M, ∀ t ∈ Set.Icc 0 T, ∃ y ∈ K, q x t = q y t)
    (hdiff_t : ∀ x ∈ K, ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (q x) t)
    (hinit : ∀ x ∈ K, q x 0 ≤ 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hpde_max : ∀ x ∈ K, ∀ t ∈ Set.Ioc 0 T,
      IsMaxOn (fun y => q y t) Set.univ x → 0 < q x t →
      deriv (q x) t ≤ C₀ * |q x t|) :
    ∀ x : M, ∀ t ∈ Set.Icc 0 T, q x t ≤ 0 := by
  have hneg := parabolic_mp_nonneg_of_fundamental_onK hK hT (q := fun x t => -q x t) hcont.neg
    (fun x t ht => by obtain ⟨y, hyK, hy⟩ := hfund x t ht; exact ⟨y, hyK, by simp [hy]⟩)
    (fun x hx t ht => (hdiff_t x hx t ht).neg)
    (fun x hx => by simpa using hinit x hx) C₀ hC₀
    (fun x hx t ht hmin hneg_x => by
      have hmax : IsMaxOn (fun y => q y t) Set.univ x := isMaxOn_iff.mpr fun y _ => by
        have := isMinOn_iff.mp hmin y (Set.mem_univ y); linarith
      have hpos : 0 < q x t := by linarith
      have h := hpde_max x hx t ht hmax hpos
      have hd : deriv (fun s => -q x s) t = -deriv (q x) t :=
        (hdiff_t x hx t ht).hasDerivAt.fun_neg.deriv
      rw [hd, abs_neg]
      linarith)
  intro x t ht
  linarith [hneg x t ht]

/-- Helper: if `(t - ε) * a + c ≥ 0` for all `ε ∈ (0, t)`, then `t * a + c ≥ 0`. -/
lemma nonneg_of_shifted_nonneg {t a c : ℝ} (ht : 0 < t)
    (h : ∀ ε : ℝ, 0 < ε → ε < t → 0 ≤ (t - ε) * a + c) : 0 ≤ t * a + c := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := -(t * a + c)
  have hδ : 0 < δ := by linarith
  have ha1 : 0 < |a| + 1 := by positivity
  let ε : ℝ := min (t / 2) (δ / (2 * (|a| + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ (by linarith))
  have hε_lt : ε < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le : ε ≤ δ / (2 * (|a| + 1)) := min_le_right _ _
  have hεa : -(ε * a) ≤ δ / 2 := by
    have h1 : ε * |a| ≤ ε * (|a| + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
    have h2 : ε * (|a| + 1) ≤ δ / (2 * (|a| + 1)) * (|a| + 1) :=
      mul_le_mul_of_nonneg_right hε_le (le_of_lt ha1)
    have h3 : δ / (2 * (|a| + 1)) * (|a| + 1) = δ / 2 := by field_simp [ne_of_gt ha1]
    have h4 : -a ≤ |a| := neg_le_abs a
    have h5 : -(ε * a) = ε * (-a) := by ring
    have h6 : ε * (-a) ≤ ε * |a| := mul_le_mul_of_nonneg_left h4 (le_of_lt hε_pos)
    linarith
  have h1 := h ε hε_pos hε_lt
  have hexp : (t - ε) * a + c = (t * a + c) + -(ε * a) := by ring
  linarith

/-- Helper: if `(t - ε) * a + c ≤ 0` for all `ε ∈ (0, t)`, then `t * a + c ≤ 0`. -/
lemma nonpos_of_shifted_nonpos {t a c : ℝ} (ht : 0 < t)
    (h : ∀ ε : ℝ, 0 < ε → ε < t → (t - ε) * a + c ≤ 0) : t * a + c ≤ 0 := by
  have h1 := nonneg_of_shifted_nonneg (a := -a) (c := -c) ht fun ε hε hεt => by
    have := h ε hε hεt; linarith
  linarith

/-- Existence of a uniform `|·|` bound for a continuous real function on a compact set. -/
lemma exists_abs_bound_on_compact {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {g : X → ℝ} (hg : ContinuousOn g S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, |g x| ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ hx => hx.elim⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne hg.abs
    exact ⟨|g x₀|, abs_nonneg _, fun x hx => hmax hx⟩

end FundamentalMP

/-! ## 2. Intrinsic Ambient Curvature Predicates (`Locally Symmetric`, `Flat`, `Spaceform`, `Einstein`) -/

section AmbientCurvature

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  (gN : ContMDiffNondegenerateMetric (I := IN) (M := N))

/-- Locally symmetric semi-Riemannian manifold: parallel curvature tensor `∇̄ Rm = 0`. -/
def HasParallelCurvature : Prop :=
  ∀ (y : N) (u v₁ v₂ v₃ v₄ : TangentSpace IN y), nondegDRm gN y u v₁ v₂ v₃ v₄ = 0

/-- Flat semi-Riemannian manifold: `Rm = 0` everywhere. -/
def IsFlatMetric : Prop :=
  ∀ (y : N) (v₁ v₂ v₃ v₄ : TangentSpace IN y), nondegRm gN y v₁ v₂ v₃ v₄ = 0

/-- Semi-Riemannian spaceform of constant sectional curvature `K_N`:
`Rm(u, v, w, z) = K_N (gN(v, w) gN(u, z) - gN(u, w) gN(v, z))`. -/
def HasConstSectCurv (K_N : ℝ) : Prop :=
  ∀ (y : N) (u v w z : TangentSpace IN y),
    nondegRm gN y u v w z = K_N * (gN y v w * gN y u z - gN y u w * gN y v z)

/-- Locally symmetric Riemannian Einstein manifold of nonnegative sectional curvature and
scalar curvature `R_scal` (dimension `n + 1`, matching Theorems 1.6 and 5.4). -/
structure IsRiemannianLocallySymmetricEinsteinNonneg (R_scal : ℝ) (n : ℕ) : Prop where
  hpar : HasParallelCurvature gN
  hsec : ∀ (y : N) (u v : TangentSpace IN y), 0 ≤ nondegRm gN y u v v u
  heinstein : ∀ (y : N) (b : Fin (n + 1) → TangentSpace IN y),
    (∀ i j : Fin (n + 1), gN y (b i) (b j) = if i = j then 1 else 0) →
    ∀ u w : TangentSpace IN y,
      ∑ k : Fin (n + 1), nondegRm gN y u (b k) (b k) w = (R_scal / (n + 1 : ℝ)) * gN y u w

/-- Every flat semi-Riemannian manifold is locally symmetric (`∇̄ Rm = 0`). -/
theorem IsFlatMetric.hasParallelCurvature {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
    (hflat : IsFlatMetric gN) : HasParallelCurvature gN := by
  intro y u v₁ v₂ v₃ v₄
  obtain ⟨Y₁, hY₁, hy₁⟩ := exists_contMDiff_section_eq IN EN ∞ v₁
  obtain ⟨Y₂, hY₂, hy₂⟩ := exists_contMDiff_section_eq IN EN ∞ v₂
  obtain ⟨Y₃, hY₃, hy₃⟩ := exists_contMDiff_section_eq IN EN ∞ v₃
  obtain ⟨Y₄, hY₄, hy₄⟩ := exists_contMDiff_section_eq IN EN ∞ v₄
  have hprod := nondeg_mvfderiv_Rm_alongMap gN (f := id) (p := y) contMDiffAt_id
    (hY₁ y) (hY₂ y) (hY₃ y) (hY₄ y) u
  have hzero_fun : (fun q => nondegRm gN q (Y₁ q) (Y₂ q) (Y₃ q) (Y₄ q)) = fun _ => (0 : ℝ) :=
    funext fun q => hflat q _ _ _ _
  have hmfid : mfderiv IN IN id y u = u := by rw [mfderiv_id]; rfl
  dsimp only [id_eq] at hprod
  rw [hzero_fun, mvfderiv_const, FunLike.coe_zero, Pi.zero_apply, hmfid, hy₁, hy₂, hy₃, hy₄,
    hflat y, hflat y, hflat y, hflat y] at hprod
  linarith

/-- Every constant-sectional-curvature semi-Riemannian manifold is locally symmetric (`∇̄ Rm = 0`),
proved directly from metric compatibility of the Levi-Civita connection. -/
theorem HasConstSectCurv.hasParallelCurvature {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
    {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N) : HasParallelCurvature gN := by
  intro y u v₁ v₂ v₃ v₄
  obtain ⟨Y₁, hY₁, hy₁⟩ := exists_contMDiff_section_eq IN EN ∞ v₁
  obtain ⟨Y₂, hY₂, hy₂⟩ := exists_contMDiff_section_eq IN EN ∞ v₂
  obtain ⟨Y₃, hY₃, hy₃⟩ := exists_contMDiff_section_eq IN EN ∞ v₃
  obtain ⟨Y₄, hY₄, hy₄⟩ := exists_contMDiff_section_eq IN EN ∞ v₄
  have hprod := nondeg_mvfderiv_Rm_alongMap gN (f := id) (p := y) contMDiffAt_id
    (hY₁ y) (hY₂ y) (hY₃ y) (hY₄ y) u
  have hmfid : mfderiv IN IN id y u = u := by rw [mfderiv_id]; rfl
  have hfun : (fun q => nondegRm gN q (Y₁ q) (Y₂ q) (Y₃ q) (Y₄ q)) =
      fun q => K_N * (gN q (Y₂ q) (Y₃ q) * gN q (Y₁ q) (Y₄ q) -
        gN q (Y₁ q) (Y₃ q) * gN q (Y₂ q) (Y₄ q)) :=
    funext fun q => hcsc q _ _ _ _
  have hpair_md : ∀ {A B : ∀ q : N, TangentSpace IN q},
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → MDifferentiableAt IN 𝓘(ℝ) (fun q => gN q (A q) (B q)) y :=
    fun hA hB => (nondeg_contMDiff_apply gN hA hB).mdifferentiable (by simp) y
  have hcompat := gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have halong : ∀ {A : ∀ q : N, TangentSpace IN q}, CMDiff ∞ (T% A) →
      gN.leviCivitaConnection.alongMap IN id A y u = gN.leviCivitaConnection A y u := fun hA =>
    congrArg (fun L => L u) (gN.leviCivitaConnection.alongMap_id (hA.mdifferentiable (by simp) y))
  have hLHS : mvfderiv IN (fun q => nondegRm gN q (Y₁ q) (Y₂ q) (Y₃ q) (Y₄ q)) y u =
      K_N * ((gN y (gN.leviCivitaConnection Y₂ y u) v₃ + gN y v₂ (gN.leviCivitaConnection Y₃ y u)) *
          gN y v₁ v₄ +
        gN y v₂ v₃ * (gN y (gN.leviCivitaConnection Y₁ y u) v₄ + gN y v₁ (gN.leviCivitaConnection Y₄ y u)) -
        ((gN y (gN.leviCivitaConnection Y₁ y u) v₃ + gN y v₁ (gN.leviCivitaConnection Y₃ y u)) *
          gN y v₂ v₄ +
        gN y v₁ v₃ * (gN y (gN.leviCivitaConnection Y₂ y u) v₄ + gN y v₂ (gN.leviCivitaConnection Y₄ y u)))) := by
    rw [hfun]
    have hm1 := (hpair_md hY₂ hY₃).mul (hpair_md hY₁ hY₄)
    have hm2 := (hpair_md hY₁ hY₃).mul (hpair_md hY₂ hY₄)
    have h1 := mvfderiv_fun_mul (hpair_md hY₂ hY₃) (hpair_md hY₁ hY₄)
    have h2 := mvfderiv_fun_mul (hpair_md hY₁ hY₃) (hpair_md hY₂ hY₄)
    have hsub := mvfderiv_fun_sub hm1 hm2
    have hcm := mvfderiv_const_smul (hm1.sub hm2) K_N
    have hcm_u := congrArg (fun L => L u) hcm
    have hsub_u := congrArg (fun L => L u) hsub
    have h1_u := congrArg (fun L => L u) h1
    have h2_u := congrArg (fun L => L u) h2
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_add, Pi.add_apply, smul_eq_mul] at hsub_u h1_u h2_u
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcm_u
    refine hcm_u.trans ?_
    erw [hsub_u, h1_u, h2_u,
      hcompat.mvfderiv_eq (hY₂.mdifferentiable (by simp) y) (hY₃.mdifferentiable (by simp) y) u,
      hcompat.mvfderiv_eq (hY₁.mdifferentiable (by simp) y) (hY₄.mdifferentiable (by simp) y) u,
      hcompat.mvfderiv_eq (hY₁.mdifferentiable (by simp) y) (hY₃.mdifferentiable (by simp) y) u,
      hcompat.mvfderiv_eq (hY₂.mdifferentiable (by simp) y) (hY₄.mdifferentiable (by simp) y) u,
      hy₁, hy₂, hy₃, hy₄]
    ring
  dsimp only [id_eq] at hprod
  rw [hLHS, hmfid, halong hY₁, halong hY₂, halong hY₃, halong hY₄, hy₁, hy₂, hy₃, hy₄,
    hcsc y, hcsc y, hcsc y, hcsc y] at hprod
  linarith

/-- Flat metric has constant sectional curvature `0`. -/
theorem IsFlatMetric.hasConstSectCurv_zero {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
    (hflat : IsFlatMetric gN) : HasConstSectCurv gN 0 := fun y u v w z => by
  rw [hflat y, zero_mul]

/-- Constant sectional curvature `0` is flat. -/
theorem HasConstSectCurv.isFlatMetric_of_zero {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
    (h : HasConstSectCurv gN 0) : IsFlatMetric gN := fun y u v w z => by
  rw [h y, zero_mul]

/-- A Riemannian constant-sectional-curvature spaceform with `K_N ≥ 0` and dimension `n + 1` is a
locally symmetric Riemannian Einstein manifold of nonnegative sectional curvature and scalar
curvature `R_scal = n * (n + 1) * K_N`. -/
theorem HasConstSectCurv.isRiemannianLocallySymmetricEinsteinNonneg
    {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {K_N : ℝ} {n : ℕ}
    (hcsc : HasConstSectCurv gN K_N) (hK : 0 ≤ K_N)
    (hpos : ∀ (y : N) (v : TangentSpace IN y), 0 ≤ gN y v v)
    (hdim : Module.finrank ℝ EN = n + 1) :
    IsRiemannianLocallySymmetricEinsteinNonneg gN ((n : ℝ) * (n + 1 : ℝ) * K_N) n where
  hpar := hcsc.hasParallelCurvature
  hsec := fun y u v => by
    rw [hcsc y u v v u]
    have hcs : gN y u v ^ 2 ≤ gN y v v * gN y u u := by
      by_cases hvv : gN y v v = 0
      · have huv0 : gN y u v = 0 := by
          by_contra hne
          let t : ℝ := -(gN y u u + 1) / (2 * gN y u v)
          have hq := hpos y (u + t • v)
          have hexp : gN y (u + t • v) (u + t • v) = gN y u u + 2 * t * gN y u v := by
            simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gN.apply_comm y v u, hvv]
            ring
          rw [hexp] at hq
          have hval : 2 * t * gN y u v = -(gN y u u + 1) := by
            dsimp only [t]; field_simp [hne]
          linarith
        rw [huv0, hvv]; norm_num
      · have hvv_pos : 0 < gN y v v := lt_of_le_of_ne (hpos y v) (Ne.symm hvv)
        let t : ℝ := -(gN y u v) / gN y v v
        have hq := hpos y (u + t • v)
        have hexp : gN y (u + t • v) (u + t • v) =
            gN y u u + 2 * t * gN y u v + t ^ 2 * gN y v v := by
          simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gN.apply_comm y v u]
          ring
        rw [hexp] at hq
        have hmul := mul_nonneg hq (le_of_lt hvv_pos)
        have hsimp : (gN y u u + 2 * t * gN y u v + t ^ 2 * gN y v v) * gN y v v =
            gN y v v * gN y u u - gN y u v ^ 2 := by
          dsimp only [t]; field_simp [hvv]; ring
        linarith
    have hcomm : gN y u v * gN y v u = gN y u v ^ 2 := by
      rw [gN.apply_comm y v u, sq]
    rw [hcomm]
    exact mul_nonneg hK (sub_nonneg.mpr hcs)
  heinstein := fun y b horth u w => by
    have hlin : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : gN y (∑ k : Fin (n + 1), c k • b k) (b i) = 0 := by rw [hc]; simp
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply] at h0
      have hterm : ∀ k : Fin (n + 1), gN y (c k • b k) (b i) = if k = i then c k else 0 := fun k => by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth k i]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have hfr : Module.finrank ℝ (TangentSpace IN y) = Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]; exact hdim
    let B : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IN y) :=
      basisOfLinearIndependentOfCardEqFinrank hlin hfr.symm
    have hB_eq : ∀ k, B k = b k := fun k => by simp [B]
    have hparseval : ∑ k : Fin (n + 1), gN y u (b k) * gN y (b k) w = gN y u w := by
      have hu : u = ∑ k : Fin (n + 1), gN y u (b k) • b k := by
        have h1 := (B.sum_repr u).symm
        conv_lhs => rw [h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hB_eq k]; congr 1
        have h2 : gN y u (b k) = B.repr u k := by
          conv_lhs => rw [h1]
          rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
          have ht : ∀ j, gN y (B.repr u j • B j) (b k) = if j = k then B.repr u j else 0 := fun j => by
            rw [hB_eq j, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth j k]
            split_ifs <;> ring
          simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h2.symm
      conv_rhs => rw [hu]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k : Fin (n + 1), nondegRm gN y u (b k) (b k) w =
        K_N * ((n + 1 : ℝ) * gN y u w - ∑ k : Fin (n + 1), gN y u (b k) * gN y (b k) w) := by
      have hterm : ∀ k : Fin (n + 1), nondegRm gN y u (b k) (b k) w =
          K_N * (gN y u w - gN y u (b k) * gN y (b k) w) := fun k => by
        rw [hcsc y u (b k) (b k) w, horth k k]; simp
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, hparseval]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]; ring

end AmbientCurvature

/-! ## 3. Spaceform Tensor Identities & Eigenbasis Algebra (`Eq. (5.1)` + `Lemma 5.1` bridges) -/

section FlowIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

namespace NormalStaticFlow

variable (fl : NormalStaticFlow I M gN)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Normal-tangential orthogonality in `dx` form: `gN(ν, dx v) = 0`. -/
lemma gN_ν_dx {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    gN (fl.x p) (fl.ν p) (fl.dx p v) = 0 := fl.hν_orth p hp v

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Induced metric identity in `dx` form: `gN(dx v, dx w) = g_t(v, w)`. -/
lemma gN_dx_dx {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    gN (fl.x p) (fl.dx p v) (fl.dx p w) = fl.gMetric p.2 hp p.1 v w :=
  (fl.hgMetric_eq p.2 hp p.1 v w).symm

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Universal normal inner product `gN(ẋ, ν) = -f` for BOTH `σ = 1` and `σ = -1`. -/
lemma gN_xdot_ν {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    gN (fl.x p) (fl.xdot p) (fl.ν p) = -fl.f p.1 p.2 := by
  have hfl := fl.hflow p hp
  change fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) at hfl
  rw [hfl, map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, fl.hν_unit p hp, gN.apply_comm (fl.x p) (fl.dx p _) (fl.ν p),
    fl.gN_ν_dx hp (fl.V_field p.1 p.2), sub_zero]
  have hσ2 : fl.σ * fl.σ = 1 := by rw [← sq]; exact fl.hσ
  calc (-fl.σ * fl.f p.1 p.2) * fl.σ = -(fl.σ * fl.σ) * fl.f p.1 p.2 := by ring
    _ = -fl.f p.1 p.2 := by rw [hσ2]; ring

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Universal squared norm `gN(ẋ, ẋ) = σ f² + g_t(V, V)` for BOTH `σ = 1` and `σ = -1`. -/
lemma gN_xdot_xdot {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    gN (fl.x p) (fl.xdot p) (fl.xdot p) =
      fl.σ * (fl.f p.1 p.2) ^ 2 + fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) := by
  have hfl := fl.hflow p hp
  change fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) at hfl
  rw [hfl]
  have horth1 : gN (fl.x p) (fl.ν p) (fl.dx p (fl.V_field p.1 p.2)) = 0 := fl.gN_ν_dx hp _
  have horth2 : gN (fl.x p) (fl.dx p (fl.V_field p.1 p.2)) (fl.ν p) = 0 := by
    rw [gN.apply_comm]; exact horth1
  have hgg : gN (fl.x p) (fl.dx p (fl.V_field p.1 p.2)) (fl.dx p (fl.V_field p.1 p.2)) =
      fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) := fl.gN_dx_dx hp _ _
  simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, fl.hν_unit p hp, horth1, horth2, hgg]
  have hσ2 : fl.σ ^ 2 = 1 := fl.hσ
  calc (-fl.σ * fl.f p.1 p.2) * ((-fl.σ * fl.f p.1 p.2) * fl.σ - 0) -
        ((-fl.σ * fl.f p.1 p.2) * 0 - fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2))
      = fl.σ * fl.σ ^ 2 * (fl.f p.1 p.2) ^ 2 +
          fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) := by ring
    _ = fl.σ * (fl.f p.1 p.2) ^ 2 +
          fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) := by rw [hσ2, mul_one]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Tangential inner product `gN(dx v, ẋ) = -g_t(v, V)`. -/
lemma gN_dx_xdot {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    gN (fl.x p) (fl.dx p v) (fl.xdot p) = -fl.gMetric p.2 hp p.1 v (fl.V_field p.1 p.2) := by
  have hfl := fl.hflow p hp
  change fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) at hfl
  rw [hfl, map_sub, map_smul, smul_eq_mul, gN.apply_comm (fl.x p) (fl.dx p v) (fl.ν p),
    fl.gN_ν_dx hp v, mul_zero, zero_sub, fl.gN_dx_dx hp v _]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- **Eq. (5.1)**: In any spaceform of constant sectional curvature `K_N` (Riemannian or Lorentzian),
`Λ(v, w) = K_N * f * g_t(v, w)`. -/
theorem HasConstSectCurv_Lambda_eq {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.Lambda p v w = K_N * fl.f p.1 p.2 * fl.gMetric p.2 hp p.1 v w := by
  unfold Lambda
  rw [hcsc (fl.x p), gN.apply_comm (fl.x p) (fl.dx p v) (fl.ν p), fl.gN_ν_dx hp v,
    fl.gN_xdot_ν hp, fl.gN_dx_dx hp v w]
  ring

omit [T2Space M] [BoundarylessManifold I M] in
/-- In any spaceform of constant sectional curvature `K_N`, `Λ^♯(v) = (K_N * f) • v`. -/
theorem HasConstSectCurv_LambdaSharp_eq {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    fl.LambdaSharp hp v = (K_N * fl.f p.1 p.2) • v := by
  apply fl.g_eq_of_eq_all hp; intro w
  rw [fl.g_LambdaSharp hp, fl.HasConstSectCurv_Lambda_eq hcsc hp v w,
    map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Universal spaceform curvature identity (both `σ = 1` and `σ = -1`!):
`σ * Rm(ẋ, ν, ν, ẋ) = K_N * g_t(V, V)`. -/
theorem HasConstSectCurv_sigma_Rm_xdot_ν {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    fl.σ * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) =
      K_N * fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) := by
  rw [hcsc (fl.x p), fl.hν_unit p hp, fl.gN_xdot_xdot hp, fl.gN_xdot_ν hp,
    gN.apply_comm (fl.x p) (fl.ν p) (fl.xdot p), fl.gN_xdot_ν hp]
  have hσ2 : fl.σ ^ 2 = 1 := fl.hσ
  calc fl.σ * (K_N * (fl.σ * (fl.σ * fl.f p.1 p.2 ^ 2 +
          fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2)) -
        -fl.f p.1 p.2 * -fl.f p.1 p.2))
      = K_N * (fl.σ * (fl.σ ^ 2 - 1) * fl.f p.1 p.2 ^ 2 +
          fl.σ ^ 2 * fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2)) := by ring
    _ = K_N * fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) := by
        rw [hσ2]; ring

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Spaceform curvature identity for `Rm(dx(v), ẋ, ẋ, dx(W v))`:
equals `K_N * κv * (σ f² + g_t(V, V) - g_t(v, V)²)` when `W v = κv • v` and `g_t(v, v) = 1`. -/
theorem HasConstSectCurv_Rm_e_xdot_W {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) {v : TangentSpace I p.1} {κv : ℝ}
    (hv_norm : fl.gMetric p.2 hp p.1 v v = 1) (hv_eig : fl.W p v = κv • v) :
    nondegRm gN (fl.x p) (fl.dx p v) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p v)) =
      K_N * κv * (fl.σ * (fl.f p.1 p.2) ^ 2 +
        (fl.gMetric p.2 hp p.1 (fl.V_field p.1 p.2) (fl.V_field p.1 p.2) -
          (fl.gMetric p.2 hp p.1 v (fl.V_field p.1 p.2)) ^ 2)) := by
  rw [hv_eig, fl.dx_smul, hcsc (fl.x p), map_smul, smul_eq_mul, map_smul, smul_eq_mul,
    fl.gN_xdot_xdot hp, fl.gN_dx_xdot hp v, fl.gN_dx_dx hp v v, hv_norm,
    gN.apply_comm (fl.x p) (fl.xdot p) (fl.dx p v), fl.gN_dx_xdot hp v]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Nonnegativity `0 ≤ g_t(V, V)` and Bessel inequality `g_t(e_i, V)² ≤ g_t(V, V)` in a `g_t`-orthonormal basis. -/
lemma g_norm_sq_ge_coord_sq {n : ℕ} {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1))
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 v v = ∑ k : Fin n, (fl.gMetric p.2 hp p.1 (e k) v) ^ 2 := by
  have hrepr : ∀ k : Fin n, e.repr v k = fl.gMetric p.2 hp p.1 (e k) v := fun k => by
    have hv := (e.sum_repr v).symm
    conv_rhs => rw [hv]
    rw [map_sum]
    have ht : ∀ j : Fin n, fl.gMetric p.2 hp p.1 (e k) (e.repr v j • e j) =
        if j = k then e.repr v j else 0 := fun j => by
      rw [map_smul, smul_eq_mul, horth k j]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hv := (e.sum_repr v).symm
  nth_rw 1 [hv]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr k, sq]

end NormalStaticFlow

namespace SpeedData

variable {n : ℕ} (fl : SpeedData I M gN n)

omit [BoundarylessManifold I M] in
omit [T2Space N] in
/-- Sign of `f(y, t)` equals `realSgn p_exp` on `(0, T)`. -/
lemma f_pos_of_p_pos {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) (hp_pos : 0 < fl.p_exp) :
    0 < fl.f y t := by
  obtain ⟨e, κ, hκ_pos, _, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn (p := (y, t)) ht
  have hW_p : fl.WMat y t e = Matrix.diagonal κ := by
    ext i j
    simp only [WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [fl.hf_eq_basis ht e, hW_p, fl.F.val_diagonal, realSgn_pos_of_pos hp_pos, one_mul]
  exact mul_pos (mul_pos (fl.hφ_pos (y, t) ht) (fl.hψ_pos y))
    (Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) _)

omit [T2Space M] [BoundarylessManifold I M] in
omit [T2Space N] in
/-- Euler 1-homogeneity identity: `∑_i f'_i * h(e_i, e_i) = p * f`. -/
lemma sum_fDeriv_h_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    ∑ i : Fin n, f' i * fl.h p (e i) (e i) = fl.p_exp * fl.f p.1 p.2 := by
  intro c f'
  have hW_p : fl.WMat p.1 p.2 e = Matrix.diagonal κ := by
    ext i j
    simp only [WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hh_ii : ∀ i : Fin n, fl.h p (e i) (e i) = κ i := fun i => by
    rw [← fl.g_W_eq_h hp, heig i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth i i]
    simp
  have heul := fl.F.euler_one_homog (κ := κ) hκ_pos (fl.hF_hom κ hκ_pos)
  have hsum : ∑ i : Fin n, f' i * fl.h p (e i) (e i) =
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fl.F.Φ κ := by
    simp_rw [hh_ii, f', mul_assoc, ← Finset.mul_sum]
    have hsw : ∑ i : Fin n, fderiv ℝ fl.F.Φ κ (Pi.single i 1) * κ i = fl.F.Φ κ := by
      simpa only [mul_comm] using heul
    rw [hsw]
  rw [hsum, fl.hf_eq_basis hp e, hW_p, fl.F.val_diagonal]
  have hFpos : 0 < fl.F.Φ κ := fl.hF_pos κ hκ_pos
  have hrpow : (fl.F.Φ κ) ^ (fl.p_exp - 1) * fl.F.Φ κ = (fl.F.Φ κ) ^ fl.p_exp := by
    rw [sub_eq_add_neg, Real.rpow_add hFpos, Real.rpow_neg_one, mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hFpos), mul_one]
  have hsgn : realSgn fl.p_exp * fl.p_exp = |fl.p_exp| := realSgn_mul_self_of_ne_zero fl.hp_ne
  calc |fl.p_exp| * c * fl.F.Φ κ ^ (fl.p_exp - 1) * fl.F.Φ κ
      = |fl.p_exp| * c * (fl.F.Φ κ ^ (fl.p_exp - 1) * fl.F.Φ κ) := by ring
    _ = (realSgn fl.p_exp * fl.p_exp) * c * fl.F.Φ κ ^ fl.p_exp := by rw [hrpow, hsgn]
    _ = fl.p_exp * (realSgn fl.p_exp * c * fl.F.Φ κ ^ fl.p_exp) := by ring

omit [T2Space M] [BoundarylessManifold I M] in
omit [T2Space N] in
/-- First derivative formula `fderiv f_op W_mat Y = ∑_i f'_i * Y i i` in an eigenbasis. -/
lemma fderiv_f_op_eq_sum_diag {p : M × ℝ} (_hp : p.2 ∈ Set.Ioo 0 fl.T)
    (κ : Fin n → ℝ) (hκ_pos : ∀ i, 0 < κ i) (Y : Matrix (Fin n) (Fin n) ℝ) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    fderiv ℝ f_op W_mat Y = ∑ i : Fin n, f' i * Y i i := by
  intro W_mat c f_op f'
  have hW_mem : W_mat ∈ fl.F.Ω := fl.F.diag_mem_Ω hκ_pos
  have hF_pos : 0 < fl.F.val W_mat := by rw [fl.F.val_diagonal]; exact fl.hF_pos κ hκ_pos
  rw [fl.F.fderiv_speed_apply hW_mem hF_pos fl.hp_ne Y,
    fl.F.fderiv_val_apply hW_mem, fl.F.gradOp_diagonal hκ_pos, fl.F.val_diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Finset.mul_sum, f']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; ring
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma weight_log_deriv {φ : ℝ → ℝ} {a : ℝ}
    (hφ : DifferentiableAt ℝ φ a) (ha : 0 < φ a) :
    deriv (Real.log ∘ φ) a = deriv φ a / φ a := by
  simpa only [Function.comp_def, inv_mul_eq_div] using
    ((Real.hasDerivAt_log ha.ne').comp a hφ.hasDerivAt).deriv

omit [BoundarylessManifold I M] in
/-- Exact time-derivative decomposition `u = (ln φ)' ṡ + f⁻¹ d_W f(Ẇ)` (Section 3.4 / 5.2). -/
lemma u_eq_logφ_add_fderiv {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i) (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
    let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    fl.u p.1 p.2 =
      deriv (Real.log ∘ fl.φ) (fl.s_fn p) * deriv (fun r : ℝ => fl.s_fn (p.1, r)) p.2 +
        (fl.f p.1 p.2)⁻¹ * fderiv ℝ f_op W_mat Wdot_mat := by
  intro W_mat A_mat Λ_mat Wdot_mat c f_op
  let s_t : ℝ → ℝ := fun r => fl.s_fn (p.1, r)
  let W_t : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r => fl.WMat p.1 r e
  have hW_p : fl.WMat p.1 p.2 e = W_mat := by
    ext i j
    simp only [WMat, W_mat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hW_mem : W_mat ∈ fl.F.Ω := fl.F.diag_mem_Ω hκ_pos
  have hF_pos : 0 < fl.F.val W_mat := by rw [fl.F.val_diagonal]; exact fl.hF_pos κ hκ_pos
  have hF_ne : fl.F.val W_mat ≠ 0 := ne_of_gt hF_pos
  have hφ_pos : 0 < fl.φ (fl.s_fn p) := fl.hφ_pos p hp
  have hf_ne : fl.f p.1 p.2 ≠ 0 := fl.hf_ne p.1 p.2 hp
  have hf_ev : fl.f p.1 =ᶠ[𝓝 p.2] fun r =>
      realSgn fl.p_exp * (fl.φ (s_t r) * fl.ψ p.1) * (fl.F.val (W_t r)) ^ fl.p_exp :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hp) fun r hr => fl.hf_eq_basis hr e
  have hs_d : DifferentiableAt ℝ s_t p.2 :=
    (contMDiffAt_iff_contDiffAt.mp
      ((fl.hs_sm p).comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
  have hW_d : HasDerivAt W_t Wdot_mat p.2 := by
    have h := fl.hasDerivAt_WMat_time hp e
    rw [hW_p] at h; exact h
  have hφ_d := (((fl.hφ_sm p hp).differentiableAt (by simp)).hasDerivAt).comp p.2 hs_d.hasDerivAt
  have hF_fd := ((fl.F.contDiffAt_val hW_mem).differentiableAt (by simp)).hasFDerivAt
  rw [← hW_p] at hF_fd
  have hF_d := hF_fd.comp_hasDerivAt p.2 (by simpa only [← hW_p] using hW_d)
  have hFp_d := (hF_d.rpow_const (p := fl.p_exp) (Or.inl (by change fl.F.val (fl.WMat p.1 p.2 e) ≠ 0; rw [hW_p]; exact hF_ne)))
  have hf_d := (((hφ_d.mul_const (fl.ψ p.1)).const_mul (realSgn fl.p_exp)).fun_mul hFp_d)
  have hdtf : deriv (fl.f p.1) p.2 =
      realSgn fl.p_exp * (deriv fl.φ (fl.s_fn p) * deriv s_t p.2 * fl.ψ p.1) * (fl.F.val W_mat) ^ fl.p_exp +
      realSgn fl.p_exp * (fl.φ (fl.s_fn p) * fl.ψ p.1) *
        (fl.p_exp * (fl.F.val W_mat) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat) := by
    rw [hf_ev.deriv_eq]
    have hdd := hf_d.deriv
    change deriv (fun r => realSgn fl.p_exp * (fl.φ (s_t r) * fl.ψ p.1) * (fl.F.val (W_t r)) ^ fl.p_exp) p.2 = _ at hdd
    rw [hdd]
    simp only [Function.comp_apply, W_t, s_t, hW_p]
    ring
  have hlφ' : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = deriv fl.φ (fl.s_fn p) / fl.φ (fl.s_fn p) :=
    weight_log_deriv ((fl.hφ_sm p hp).differentiableAt (by simp)) hφ_pos
  have hf_val : fl.f p.1 p.2 = realSgn fl.p_exp * c * (fl.F.val W_mat) ^ fl.p_exp := by
    rw [fl.hf_eq_basis hp e, hW_p]
  have hfderiv_eq : fderiv ℝ f_op W_mat Wdot_mat =
      |fl.p_exp| * c * (fl.F.val W_mat) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat :=
    fl.F.fderiv_speed_apply hW_mem hF_pos fl.hp_ne Wdot_mat
  have hsgn_eq : realSgn fl.p_exp * fl.p_exp = |fl.p_exp| := realSgn_mul_self_of_ne_zero fl.hp_ne
  unfold NormalStaticFlow.u
  rw [hdtf, hlφ', hfderiv_eq]
  have hφne : fl.φ (fl.s_fn p) ≠ 0 := ne_of_gt hφ_pos
  have h1 : realSgn fl.p_exp * (deriv fl.φ (fl.s_fn p) * deriv s_t p.2 * fl.ψ p.1) *
        fl.F.val W_mat ^ fl.p_exp =
      (deriv fl.φ (fl.s_fn p) / fl.φ (fl.s_fn p) * deriv s_t p.2) * fl.f p.1 p.2 := by
    rw [hf_val]; dsimp only [c]; field_simp [hφne]
  have h2 : realSgn fl.p_exp * (fl.φ (fl.s_fn p) * fl.ψ p.1) *
        (fl.p_exp * fl.F.val W_mat ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat) =
      |fl.p_exp| * c * fl.F.val W_mat ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat := by
    dsimp only [c]
    calc realSgn fl.p_exp * (fl.φ (fl.s_fn p) * fl.ψ p.1) *
            (fl.p_exp * fl.F.val W_mat ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat)
        = (realSgn fl.p_exp * fl.p_exp) * (fl.φ (fl.s_fn p) * fl.ψ p.1) *
            fl.F.val W_mat ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat := by ring
      _ = |fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) *
            fl.F.val W_mat ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val W_mat Wdot_mat := by rw [hsgn_eq]
  rw [h1, h2]
  field_simp [hf_ne]
  ring

omit [T2Space M] [BoundarylessManifold I M] in
omit [T2Space N] in
/-- Entrywise expansion `h(A e_i, A e_i) = ∑_k κ k * (A_mat k i)²` in a `g_t`-orthonormal eigenbasis. -/
lemma h_A_A_eq_sum_sq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (i : Fin n) :
    fl.h p (fl.A p (e i)) (fl.A p (e i)) = ∑ k : Fin n, κ k * (fl.AMat p.1 p.2 e k i) ^ 2 := by
  let A_mat := fl.AMat p.1 p.2 e
  have hA_exp : fl.A p (e i) = ∑ k : Fin n, A_mat k i • e k := by
    simpa only [A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      (e.sum_repr (fl.A p (e i))).symm
  let Wlin : TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 :=
    { toFun := fl.W p, map_add' := fl.W_add p, map_smul' := fl.W_smul p }
  have hWA_exp : fl.W p (fl.A p (e i)) = ∑ k : Fin n, (κ k * A_mat k i) • e k := by
    change Wlin (fl.A p (e i)) = _
    rw [hA_exp, map_sum]
    refine Finset.sum_congr rfl fun k _ => by
      change fl.W p (A_mat k i • e k) = _
      rw [fl.W_smul, heig k, smul_smul, mul_comm]
  rw [← fl.g_W_eq_h hp, hWA_exp, hA_exp]
  rw [map_sum (fl.gMetric p.2 hp p.1), FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum]
  have ht : ∀ l : Fin n, fl.gMetric p.2 hp p.1 (e k) (A_mat l i • e l) =
      if l = k then A_mat l i else 0 := fun l => by
    rw [map_smul, smul_eq_mul, horth k l]; by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk, Ne.symm hlk]
  simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

omit [T2Space M] [BoundarylessManifold I M] in
omit [T2Space N] in
/-- Universal quadratic-form identity for `∑_i f'_i h(A e_i, A e_i)` matching **Remark 2.10**
(works on ANY manifold without requiring `A` to be `h`-selfadjoint!). -/
lemma sum_fDeriv_hAA_eq_remark_2_10 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let η : Matrix (Fin n) (Fin n) ℝ := W_mat * A_mat
    ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) =
      fderiv ℝ f_op W_mat ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * ηᵀ * 1 * W_mat⁻¹ * η) := by
  intro W_mat A_mat c f_op f' η
  rw [fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos]
  have hWinv : W_mat⁻¹ = Matrix.diagonal (fun k => (κ k)⁻¹) := by
    have hmul : Matrix.diagonal (fun k => (κ k)⁻¹) * W_mat = 1 := by
      ext a b
      simp only [W_mat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [inv_mul_cancel₀ (ne_of_gt (hκ_pos a))]
        · simp [hab]
      · intro k _ hka; simp [Ne.symm hka]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    exact Matrix.inv_eq_left_inv hmul
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  refine Finset.sum_congr rfl fun i _ => ?_; congr 1
  rw [fl.h_A_A_eq_sum_sq hp e κ horth heig i, hinv1, Matrix.one_mul, Matrix.mul_one, hWinv]
  have hη_entry : ∀ a b : Fin n, η a b = κ a * A_mat a b := fun a b => by
    simp only [η, W_mat, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  trans ∑ k : Fin n, (η k i * (κ k)⁻¹) * η k i
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hη_entry k i]
    have hk : κ k ≠ 0 := ne_of_gt (hκ_pos k)
    field_simp [hk]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim

omit [T2Space M] [BoundarylessManifold I M] in
/-- **Remark 2.10 lower bound** for ANY `SpeedData` on ANY manifold:
`(1 / p) * f⁻¹ * (d_W f(Ẇ) - d_W f(Λ^♯))² ≤ ∑_i f'_i h(A e_i, A e_i)`. -/
theorem sum_fDeriv_hAA_ge_remark_2_10 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
    let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    (1 / fl.p_exp) * (fl.f p.1 p.2)⁻¹ * (fderiv ℝ f_op W_mat Wdot_mat - fderiv ℝ f_op W_mat Λ_mat) ^ 2 ≤
      ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) := by
  intro W_mat A_mat Λ_mat Wdot_mat c f_op f'
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have h210 := fl.F.remark_2_10 hκ_pos hκ_pos (fl.hF_pos κ hκ_pos) (fl.hF_mono κ hκ_pos)
    (fl.hF_hom κ hκ_pos) (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1)
    (by simp) fl.hp_ne hc_pos (W_mat * A_mat)
  simp only [Matrix.one_mul, Matrix.mul_one] at h210
  rw [fl.sum_fDeriv_hAA_eq_remark_2_10 hp e κ hκ_pos horth heig]
  have hf_val : realSgn fl.p_exp * c * (fl.F.val (Matrix.diagonal κ)) ^ fl.p_exp = fl.f p.1 p.2 := by
    have hW_p : fl.WMat p.1 p.2 e = W_mat := by
      ext i j
      simp only [WMat, W_mat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
        map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [fl.hf_eq_basis hp e, hW_p]
  have hfd_eq : fderiv ℝ f_op W_mat (W_mat * A_mat) =
      fderiv ℝ f_op W_mat Wdot_mat - fderiv ℝ f_op W_mat Λ_mat := by
    rw [fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos, fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos,
      fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (W_mat * A_mat) i i = κ i * A_mat i i := by
      simp only [W_mat, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h2 : (A_mat * W_mat) i i = A_mat i i * κ i := by
      simp only [W_mat, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [Wdot_mat, Matrix.add_apply, h1, h2]; ring
  change (1 / fl.p_exp) * (f_op W_mat)⁻¹ * (fderiv ℝ f_op W_mat (W_mat * A_mat)) ^ 2 ≤ _ at h210
  change f_op W_mat = fl.f p.1 p.2 at hf_val
  rw [hf_val, hfd_eq] at h210
  rw [Matrix.mul_one]
  exact h210

/-! ## 4. The parabolic inequalities in Lemma 5.2 -/

/-- The spatial gradient in the metric `g̃ = h / f`, at fixed time. -/
def sliceGrad {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) (w : M → ℝ → ℝ) (y : M) :
    TangentSpace I y :=
  fl.gradGTilde (p := (y, t)) ht (fun z => w z t)

/-- The parabolic operator in (3.12), evaluated in a principal orthonormal frame.
The Hessian term is written as `g̃(∇̃ grad w, ·)`. -/
def parabolicOperator {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) (w : M → ℝ → ℝ) : ℝ :=
  let Z := fl.sliceGrad hp w
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f' := fun i : Fin n =>
    |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
  deriv (w p.1) p.2 -
    ∑ i, f' i * fl.gTilde p (fl.covTilde p.2 hp Z p.1 (e i)) (e i) -
    ∑ i, f' i * fl.gTilde p (fl.diffTensor hp Z (e i)) (e i) +
    (fl.f p.1 p.2)⁻¹ * ∑ i, f' i *
      nondegRm gN (fl.x p) (fl.dx p (Z p.1)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i))

omit [T2Space M] [BoundarylessManifold I M] in
omit [T2Space N] in
private lemma sliceGrad_u {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) :
    fl.sliceGrad ht fl.u = fun y => fl.gradGTildeU (y, t) :=
  funext fun y => (fl.gradGTildeU_eq (q := (y, t)) ht).symm

omit [BoundarylessManifold I M] in
private lemma parabolicOperator_u {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) :
    let c := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' := fun i : Fin n =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    fl.parabolicOperator hp e κ fl.u = deriv (fl.u p.1) p.2 -
      ∑ i, f' i * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) -
      ∑ i, f' i * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) +
      (fl.f p.1 p.2)⁻¹ * ∑ i, f' i *
        nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => fl.u y p.2) := fun y =>
    ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) y (fl.contMDiffAt_u (p := (y, p.2)) hp)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
  have hhess : ∀ i, fl.gTilde p
      (fl.covTilde p.2 hp (fl.sliceGrad hp fl.u) p.1 (e i)) (e i) =
      connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) := fun i =>
    fl.gTilde_covTilde_gradGTilde_eq_connHessian hp hu (e i) (e i)
  dsimp only [parabolicOperator]
  simp_rw [hhess, fl.sliceGrad_u hp]

/-- The ratio `d_W f(Λ^♯) / f` in (5.4) and (5.6). -/
def lambdaRatio {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) : ℝ :=
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f_op := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
  (fl.f p.1 p.2)⁻¹ * fderiv ℝ f_op (Matrix.diagonal κ) (fl.LambdaMat hp e)


/-- The parabolic operator is bounded by the time derivative at a
spatial minimum regardless of the curvature contraction of the weight. -/
lemma operator_at_min {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i) :
    fl.parabolicOperator hp e κ fl.u ≤ deriv (fl.u p.1) p.2 := by
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f' := fun i : Fin n =>
    |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
  have he := fl.parabolicOperator_u hp e κ
  dsimp only at he
  have hu_t_sm : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => fl.u y p.2) p.1 :=
    ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) p.1 (fl.contMDiffAt_u hp)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
  have hdu0 : mvfderiv I (fun y => fl.u y p.2) p.1 = 0 :=
    mvfderiv_eq_zero_of_isLocalMin I (hu_t_sm.mdifferentiableAt (by simp)) hmin
  have hgrad0 : fl.gradGTildeU p = 0 := by
    rw [fl.gradGTildeU_eq hp]
    unfold NormalStaticFlow.gradGTilde NormalStaticFlow.gTildeSharp
    rw [hdu0, map_zero]
  have hdiff0 : ∀ i : Fin n, fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i) = 0 := by
    intro i
    let tr := trivializationAt E (TangentSpace I) p.1
    let β := Module.finBasis ℝ E
    have htr := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
    let Zt : ∀ y : M, TangentSpace I y := fun y => fl.gradGTildeU (y, p.2)
    have hZt_at : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Zt y)) p.1 :=
      (fl.contMDiffAt_gradGTildeU hp).comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
    let Fb : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y :=
      fun k => FiberBundle.contMDiffExtend I E (tr.symmL ℝ p.1 (β k))
    have hFb_sm : ∀ k, CMDiff ∞ (T% (Fb k)) := fun k => FiberBundle.contMDiff_contMDiffExtend I E _
    have hFb_ev : ∀ k, Fb k =ᶠ[𝓝 p.1] tr.localFrame β k := by
      intro k
      have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend I E (tr.symmL ℝ p.1 (β k))
      filter_upwards [h1, tr.open_baseSet.mem_nhds htr] with y hy hyb
      change FiberBundle.contMDiffExtend I E (tr.symmL ℝ p.1 (β k)) y = _
      rw [hy]; simp only [FiberBundle.extend, Trivialization.localFrame, hyb, dite_true, tr]
      congr 1; rw [← tr.continuousLinearMapAt_apply_of_mem ℝ htr]
      exact tr.continuousLinearMapAt_symmL (R := ℝ) htr (β k)
    let cc : Fin (Module.finrank ℝ E) → M → ℝ :=
      fun k y => β.repr (sectionCoord ℝ (F := E) id Zt p.1 y) k
    have hcc_at : ∀ k, ContMDiffAt I 𝓘(ℝ) ∞ (cc k) p.1 := fun k =>
      ((β.coord k).toContinuousLinearMap.contMDiff.contMDiffAt).comp p.1
        (contMDiffAt_sectionCoord id Zt hZt_at htr)
    have hcc_p : ∀ k, cc k p.1 = 0 := fun k => by
      simp only [cc, sectionCoord_apply, id_eq, Zt, hgrad0, map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hZt_ev : (fun y => ∑ k, cc k y • Fb k y) =ᶠ[𝓝 p.1] Zt := by
      have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame id Zt β continuousAt_id htr
      filter_upwards [h1, Filter.eventually_all.mpr hFb_ev] with y hy1 hyF
      rw [hy1]; refine Finset.sum_congr rfl fun k _ => by rw [hyF k]; rfl
    have hcov_eq : ∀ (D : CovariantDerivative I E (fun y : M => TangentSpace I y)),
        D Zt p.1 (e i) = ∑ k, mvfderiv I (cc k) p.1 (e i) • Fb k p.1 := by
      intro D
      have h1 : D Zt p.1 = D (fun y => ∑ k, cc k y • Fb k y) p.1 :=
        (D.isCovariantDerivativeOn (s := Set.univ)).congr_of_eventuallyEq_of_mem
          (hZt_at.mdifferentiableAt (by simp)) hZt_ev.symm (Set.mem_univ p.1)
      have h2 : D (fun y => ∑ k, cc k y • Fb k y) p.1 = ∑ k, D (fun y => cc k y • Fb k y) p.1 := by
        have h := (D.isCovariantDerivativeOn (s := Set.univ)).sum (s := Finset.univ)
          (τ := fun k y => cc k y • Fb k y)
          (fun k _ => ((hcc_at k).mdifferentiableAt (by simp)).smul_section ((hFb_sm k).mdifferentiable (by simp) p.1))
          (Set.mem_univ p.1)
        simpa only [Finset.sum_fn] using h
      rw [h1, h2]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hL := (D.isCovariantDerivativeOn (s := Set.univ)).leibniz_apply
        ((hFb_sm k).mdifferentiable (by simp) p.1) ((hcc_at k).mdifferentiableAt (by simp)) (e i) (Set.mem_univ p.1)
      change D (cc k • Fb k) p.1 (e i) = _
      rw [hL, hcc_p k, zero_smul, zero_add]
    unfold NormalStaticFlow.diffTensor NormalStaticFlow.affineConn
    change fl.cov p.2 hp Zt p.1 (e i) + fl.gTilde p (e i) (Zt p.1) • fl.V_field p.1 p.2 -
      fl.covTilde p.2 hp Zt p.1 (e i) = 0
    have hgt0 : fl.gTilde p (e i) (Zt p.1) = 0 := by
      change fl.gTilde p (e i) (fl.gradGTildeU p) = 0
      rw [hgrad0, show fl.gTilde p (e i) 0 = fl.gTildeMetric p.2 hp p.1 (e i) 0 from
        (fl.hgTilde_eq p.2 hp p.1 (e i) 0).symm, map_zero]
    rw [hcov_eq (fl.cov p.2 hp), hcov_eq (fl.covTilde p.2 hp), hgt0, zero_smul, add_zero, sub_self]
  have hsum_diff0 : ∑ i : Fin n, f' i *
      fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hdiff0 i, show fl.gTilde p 0 (e i) = fl.gTildeMetric p.2 hp p.1 0 (e i) from
        (fl.hgTilde_eq p.2 hp p.1 0 (e i)).symm, map_zero, FunLike.coe_zero, Pi.zero_apply, mul_zero]
  have hsum_rm0 : ∑ i : Fin n, f' i *
      nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hgrad0, fl.dx_zero]; unfold nondegRm; simp
  have hsum_hess_nn : 0 ≤ ∑ i : Fin n, f' i *
      connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
      have h1 : 0 < |fl.p_exp| := abs_pos.mpr fl.hp_ne
      have h2 : 0 < (fl.F.Φ κ) ^ (fl.p_exp - 1) := Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) _
      have h3 : 0 < fderiv ℝ fl.F.Φ κ (Pi.single i 1) := fl.hF_mono κ hκ_pos i
      exact le_of_lt (mul_pos (mul_pos (mul_pos h1 hc_pos) h2) h3)
    · exact connHessian_self_nonneg_of_isLocalMin I (fl.covTilde p.2 hp)
        (hu_t_sm.of_le (by simp)) hmin (e i)
  rw [hsum_diff0, hsum_rm0, mul_zero, sub_zero, add_zero] at he
  exact he.le.trans (sub_le_self _ hsum_hess_nn)

/-- The Einstein case of (5.6), retaining both curvature contributions. -/
theorem weighted_evolution {R_scal c₀ : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hψ_at : fl.ψ p.1 = c₀)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let β : ℝ := c₀ * R_scal / (n + 1 : ℝ)
    let c := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' := fun i : Fin n =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let B := 2 * (fl.f p.1 p.2)⁻¹ * ∑ i, f' i *
      nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i)))
    fl.lambdaRatio hp e κ = β ∧ 0 ≤ B ∧ 2 * (fl.u p.1 p.2 - β) ^ 2 + B + fl.weightCurvature hp / c ≤
      fl.parabolicOperator hp e κ fl.u := by
  intro β c f' B
  have h37 := ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).symm.le
  dsimp only at h37
  have hc_eq : fl.φ (fl.s_fn p) * fl.ψ p.1 = c₀ := by simp only [hφ_one, hψ_at, one_mul]
  have hc₀_pos : 0 < c₀ := by rw [← hc_eq]; exact mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hlφ_const : Real.log ∘ fl.φ = fun _ => (0 : ℝ) := by funext x; simp [hφ_one]
  have hlφ'0 : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = 0 := by rw [hlφ_const, deriv_const]
  have hlφ''0 : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = 0 := by
    have : deriv (Real.log ∘ fl.φ) = fun _ => (0 : ℝ) := by funext x; rw [hlφ_const, deriv_const]
    rw [this, deriv_const]
  have hDRm0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) *
      (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
        nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [heinst.hpar, heinst.hpar]; ring
  have hf_pos : 0 < fl.f p.1 p.2 := fl.f_pos_of_p_pos (y := p.1) hp (by linarith)
  have hf_ne : fl.f p.1 p.2 ≠ 0 := ne_of_gt hf_pos
  -- Compute `f' i = c₀` identically for `meanCurvatureOp n` with `p = 1`:
  have hf'_val : ∀ i : Fin n,
      |fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1) = c₀ := fun i => by
    rw [hp1, hc_eq, hF]
    have hL : fderiv ℝ (meanCurvatureOp n).Φ κ (Pi.single i 1) = 1 := by
      let S : (Fin n → ℝ) →L[ℝ] ℝ :=
        ({ toFun := fun v => ∑ j : Fin n, v j
           map_add' := fun u v => Finset.sum_add_distrib
           map_smul' := fun r v => by simp [Finset.mul_sum] } : (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
      have hS_eq : (meanCurvatureOp n).Φ = S := funext fun v => meanCurvatureOp_Φ v
      rw [hS_eq, S.fderiv]
      simp [S]
    rw [hL]
    norm_num
  -- Trace commutator `Tr(f'_mat * (A Λ - Λ A)) = c₀ * Tr(A Λ - Λ A) = 0`.
  have htr0 : (Matrix.diagonal (fun i : Fin n =>
      |fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) *
      (fl.AMat p.1 p.2 e * fl.LambdaMat hp e - fl.LambdaMat hp e * fl.AMat p.1 p.2 e)).trace = 0 := by
    have hd_eq : Matrix.diagonal (fun i : Fin n =>
        |fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
          fderiv ℝ fl.F.Φ κ (Pi.single i 1)) = c₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, hf'_val]
      split_ifs <;> simp
    rw [hd_eq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm (fl.AMat p.1 p.2 e) (fl.LambdaMat hp e), sub_self, smul_zero]
  -- `1 - f⁻¹ ∑ f'_i h(e_i, e_i) = 1 - 1 = 0`.
  have heul := fl.sum_fDeriv_h_eq hp e κ hκ_pos horth heig
  dsimp only at heul
  have h1mp0 : 1 - (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * fl.h p (e i) (e i) = 0 := by
    rw [heul, hp1, one_mul, inv_mul_cancel₀ hf_ne, sub_self]
  -- Second derivative `secondDirDeriv f_op W_mat Wdot_mat = 0` since `f_op` is linear (`X ↦ c₀ * Tr X`).
  let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
  let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
  let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
  let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
  let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun X => realSgn fl.p_exp * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.val X) ^ fl.p_exp
  have hsd0 : secondDirDeriv f_op W_mat Wdot_mat = 0 := by
    let T_clm : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ({ toFun := fun X => c₀ * X.trace
         map_add' := fun X Y => by rw [Matrix.trace_add, mul_add]
         map_smul' := fun r X => by simp [Matrix.trace_smul]; ring } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hf_eq_lin : f_op = T_clm := funext fun X => by
      simp only [f_op, T_clm, hp1, hc_eq, hF, realSgn_pos_of_pos (by norm_num : (0 : ℝ) < 1),
        one_mul, Real.rpow_one, meanCurvatureOp_val]
      rfl
    unfold secondDirDeriv
    have hfd_const : fderiv ℝ f_op = fun _ => T_clm := funext fun X => by
      rw [hf_eq_lin]; exact T_clm.fderiv
    rw [hfd_const]
    exact deriv_const _ _
  -- Nonnegativity of `2 * f⁻¹ * ∑ f'_i Rm(dx e_i, ẋ, ẋ, dx (W e_i))`:
  have hRm_nn : 0 ≤ 2 * (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt hf_pos))) ?_
    refine Finset.sum_nonneg fun i _ => ?_
    rw [hf'_val i, heig i, fl.dx_smul]
    have hsm : nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (κ i • fl.dx p (e i)) =
        κ i * nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) := by
      unfold nondegRm; rw [map_smul, smul_eq_mul]
    rw [hsm]
    exact mul_nonneg (le_of_lt hc₀_pos) (mul_nonneg (le_of_lt (hκ_pos i)) (heinst.hsec _ _ _))
  -- Compute `fderiv ℝ f_op W_mat Λ_mat = β * fval` via Einstein trace on `{dx e_1, ..., dx e_n, ν}`.
  have hfd_Λ : fderiv ℝ f_op W_mat Λ_mat = β * fl.f p.1 p.2 := by
    rw [fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos Λ_mat]
    simp_rw [hf'_val]
    have hΛ_diag : ∀ i : Fin n, Λ_mat i i = fl.Lambda p (e i) (e i) := fun i => by
      have hrepr : ∀ u : TangentSpace I p.1, e.repr u i = fl.gMetric p.2 hp p.1 u (e i) := fun u => by
        have hu := (e.sum_repr u).symm
        conv_rhs => rw [hu]
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
        have ht : ∀ k : Fin n, fl.gMetric p.2 hp p.1 (e.repr u k • e k) (e i) =
            if k = i then e.repr u k else 0 := fun k => by
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth k i]; split_ifs <;> ring
        simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change e.repr (fl.LambdaSharp hp (e i)) i = _
      rw [hrepr, fl.g_LambdaSharp hp]
    simp_rw [hΛ_diag, ← Finset.mul_sum]
    -- Build the `(n + 1)`-tuple `b = snoc (dx ∘ e) ν` which is `gN`-orthonormal.
    let b : Fin (n + 1) → TangentSpace IN (fl.x p) :=
      Fin.snoc (fun i : Fin n => fl.dx p (e i)) (fl.ν p)
    have hb_orth : ∀ i j : Fin (n + 1), gN (fl.x p) (b i) (b j) = if i = j then 1 else 0 := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [b, Fin.snoc_last, ↓reduceIte, fl.hν_unit p hp, hσ]
      · simp only [b, Fin.snoc_last, Fin.snoc_castSucc, Ne.symm (Fin.castSucc_ne_last j'), ↓reduceIte]
        exact fl.gN_ν_dx hp (e j')
      · simp only [b, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
        rw [gN.apply_comm]
        exact fl.gN_ν_dx hp (e i')
      · simp only [b, Fin.snoc_castSucc, Fin.castSucc_inj]
        rw [show gN (fl.x p) (fl.dx p (e i')) (fl.dx p (e j')) = fl.gMetric p.2 hp p.1 (e i') (e j') from
          (fl.hgMetric_eq p.2 hp p.1 _ _).symm]
        exact horth i' j'
    have hE := heinst.heinstein (fl.x p) b hb_orth (fl.xdot p) (fl.ν p)
    rw [Fin.sum_univ_castSucc, fl.gN_xdot_ν hp] at hE
    have hlast0 : nondegRm gN (fl.x p) (fl.xdot p) (b (Fin.last n)) (b (Fin.last n)) (fl.ν p) = 0 := by
      simp only [b, Fin.snoc_last]
      exact nondegRm_self_last gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p)
    have hcast : ∀ i : Fin n,
        nondegRm gN (fl.x p) (fl.xdot p) (b i.castSucc) (b i.castSucc) (fl.ν p) =
          -fl.Lambda p (e i) (e i) := fun i => by
      simp only [b, Fin.snoc_castSucc]
      exact nondegRm_skew_last gN (fl.x p) (fl.xdot p) (fl.dx p (e i)) (fl.dx p (e i)) (fl.ν p)
    simp_rw [hcast, Finset.sum_neg_distrib] at hE
    rw [hlast0, add_zero] at hE
    have hsumΛ : ∑ i : Fin n, fl.Lambda p (e i) (e i) = (R_scal / (n + 1 : ℝ)) * fl.f p.1 p.2 := by
      linarith
    rw [hsumΛ]; dsimp only [β]; ring
  -- Apply `sum_fDeriv_hAA_ge_remark_2_10` + `u_eq_logφ_add_fderiv`.
  have h210 := fl.sum_fDeriv_hAA_ge_remark_2_10 hp e κ hκ_pos horth heig
  dsimp only at h210
  have hu_dec := fl.u_eq_logφ_add_fderiv hp e κ hκ_pos heig
  dsimp only at hu_dec
  rw [hlφ'0, zero_mul, zero_add] at hu_dec
  have hfd_Wdot : fderiv ℝ f_op W_mat Wdot_mat = fl.f p.1 p.2 * fl.u p.1 p.2 := by
    calc fderiv ℝ f_op W_mat Wdot_mat = fl.f p.1 p.2 * ((fl.f p.1 p.2)⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) := by
          field_simp [hf_ne]
      _ = fl.f p.1 p.2 * fl.u p.1 p.2 := by rw [← hu_dec]
  rw [hfd_Wdot, hfd_Λ, hp1] at h210
  have h210' := mul_le_mul_of_nonneg_left h210
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (le_of_lt hf_pos)))
  have h210_eq : 2 * (fl.f p.1 p.2)⁻¹ *
      (1 / 1 * (fl.f p.1 p.2)⁻¹ * (fl.f p.1 p.2 * fl.u p.1 p.2 - β * fl.f p.1 p.2) ^ 2) =
      2 * (fl.u p.1 p.2 - β) ^ 2 := by
    field_simp [hf_ne]
  rw [h210_eq] at h210'
  rw [hlφ'0, hlφ''0, hsd0, htr0, h1mp0, hDRm0] at h37
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h37
  refine ⟨?_, hRm_nn, ?_⟩
  · change (fl.f p.1 p.2)⁻¹ * fderiv ℝ f_op W_mat Λ_mat = β
    rw [hfd_Λ]
    field_simp [hf_ne]
  dsimp only [B, f', c]
  rw [hp1] at h37 ⊢
  exact le_trans (add_le_add_left (add_le_add_left h210' _) _) h37


/-- The extra contribution in (3.12) is retained when taking a minimum. -/
theorem weighted_min {R : ℝ} (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ : fl.φ = fun _ => 1) {p : M × ℝ} (ht : p.2 ∈ Ioo 0 fl.T)
    (hm : IsLocalMin (fun y => fl.u y p.2) p.1) :
    2 * (fl.u p.1 p.2 - fl.ψ p.1 * R / (n+1 : ℝ))^2 +
      fl.weightCurvature ht / fl.ψ p.1 ≤ deriv (fl.u p.1) p.2 := by
  obtain ⟨e, κ, hκ, ho, hw⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn ht
  obtain ⟨_,hb,h⟩ := fl.weighted_evolution he hσ hF hp1 hφ ht rfl e κ hκ ho hw
  have hh := h.trans (fl.operator_at_min ht hm e κ hκ)
  simp only [hφ, one_mul] at hh hb
  exact le_trans (add_le_add_left (le_add_of_nonneg_right hb) _) hh

end SpeedData

end FlowIdentities

end HarnackFlows
