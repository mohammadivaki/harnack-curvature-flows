import HarnackFlows.Harnack.PrincipalEvolution

/-!
# Section 5 & Main Harnack Inequalities (Theorems 1.1, 1.6, 1.7, 5.3, 5.4, 5.5, 5.7)

This module proves the main differential Harnack inequalities of Bryan–Ivaki–Scheuer
(*J. Reine Angew. Math.* 764 (2020), 71–109, `arXiv:1703.07493`) from the master evolution
equation (`CurvatureSpeedFlow.master_evolution_at_localMin` / `master_evolution_at_localMax`),
the operator-curvature inequalities (`OperatorCurvatureFn.lemma_5_1_*`, `remark_2_10`), and
the parabolic maximum principle (`ParabolicMP.lean`):

1. [PrincipalEvolution] proves the identities for the **intrinsic ambient curvature predicates** on `(N, gN)`:
   - `HasParallelCurvature gN` (`∇̄ Rm = 0`, locally symmetric spaces),
   - `IsFlatMetric gN` (`Rm = 0`, with proved implication `IsFlatMetric.hasParallelCurvature`),
   - `HasConstSectCurv gN K_N` (constant sectional curvature `K_N`, with proved implications
     `HasConstSectCurv.hasParallelCurvature` and **Eq. (5.1)** `Λ = K_N f g` for both
     Riemannian `σ = 1` and Lorentzian `σ = -1` signatures),
   - `IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n` (locally symmetric Riemannian
     Einstein manifolds of nonnegative sectional curvature and scalar curvature `R_scal`).
2. **Lemma 5.2 (pointwise operator inequalities and their consequences at extrema, (5.4)–(5.6))** for
   `q_ε(y, s) = s (u(y, ε + s) - β) + p / (p + 1)`:
   - Case 1: flat ambient spaces (`IsFlatMetric gN`), all `p ≠ 0, -1` (`p > 0` inverse concave,
     `-1 < p < 0` inverse concave, `p < -1` inverse convex), with general support-function
     weight `φ(s)` and anisotropy `ψ`.
   - Case 2: curved ambient spaces (`HasParallelCurvature gN`, `φ ≡ 1`, `p > 0`):
     - spaceforms (`HasConstSectCurv gN K_N`) with convex `F`,
     - mean curvature flow (`F = meanCurvatureOp n`, `p = 1`) in arbitrary locally symmetric
       Einstein spaces of nonnegative sectional curvature.
3. **Theorem 5.3 / Theorem 1.1** (flat Euclidean `ℝ^{n+1}`, flat quotients Remark 1.2, and
   co-compact / standard Minkowski `ℝ^{n,1}`):
   - All three non-critical regimes `p > 0`, `-1 < p < 0`, `p < -1` (in both `u`-form and
     speed form Eq. (1.4));
   - Critical `p = -1, φ ≡ 1` (**mathematically corrected sign**: `F` inverse concave implies
     `sup u` is nonincreasing, while `F` inverse convex implies `inf u` is nondecreasing;
     because `f = -ψ F⁻¹ < 0`, dividing Lemma 5.1 by `f < 0` reverses the inequality in Eq. (3.12)).
4. **Theorem 5.4 / Theorem 1.6** (MCF in locally symmetric Riemannian Einstein manifolds of
   nonnegative sectional curvature):
   - For a general weight subject to the cancellation in footnote 8, the estimate holds
     with any constant β bounded above by ψ R_scal / (n + 1) everywhere.
   - Proves `t (u - c₀ R_scal / (n + 1)) + 1/2 ≥ 0` for `f = c₀ H` (`c₀ > 0` constant), yielding
     Theorem 1.6 (`c₀ = 1`) verbatim, together with `remark_1_8_constant_weight_counterexample`
     showing that the factor `c₀` on the bonus term is necessary when `0 < c₀ < 1`.
5. **Theorem 5.5 / Theorem 1.7 (i)** (`σ = 1`, `HasConstSectCurv gN 1`, convex `F`, `0 < p ≤ 1`).
6. **Theorem 5.7 / Theorem 1.7 (ii)** (`σ = -1`, `HasConstSectCurv gN 1`, convex `F`, `0 < p ≤ 1`,
   `0 < κ_i ≤ 1`), together with **Remark 5.8** (`remark_5_8_deSitter_ancient_mcf_obstruction`).
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

section FlowIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

namespace CurvatureSpeedFlow

variable {n : ℕ} (fl : CurvatureSpeedFlow I M gN n)

omit [BoundarylessManifold I M] in
/-- Sign of `f(y, t)` equals `realSgn p_exp` on `(0, T)`. -/
lemma f_pos_of_p_pos {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) (hp_pos : 0 < fl.p_exp) :
    0 < fl.f y t :=
  fl.toSpeedData.f_pos_of_p_pos (y := y) ht hp_pos

omit [BoundarylessManifold I M] in
/-- When `p < 0`, `f(y, t) < 0` on `(0, T)`. -/
lemma f_neg_of_p_neg {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) (hp_neg : fl.p_exp < 0) :
    fl.f y t < 0 := by
  obtain ⟨e, κ, hκ_pos, _, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn (p := (y, t)) ht
  have hW_p : fl.WMat y t e = Matrix.diagonal κ := by
    ext i j
    simp only [WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [fl.hf_eq_basis ht e, hW_p, fl.F.val_diagonal, realSgn_neg_of_neg hp_neg]
  have hpos := mul_pos (mul_pos (fl.hφ_pos (y, t) ht) (fl.hψ_pos y))
    (Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) fl.p_exp)
  nlinarith

omit [T2Space M] [BoundarylessManifold I M] in
/-- Matrix of `Λ^♯` in any basis in a spaceform of sectional curvature `K_N` is `(K_N * f) • 1`. -/
lemma HasConstSectCurv_LambdaMat_eq {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) :
    fl.LambdaMat hp e = (K_N * fl.f p.1 p.2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [LambdaMat, fl.HasConstSectCurv_LambdaSharp_eq hcsc hp (e j), map_smul, smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, Matrix.smul_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]

omit [BoundarylessManifold I M] in
/-- In a `g_t`-orthonormal eigenbasis `(e, κ)` of `W(p)` in a spaceform (so `Λ` is symmetric),
`W_mat * A_mat = A_matᵀ * W_mat` (i.e., `A` is `h`-selfadjoint, matching Lemma 5.1!). -/
lemma WMat_mul_AMat_eq_transpose {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat := Matrix.diagonal κ
    let A_mat := fl.AMat p.1 p.2 e
    W_mat * A_mat = A_matᵀ * W_mat := by
  intro W_mat A_mat
  have hrepr_g : ∀ (i : Fin n) (u : TangentSpace I p.1),
      e.repr u i = fl.gMetric p.2 hp p.1 u (e i) := fun i u => by
    have hu := (e.sum_repr u).symm
    conv_rhs => rw [hu]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    have ht : ∀ k : Fin n, fl.gMetric p.2 hp p.1 (e.repr u k • e k) (e i) =
        if k = i then e.repr u k else 0 := fun k => by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth k i]; split_ifs <;> ring
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ext i j
  simp only [Matrix.mul_apply, W_mat, Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    have hAij : A_mat i j = fl.gMetric p.2 hp p.1 (fl.A p (e j)) (e i) := by
      simp only [A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact hrepr_g i _
    have hAji : A_mat j i = fl.gMetric p.2 hp p.1 (fl.A p (e i)) (e j) := by
      simp only [A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact hrepr_g j _
    rw [hAij, hAji]
    have h1 : κ i * fl.gMetric p.2 hp p.1 (fl.A p (e j)) (e i) = fl.h p (e i) (fl.A p (e j)) := by
      rw [← fl.g_W_eq_h hp, heig i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        (fl.gMetric p.2 hp).apply_comm p.1]
    have h2 : fl.gMetric p.2 hp p.1 (fl.A p (e i)) (e j) * κ j = fl.h p (e j) (fl.A p (e i)) := by
      rw [← fl.g_W_eq_h hp, heig j, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        (fl.gMetric p.2 hp).apply_comm p.1, mul_comm]
    rw [h1, h2]
    have h31 := (fl.lemma_3_1 hp (e i) (e j)).2
    have hΛ_symm : fl.Lambda p (e i) (e j) = fl.Lambda p (e j) (e i) := by
      rw [fl.HasConstSectCurv_Lambda_eq hcsc hp, fl.HasConstSectCurv_Lambda_eq hcsc hp,
        (fl.gMetric p.2 hp).apply_comm p.1]
    rw [hΛ_symm] at h31
    have hBeq : fl.B p (e i) (e j) = fl.B p (e j) (e i) := by linarith
    have hfne : fl.f p.1 p.2 ≠ 0 := fl.hf_ne p.1 p.2 hp
    have hBdef : ∀ a b, fl.B p a b = (fl.f p.1 p.2)⁻¹ * fl.h p a (fl.A p b) := fun _ _ => rfl
    rw [hBdef, hBdef] at hBeq
    exact mul_left_cancel₀ (inv_ne_zero hfne) hBeq
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [T2Space M] [BoundarylessManifold I M] in
/-- Euler 1-homogeneity identity: `∑_i f'_i * h(e_i, e_i) = p * f`. -/
lemma sum_fDeriv_h_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    ∑ i : Fin n, f' i * fl.h p (e i) (e i) = fl.p_exp * fl.f p.1 p.2 :=
  fl.toSpeedData.sum_fDeriv_h_eq hp e κ hκ_pos horth heig

omit [T2Space M] [BoundarylessManifold I M] in
/-- First derivative formula `fderiv f_op W_mat Y = ∑_i f'_i * Y i i` in an eigenbasis. -/
lemma fderiv_f_op_eq_sum_diag {p : M × ℝ} (_hp : p.2 ∈ Set.Ioo 0 fl.T)
    (κ : Fin n → ℝ) (hκ_pos : ∀ i, 0 < κ i) (Y : Matrix (Fin n) (Fin n) ℝ) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    fderiv ℝ f_op W_mat Y = ∑ i : Fin n, f' i * Y i i :=
  fl.toSpeedData.fderiv_f_op_eq_sum_diag _hp κ hκ_pos Y

/-- We only need the smoothness of the weight at values attained by the support. -/
private lemma weight_deriv_differentiableAt {φ : ℝ → ℝ} {a : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ a) : DifferentiableAt ℝ (deriv φ) a :=
  ((hφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma weight_log_deriv {φ : ℝ → ℝ} {a : ℝ}
    (hφ : DifferentiableAt ℝ φ a) (ha : 0 < φ a) :
    deriv (Real.log ∘ φ) a = deriv φ a / φ a := by
  simpa only [Function.comp_def, inv_mul_eq_div] using
    ((Real.hasDerivAt_log ha.ne').comp a hφ.hasDerivAt).deriv

private lemma weight_log_deriv2 {φ : ℝ → ℝ} {a : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ a) (ha : 0 < φ a) :
    deriv (deriv (Real.log ∘ φ)) a =
      deriv (deriv φ) a / φ a - (deriv φ a / φ a) ^ 2 := by
  have hpos : ∀ᶠ x in 𝓝 a, 0 < φ x :=
    hφ.continuousAt.eventually (isOpen_Ioi.mem_nhds ha)
  have hc : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 1 φ x :=
    (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hev : deriv (Real.log ∘ φ) =ᶠ[𝓝 a] fun x => deriv φ x / φ x := by
    filter_upwards [hpos, hc] with x hx hcx
    exact weight_log_deriv (hcx.differentiableAt one_ne_zero) hx
  have hd := (hφ.differentiableAt (by simp)).hasDerivAt
  have hd' := (weight_deriv_differentiableAt hφ).hasDerivAt
  rw [hev.deriv_eq, (hd'.fun_div hd ha.ne').deriv]
  field_simp [ha.ne']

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
        (fl.f p.1 p.2)⁻¹ * fderiv ℝ f_op W_mat Wdot_mat :=
  fl.toSpeedData.u_eq_logφ_add_fderiv hp e κ hκ_pos heig

omit [T2Space M] [BoundarylessManifold I M] in
/-- Entrywise expansion `h(A e_i, A e_i) = ∑_k κ k * (A_mat k i)²` in a `g_t`-orthonormal eigenbasis. -/
lemma h_A_A_eq_sum_sq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (i : Fin n) :
    fl.h p (fl.A p (e i)) (fl.A p (e i)) = ∑ k : Fin n, κ k * (fl.AMat p.1 p.2 e k i) ^ 2 :=
  fl.toSpeedData.h_A_A_eq_sum_sq hp e κ horth heig i

omit [T2Space M] [BoundarylessManifold I M] in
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
      fderiv ℝ f_op W_mat ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * ηᵀ * 1 * W_mat⁻¹ * η) :=
  fl.toSpeedData.sum_fDeriv_hAA_eq_remark_2_10 hp e κ hκ_pos horth heig

omit [T2Space M] [BoundarylessManifold I M] in
/-- **Remark 2.10 lower bound** for ANY `CurvatureSpeedFlow` on ANY manifold:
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
      ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) :=
  fl.toSpeedData.sum_fDeriv_hAA_ge_remark_2_10 hp e κ hκ_pos horth heig

omit [BoundarylessManifold I M] in
/-- In a flat ambient space (`IsFlatMetric gN`), `∑_i f'_i h(A e_i, A e_i) = d_W f(Ẇ W⁻¹ Ẇ)`! -/
lemma sum_fDeriv_hAA_eq_flat_Wdot {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hflat : IsFlatMetric gN)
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
    ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) =
      fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat) := by
  intro W_mat A_mat Λ_mat Wdot_mat c f_op f'
  have hcsc0 := hflat.hasConstSectCurv_zero
  have hΛ0 : Λ_mat = 0 := by
    dsimp only [Λ_mat]; rw [fl.HasConstSectCurv_LambdaMat_eq hcsc0 hp e]; simp
  have hWA : W_mat * A_mat = A_matᵀ * W_mat := fl.WMat_mul_AMat_eq_transpose hcsc0 hp e κ horth heig
  have hWdot : Wdot_mat = A_mat * W_mat := by simp [Wdot_mat, hΛ0]
  have hWinvW : W_mat * W_mat⁻¹ = 1 := by
    have hmul : W_mat * Matrix.diagonal (fun k => (κ k)⁻¹) = 1 := by
      ext a b
      simp only [W_mat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos a))]
        · simp [hab]
      · intro k _ hka; simp [Ne.symm hka]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [Matrix.inv_eq_right_inv hmul]
    exact hmul
  have hWWiW : Wdot_mat * W_mat⁻¹ * Wdot_mat = A_mat * A_mat * W_mat := by
    rw [hWdot, Matrix.mul_assoc A_mat W_mat W_mat⁻¹, hWinvW, Matrix.mul_one, Matrix.mul_assoc]
  rw [fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos, hWWiW]
  refine Finset.sum_congr rfl fun i _ => ?_; congr 1
  rw [fl.h_A_A_eq_sum_sq hp e κ horth heig i]
  have hκA : ∀ k : Fin n, κ k * A_mat k i = κ i * A_mat i k := fun k => by
    have h := congrFun (congrFun hWA k) i
    simp only [W_mat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply] at h
    rw [Finset.sum_eq_single k, Finset.sum_eq_single i] at h
    · simp only [↓reduceIte] at h; linarith
    · intro l _ hli; simp [hli]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  symm
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [W_mat, Matrix.diagonal_apply, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hκA k
    calc A_mat i k * A_mat k i * κ i = (κ i * A_mat i k) * A_mat k i := by ring
      _ = (κ k * A_mat k i) * A_mat k i := by rw [← h]
      _ = κ k * A_mat k i ^ 2 := by ring
  · intro k _ hki; simp [W_mat, hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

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

/-- At a spatial minimum of `u` the zeroth order terms in (3.12) bound `∂ₜ u` from below. -/
lemma parabolicOperator_u_le_deriv_at_localMin {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    fl.parabolicOperator hp e κ fl.u ≤ deriv (fl.u p.1) p.2 :=
  le_trans ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).le
    (fl.master_evolution_at_localMin hp hmin e κ hκ_pos horth heig)

/-- The reverse inequality at a spatial maximum. -/
lemma deriv_le_parabolicOperator_u_at_localMax {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmax : IsLocalMax (fun y : M => fl.u y p.2) p.1)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    deriv (fl.u p.1) p.2 ≤ fl.parabolicOperator hp e κ fl.u :=
  le_trans (fl.master_evolution_at_localMax hp hmax e κ hκ_pos horth heig)
    ((fl.parabolicOperator_u hp e κ).trans
      (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).symm.le

/-- The quantity `q = t (u - β) + p / (p + 1)` in Lemma 5.2. -/
def harnackQ (β : ℝ) (y : M) (t : ℝ) : ℝ :=
  t * (fl.u y t - β) + fl.p_exp / (fl.p_exp + 1)

omit [T2Space M] [BoundarylessManifold I M] in
lemma sliceGrad_harnackQ {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) (β : ℝ) :
    fl.sliceGrad ht (fl.harnackQ β) = fun y => t • fl.sliceGrad ht fl.u y := by
  funext y
  have hu : MDifferentiableAt I 𝓘(ℝ) (fun z => fl.u z t) y :=
    (ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) y (fl.contMDiffAt_u (p := (y, t)) ht)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := t)))).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt I 𝓘(ℝ) (fun z => fl.u z t - β) y := hu.sub (mdifferentiableAt_const (c := β))
  have hw : MDifferentiableAt I 𝓘(ℝ) (fun z => t * (fl.u z t - β)) y := (mdifferentiableAt_const (c := t)).mul hv
  unfold sliceGrad NormalStaticFlow.gradGTilde NormalStaticFlow.gTildeSharp harnackQ
  rw [mvfderiv_fun_add hw mdifferentiableAt_const, mvfderiv_fun_mul mdifferentiableAt_const hv,
      mvfderiv_fun_sub hu mdifferentiableAt_const]
  simp only [mvfderiv_const, smul_zero, sub_zero, add_zero, map_smul]

omit [BoundarylessManifold I M] in
/-- The product rule for the Harnack quantity in Lemma 5.2. -/
theorem parabolicOperator_harnackQ {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) (β : ℝ) :
    fl.parabolicOperator hp e κ (fl.harnackQ β) =
      fl.u p.1 p.2 - β + p.2 * fl.parabolicOperator hp e κ fl.u := by
  let Z : ∀ y : M, TangentSpace I y := fl.sliceGrad hp fl.u
  have hZ : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Z y)) p.1 := by
    unfold Z
    rw [fl.sliceGrad_u hp]
    exact (fl.contMDiffAt_gradGTildeU hp).comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hc : ∀ (D : CovariantDerivative I E (fun y : M => TangentSpace I y)) (v : TangentSpace I p.1),
      D (fun y => p.2 • Z y) p.1 v = p.2 • D Z p.1 v := by
    intro D v
    have h := (D.isCovariantDerivativeOn (s := Set.univ)).leibniz_apply
      (hZ.mdifferentiableAt (by simp)) (mdifferentiableAt_const (c := p.2)) v (Set.mem_univ _)
    rw [mvfderiv_const, FunLike.coe_zero, Pi.zero_apply, zero_smul, add_zero] at h
    exact h
  have hg (v w : TangentSpace I p.1) :
      fl.gTilde p (p.2 • v) w = p.2 * fl.gTilde p v w := by
    have hg' (x : TangentSpace I p.1) : fl.gTilde p x w = fl.gTildeMetric p.2 hp p.1 x w :=
      (fl.hgTilde_eq p.2 hp p.1 x w).symm
    rw [hg', hg', map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hD (v : TangentSpace I p.1) :
      fl.diffTensor hp (fun y => p.2 • Z y) v = p.2 • fl.diffTensor hp Z v := by
    unfold NormalStaticFlow.diffTensor NormalStaticFlow.affineConn
    rw [hc, hc, fl.gTilde_symm hp v, hg, fl.gTilde_symm hp v (Z p.1),
      smul_sub, smul_add, smul_smul]
  have hrm (i : Fin n) : nondegRm gN (fl.x p) (fl.dx p (p.2 • Z p.1)) (fl.dx p (e i))
        (fl.ν p) (fl.dx p (e i)) =
      p.2 * nondegRm gN (fl.x p) (fl.dx p (Z p.1)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) := by
    rw [fl.dx_smul, nondegRm_pair_symm, nondegRm_skew_last,
      nondegRm_pair_symm gN (fl.x p) (fl.dx p (Z p.1)), nondegRm_skew_last gN (fl.x p)
        (fl.ν p) (fl.dx p (e i)) (fl.dx p (Z p.1))]
    unfold nondegRm
    rw [map_smul, smul_eq_mul, mul_neg]
  have hu : DifferentiableAt ℝ (fl.u p.1) p.2 :=
    (contMDiffAt_iff_contDiffAt.mp ((fl.contMDiffAt_u hp).comp p.2
      (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
  have htime : deriv (fl.harnackQ β p.1) p.2 =
      fl.u p.1 p.2 - β + p.2 * deriv (fl.u p.1) p.2 := by
    simpa only [one_mul] using! (((hasDerivAt_id' p.2).fun_mul
      (hu.hasDerivAt.sub_const β)).add_const (fl.p_exp / (fl.p_exp + 1))).deriv
  have hsum (a b : Fin n → ℝ) :
      ∑ i, a i * (p.2 * b i) = p.2 * ∑ i, a i * b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  dsimp only [parabolicOperator]
  rw [htime, fl.sliceGrad_harnackQ hp]
  subst Z
  simp_rw [hc, hD, hg, hrm]
  simp_rw [hsum]
  ring


omit [T2Space M] [BoundarylessManifold I M] in
private lemma support_deriv_or_const
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    (deriv (fun r => fl.s_fn (p.1, r)) p.2 = -fl.f p.1 p.2 ∧
      deriv (deriv (fun r => fl.s_fn (p.1, r))) p.2 = -fl.u p.1 p.2 * fl.f p.1 p.2) ∨
    (deriv fl.φ (fl.s_fn p) = 0 ∧ deriv (deriv fl.φ) (fl.s_fn p) = 0) := by
  rcases hsdot with hs | hφ
  · left
    refine ⟨hs p.1 p.2 hp, ?_⟩
    have hev : deriv (fun r : ℝ => fl.s_fn (p.1, r)) =ᶠ[𝓝 p.2] fun r => -fl.f p.1 r :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hp) fun r hr => hs p.1 r hr
    have hf_d : DifferentiableAt ℝ (fl.f p.1) p.2 :=
      (contMDiffAt_iff_contDiffAt.mp ((fl.hf_sm p).comp p.2
        (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
    rw [hev.deriv_eq, hf_d.hasDerivAt.fun_neg.deriv]
    unfold NormalStaticFlow.u
    field_simp [fl.hf_ne p.1 p.2 hp]
  · right
    have hz : deriv fl.φ = fun _ => (0 : ℝ) := by funext x; rw [hφ, deriv_const]
    rw [hz, deriv_const]
    exact ⟨rfl, rfl⟩


/-- The lower bound for `L u` in flat ambient spaces, (5.5). -/
theorem lemma_5_2_eq_5_5_flat (hflat : IsFlatMetric gN)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hcurv : (0 < fl.p_exp ∧ ConcaveOn ℝ (posCone n) fl.F.dualΦ) ∨
             (fl.p_exp < -1 ∧ ConvexOn ℝ (posCone n) fl.F.dualΦ))
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let φv := fl.φ (fl.s_fn p)
    let φ' := deriv fl.φ (fl.s_fn p)
    let φ'' := deriv (deriv fl.φ) (fl.s_fn p)
    let fv := fl.f p.1 p.2
    let uv := fl.u p.1 p.2
    ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 +
      φv⁻¹ ^ 2 * (φ'' * φv + ((1 - fl.p_exp) / fl.p_exp) * φ' ^ 2) * fv ^ 2 +
      (2 / fl.p_exp) * (φ' / φv) * fv * uv ≤ fl.parabolicOperator hp e κ fl.u := by
  intro φv φ' φ'' fv uv
  have h37 := ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).symm.le
  dsimp only at h37
  have hpar := hflat.hasParallelCurvature
  have hcsc0 := hflat.hasConstSectCurv_zero
  have hΛ0 : fl.LambdaMat hp e = 0 := by
    rw [fl.HasConstSectCurv_LambdaMat_eq hcsc0 hp e]; simp
  have hRm0 : nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) = 0 := hflat _ _ _ _ _
  have hRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p)
      (fl.dx p (fl.W p (e i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hflat]; ring
  have hDRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
      nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpar, hpar]; ring
  rw [hΛ0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.mul_zero, Matrix.trace_zero,
    hRm0, hRm_sum0, hDRm_sum0] at h37
  simp only [mul_zero, add_zero] at h37
  -- Replace `∑_i f'_i h(A e_i, A e_i)` by `fderiv f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat)`:
  have hAA := fl.sum_fDeriv_hAA_eq_flat_Wdot hp hflat e κ hκ_pos horth heig
  dsimp only at hAA
  rw [hΛ0, add_zero] at hAA
  rw [hAA] at h37
  -- Apply Lemma 5.1 (`lemma_5_1_invConcave` when `p > 0`, `lemma_5_1_invConvex` when `p < -1`).
  let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
  let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
  let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat
  let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hWA := fl.WMat_mul_AMat_eq_transpose hcsc0 hp e κ horth heig
  have hA_selfadj : (1 * (1 * Matrix.diagonal κ * 1)) * A_mat =
      A_matᵀ * (1 * (1 * Matrix.diagonal κ * 1)) := by
    simp only [Matrix.one_mul, Matrix.mul_one]; exact hWA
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
  have h51_div : ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * (fderiv ℝ f_op W_mat Wdot_mat) ^ 2 ≤
      fv⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
        2 * fv⁻¹ * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat) := by
    rcases hcurv with ⟨hp_pos, hconc⟩ | ⟨hp_lt, hconv⟩
    · have h51 := fl.F.lemma_5_1_invConcave hconc hκ_pos hκ_pos (fl.hF_pos κ hκ_pos)
        (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1) (by simp)
        hA_selfadj 0 fl.hp_ne hc_pos
      simp only [Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero] at h51
      rw [hf_val] at h51
      have hf_pos : 0 < fv := fl.f_pos_of_p_pos (y := p.1) hp hp_pos
      have hmul := mul_le_mul_of_nonneg_left h51 (inv_nonneg.mpr (le_of_lt hf_pos))
      linarith [show fv⁻¹ * (((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat ^ 2) =
        ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * fderiv ℝ f_op W_mat Wdot_mat ^ 2 by ring,
        show fv⁻¹ * (secondDirDeriv f_op W_mat Wdot_mat + 2 * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat)) =
          fv⁻¹ * secondDirDeriv f_op W_mat Wdot_mat + 2 * fv⁻¹ * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat) by ring]
    · have h51 := fl.F.lemma_5_1_invConvex hconv hκ_pos hκ_pos (fl.hF_pos κ hκ_pos)
        (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1) (by simp)
        hA_selfadj 0 fl.hp_ne hc_pos
      simp only [Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero] at h51
      rw [hf_val] at h51
      have hf_neg : fv < 0 := fl.f_neg_of_p_neg (y := p.1) hp (by linarith)
      have hmul := mul_le_mul_of_nonpos_left h51 (inv_nonpos.mpr (le_of_lt hf_neg))
      linarith [show fv⁻¹ * (((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat ^ 2) =
        ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * fderiv ℝ f_op W_mat Wdot_mat ^ 2 by ring,
        show fv⁻¹ * (secondDirDeriv f_op W_mat Wdot_mat + 2 * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat)) =
          fv⁻¹ * secondDirDeriv f_op W_mat Wdot_mat + 2 * fv⁻¹ * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat) by ring]
  -- Evaluate `sdot = -fv`, `sddot = -uv * fv`, `lφ' = φ' / φv`, `lφ'' = φ'' / φv - (φ' / φv)²`, `d_W f(Ẇ) = fv * (uv + (φ' / φv) * fv)`:
  have hs := fl.support_deriv_or_const hsdot hp
  have hφ_pos : 0 < φv := fl.hφ_pos p hp
  have hφ_ne : φv ≠ 0 := ne_of_gt hφ_pos
  have hlφ' : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = φ' / φv :=
    weight_log_deriv ((fl.hφ_sm p hp).differentiableAt (by simp)) hφ_pos
  have hlφ'' : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = φ'' / φv - (φ' / φv) ^ 2 :=
    weight_log_deriv2 (fl.hφ_sm p hp) hφ_pos
  have hu_dec := fl.u_eq_logφ_add_fderiv hp e κ hκ_pos heig
  dsimp only at hu_dec
  have hw : (φ' / φv) * deriv (fun r => fl.s_fn (p.1, r)) p.2 = (φ' / φv) * -fv := by
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact congrArg ((φ' / φv) * ·) h
    · simp [show φ' = 0 from h]
  rw [hΛ0, add_zero, hlφ', hw] at hu_dec
  have hf_ne : fv ≠ 0 := fl.hf_ne p.1 p.2 hp
  have hfd_val : fderiv ℝ f_op W_mat Wdot_mat = fv * (uv + (φ' / φv) * fv) := by
    have h1 : fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat = uv + (φ' / φv) * fv := by linarith
    calc fderiv ℝ f_op W_mat Wdot_mat = fv * (fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) := by
          field_simp [hf_ne]
      _ = fv * (uv + (φ' / φv) * fv) := by rw [h1]
  have hstep :
      (φ'' / φv - (φ' / φv) ^ 2) * (-fv) ^ 2 + (φ' / φv) * (-uv * fv) +
      (-fv / fv) * (φ' / φv) * (fv * (uv + (φ' / φv) * fv)) +
      ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * (fv * (uv + (φ' / φv) * fv)) ^ 2 ≤
        fl.parabolicOperator hp e κ fl.u := by
    rw [hlφ', hlφ'', hfd_val] at h37
    rw [hfd_val] at h51_div
    rcases hs with ⟨hsdot_eq, hsddot_eq⟩ | ⟨hd, hdd⟩
    · rw [hsdot_eq, hsddot_eq] at h37
      linarith only [h37, h51_div]
    · simp only [show φ' = 0 from hd, show φ'' = 0 from hdd, zero_div, zero_pow (by decide : 2 ≠ 0),
        sub_zero, mul_zero, zero_mul, zero_add, add_zero] at h37 h51_div ⊢
      linarith only [h37, h51_div]
  refine le_trans (le_of_eq ?_) hstep
  have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
  field_simp [hf_ne, hφ_ne, hp_ne]
  ring

/-- **Lemma 5.2 (Case 1, flat space, `p > 0` or `p < -1`, Eq. (5.5))**:
at a spatial local minimum `(y, t)` (`t ∈ (0, T)`) of `u(·, t)`, in a flat ambient space with
`ṡ = -f` or `φ ≡ 1`, and `F` inverse concave (when `p > 0`) or inverse convex (when `p < -1`):
`∂_t u ≥ ((p + 1) / p) u² + φ⁻² (φ'' φ + ((1 - p) / p) φ'²) f² + (2 / p) (φ' / φ) f u`. -/
theorem lemma_5_2_flat_min (hflat : IsFlatMetric gN)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hcurv : (0 < fl.p_exp ∧ ConcaveOn ℝ (posCone n) fl.F.dualΦ) ∨
             (fl.p_exp < -1 ∧ ConvexOn ℝ (posCone n) fl.F.dualΦ))
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1) :
    let φv := fl.φ (fl.s_fn p)
    let φ' := deriv fl.φ (fl.s_fn p)
    let φ'' := deriv (deriv fl.φ) (fl.s_fn p)
    let fv := fl.f p.1 p.2
    let uv := fl.u p.1 p.2
    ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 +
      φv⁻¹ ^ 2 * (φ'' * φv + ((1 - fl.p_exp) / fl.p_exp) * φ' ^ 2) * fv ^ 2 +
      (2 / fl.p_exp) * (φ' / φv) * fv * uv ≤ deriv (fl.u p.1) p.2 := by
  obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn hp
  exact le_trans (fl.lemma_5_2_eq_5_5_flat hflat hsdot hcurv hp e κ hκ_pos horth heig)
    (fl.parabolicOperator_u_le_deriv_at_localMin hp hmin e κ hκ_pos horth heig)

/-- The upper bound for `L u` for inverse concave speeds of negative degree. -/
theorem lemma_5_2_eq_5_5_flat_reversed (hflat : IsFlatMetric gN)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hp_neg : fl.p_exp < 0) (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let φv := fl.φ (fl.s_fn p)
    let φ' := deriv fl.φ (fl.s_fn p)
    let φ'' := deriv (deriv fl.φ) (fl.s_fn p)
    let fv := fl.f p.1 p.2
    let uv := fl.u p.1 p.2
    fl.parabolicOperator hp e κ fl.u ≤
      ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 +
      φv⁻¹ ^ 2 * (φ'' * φv + ((1 - fl.p_exp) / fl.p_exp) * φ' ^ 2) * fv ^ 2 +
      (2 / fl.p_exp) * (φ' / φv) * fv * uv := by
  intro φv φ' φ'' fv uv
  have h37 := ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).le
  dsimp only at h37
  have hpar := hflat.hasParallelCurvature
  have hcsc0 := hflat.hasConstSectCurv_zero
  have hΛ0 : fl.LambdaMat hp e = 0 := by
    rw [fl.HasConstSectCurv_LambdaMat_eq hcsc0 hp e]; simp
  have hRm0 : nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) = 0 := hflat _ _ _ _ _
  have hRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p)
      (fl.dx p (fl.W p (e i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hflat]; ring
  have hDRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
      nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpar, hpar]; ring
  rw [hΛ0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.mul_zero, Matrix.trace_zero,
    hRm0, hRm_sum0, hDRm_sum0] at h37
  simp only [mul_zero, add_zero] at h37
  have hAA := fl.sum_fDeriv_hAA_eq_flat_Wdot hp hflat e κ hκ_pos horth heig
  dsimp only at hAA
  rw [hΛ0, add_zero] at hAA
  rw [hAA] at h37
  let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
  let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
  let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat
  let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hWA := fl.WMat_mul_AMat_eq_transpose hcsc0 hp e κ horth heig
  have hA_selfadj : (1 * (1 * Matrix.diagonal κ * 1)) * A_mat =
      A_matᵀ * (1 * (1 * Matrix.diagonal κ * 1)) := by
    simp only [Matrix.one_mul, Matrix.mul_one]; exact hWA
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
  have h51 := fl.F.lemma_5_1_invConcave hconc hκ_pos hκ_pos (fl.hF_pos κ hκ_pos)
    (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1) (by simp)
    hA_selfadj 0 fl.hp_ne hc_pos
  simp only [Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero] at h51
  rw [hf_val] at h51
  have hf_neg : fv < 0 := fl.f_neg_of_p_neg (y := p.1) hp hp_neg
  have hmul := mul_le_mul_of_nonpos_left h51 (inv_nonpos.mpr (le_of_lt hf_neg))
  have h51_div : fv⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
        2 * fv⁻¹ * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat) ≤
      ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * (fderiv ℝ f_op W_mat Wdot_mat) ^ 2 := by
    linarith [show fv⁻¹ * (((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat ^ 2) =
      ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * fderiv ℝ f_op W_mat Wdot_mat ^ 2 by ring,
      show fv⁻¹ * (secondDirDeriv f_op W_mat Wdot_mat + 2 * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat)) =
        fv⁻¹ * secondDirDeriv f_op W_mat Wdot_mat + 2 * fv⁻¹ * fderiv ℝ f_op W_mat (Wdot_mat * W_mat⁻¹ * Wdot_mat) by ring]
  have hs := fl.support_deriv_or_const hsdot hp
  have hφ_pos : 0 < φv := fl.hφ_pos p hp
  have hφ_ne : φv ≠ 0 := ne_of_gt hφ_pos
  have hlφ' : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = φ' / φv :=
    weight_log_deriv ((fl.hφ_sm p hp).differentiableAt (by simp)) hφ_pos
  have hlφ'' : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = φ'' / φv - (φ' / φv) ^ 2 :=
    weight_log_deriv2 (fl.hφ_sm p hp) hφ_pos
  have hu_dec := fl.u_eq_logφ_add_fderiv hp e κ hκ_pos heig
  dsimp only at hu_dec
  have hw : (φ' / φv) * deriv (fun r => fl.s_fn (p.1, r)) p.2 = (φ' / φv) * -fv := by
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact congrArg ((φ' / φv) * ·) h
    · simp [show φ' = 0 from h]
  rw [hΛ0, add_zero, hlφ', hw] at hu_dec
  have hf_ne : fv ≠ 0 := fl.hf_ne p.1 p.2 hp
  have hfd_val : fderiv ℝ f_op W_mat Wdot_mat = fv * (uv + (φ' / φv) * fv) := by
    have h1 : fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat = uv + (φ' / φv) * fv := by linarith
    calc fderiv ℝ f_op W_mat Wdot_mat = fv * (fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) := by
          field_simp [hf_ne]
      _ = fv * (uv + (φ' / φv) * fv) := by rw [h1]
  have hstep : fl.parabolicOperator hp e κ fl.u ≤
      (φ'' / φv - (φ' / φv) ^ 2) * (-fv) ^ 2 + (φ' / φv) * (-uv * fv) +
      (-fv / fv) * (φ' / φv) * (fv * (uv + (φ' / φv) * fv)) +
      ((fl.p_exp + 1) / fl.p_exp) * fv⁻¹ ^ 2 * (fv * (uv + (φ' / φv) * fv)) ^ 2 := by
    rw [hlφ', hlφ'', hfd_val] at h37
    rw [hfd_val] at h51_div
    rcases hs with ⟨hsdot_eq, hsddot_eq⟩ | ⟨hd, hdd⟩
    · rw [hsdot_eq, hsddot_eq] at h37
      linarith only [h37, h51_div]
    · simp only [show φ' = 0 from hd, show φ'' = 0 from hdd, zero_div, zero_pow (by decide : 2 ≠ 0),
        sub_zero, mul_zero, zero_mul, zero_add, add_zero] at h37 h51_div ⊢
      linarith only [h37, h51_div]
  refine le_trans hstep (le_of_eq ?_)
  have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
  field_simp [hf_ne, hφ_ne, hp_ne]
  ring

/-- **Lemma 5.2 (Case 1, flat space, `-1 < p < 0`, reversed Eq. (5.5))**:
at a spatial local maximum `(y, t)` (`t ∈ (0, T)`) of `u(·, t)`, in a flat ambient space with
`ṡ = -f` or `φ ≡ 1`, `-1 < p < 0`, and `F` inverse concave:
`∂_t u ≤ ((p + 1) / p) u² + φ⁻² (φ'' φ + ((1 - p) / p) φ'²) f² + (2 / p) (φ' / φ) f u`. -/
theorem lemma_5_2_flat_max (hflat : IsFlatMetric gN)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hp_neg : fl.p_exp < 0) (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmax : IsLocalMax (fun y : M => fl.u y p.2) p.1) :
    let φv := fl.φ (fl.s_fn p)
    let φ' := deriv fl.φ (fl.s_fn p)
    let φ'' := deriv (deriv fl.φ) (fl.s_fn p)
    let fv := fl.f p.1 p.2
    let uv := fl.u p.1 p.2
    deriv (fl.u p.1) p.2 ≤
      ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 +
      φv⁻¹ ^ 2 * (φ'' * φv + ((1 - fl.p_exp) / fl.p_exp) * φ' ^ 2) * fv ^ 2 +
      (2 / fl.p_exp) * (φ' / φv) * fv * uv := by
  obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn hp
  exact le_trans (fl.deriv_le_parabolicOperator_u_at_localMax hp hmax e κ hκ_pos horth heig)
    (fl.lemma_5_2_eq_5_5_flat_reversed hflat hsdot hp_neg hconc hp e κ hκ_pos horth heig)

/-- The inverse concave critical case, with negative speed. -/
theorem lemma_5_2_flat_critical_invConcave (hflat : IsFlatMetric gN)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    fl.parabolicOperator hp e κ fl.u ≤ 0 := by
  have h37 := ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).le
  dsimp only at h37
  have hpar := hflat.hasParallelCurvature
  have hcsc0 := hflat.hasConstSectCurv_zero
  have hΛ0 : fl.LambdaMat hp e = 0 := by
    rw [fl.HasConstSectCurv_LambdaMat_eq hcsc0 hp e]; simp
  have hlφ_const : Real.log ∘ fl.φ = fun _ => (0 : ℝ) := by
    funext x; simp [hφ_one]
  have hlφ'0 : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = 0 := by
    rw [hlφ_const, deriv_const]
  have hlφ''0 : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = 0 := by
    have : deriv (Real.log ∘ fl.φ) = fun _ => (0 : ℝ) := by
      funext x; rw [hlφ_const, deriv_const]
    rw [this, deriv_const]
  have hRm0 : nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) = 0 := hflat _ _ _ _ _
  have hRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p)
      (fl.dx p (fl.W p (e i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hflat]; ring
  have hDRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
      nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpar, hpar]; ring
  rw [hlφ'0, hlφ''0, hΛ0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.mul_zero,
    Matrix.trace_zero, hRm0, hRm_sum0, hDRm_sum0] at h37
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h37
  have hAA := fl.sum_fDeriv_hAA_eq_flat_Wdot hp hflat e κ hκ_pos horth heig
  dsimp only at hAA
  rw [hΛ0, add_zero] at hAA
  rw [hAA] at h37
  have hc_pos : 0 < fl.φ (fl.s_fn p) * fl.ψ p.1 := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hWA := fl.WMat_mul_AMat_eq_transpose hcsc0 hp e κ horth heig
  have hA_selfadj : (1 * (1 * Matrix.diagonal κ * 1)) * fl.AMat p.1 p.2 e =
      (fl.AMat p.1 p.2 e)ᵀ * (1 * (1 * Matrix.diagonal κ * 1)) := by
    simp only [Matrix.one_mul, Matrix.mul_one]; exact hWA
  have h51 := fl.F.lemma_5_1_invConcave hconc hκ_pos hκ_pos (fl.hF_pos κ hκ_pos)
    (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1) (by simp)
    hA_selfadj 0 fl.hp_ne hc_pos
  simp only [Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero] at h51
  have hcoeff0 : (fl.p_exp + 1) / fl.p_exp = 0 := by rw [hp_neg1]; norm_num
  rw [hcoeff0, zero_mul, zero_mul] at h51
  have hf_neg : fl.f p.1 p.2 < 0 := fl.f_neg_of_p_neg (y := p.1) hp (by linarith)
  have hmul := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt hf_neg)) h51
  linarith

/-- **Critical case `p = -1, φ ≡ 1` in flat space (spatial extremum inequalities)**:
Since `f = -ψ F⁻¹ < 0`, division by `f` reverses the inequality in Lemma 5.1.
- `F` inverse concave ⇒ `∂_t u ≤ 0` at every spatial local maximum (`sup u` is nonincreasing),
- `F` inverse convex ⇒ `∂_t u ≥ 0` at every spatial local minimum (`inf u` is nondecreasing). -/
theorem lemma_5_2_flat_crit_invConcave_max (hflat : IsFlatMetric gN)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmax : IsLocalMax (fun y : M => fl.u y p.2) p.1) :
    deriv (fl.u p.1) p.2 ≤ 0 := by
  obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn hp
  exact le_trans (fl.deriv_le_parabolicOperator_u_at_localMax hp hmax e κ hκ_pos horth heig)
    (fl.lemma_5_2_flat_critical_invConcave hflat hp_neg1 hφ_one hconc hp e κ hκ_pos horth heig)

/-- The inverse convex critical case, with negative speed. -/
theorem lemma_5_2_flat_critical_invConvex (hflat : IsFlatMetric gN)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    0 ≤ fl.parabolicOperator hp e κ fl.u := by
  have h37 := ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).symm.le
  dsimp only at h37
  have hpar := hflat.hasParallelCurvature
  have hcsc0 := hflat.hasConstSectCurv_zero
  have hΛ0 : fl.LambdaMat hp e = 0 := by
    rw [fl.HasConstSectCurv_LambdaMat_eq hcsc0 hp e]; simp
  have hlφ_const : Real.log ∘ fl.φ = fun _ => (0 : ℝ) := by
    funext x; simp [hφ_one]
  have hlφ'0 : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = 0 := by
    rw [hlφ_const, deriv_const]
  have hlφ''0 : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = 0 := by
    have : deriv (Real.log ∘ fl.φ) = fun _ => (0 : ℝ) := by
      funext x; rw [hlφ_const, deriv_const]
    rw [this, deriv_const]
  have hRm0 : nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) = 0 := hflat _ _ _ _ _
  have hRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p)
      (fl.dx p (fl.W p (e i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hflat]; ring
  have hDRm_sum0 : ∑ i : Fin n,
      (|fl.p_exp| * (fl.φ (fl.s_fn p) * fl.ψ p.1) * (fl.F.Φ κ) ^ (fl.p_exp - 1) *
        fderiv ℝ fl.F.Φ κ (Pi.single i 1)) * (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
      nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpar, hpar]; ring
  rw [hlφ'0, hlφ''0, hΛ0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.mul_zero,
    Matrix.trace_zero, hRm0, hRm_sum0, hDRm_sum0] at h37
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h37
  have hAA := fl.sum_fDeriv_hAA_eq_flat_Wdot hp hflat e κ hκ_pos horth heig
  dsimp only at hAA
  rw [hΛ0, add_zero] at hAA
  rw [hAA] at h37
  have hc_pos : 0 < fl.φ (fl.s_fn p) * fl.ψ p.1 := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hWA := fl.WMat_mul_AMat_eq_transpose hcsc0 hp e κ horth heig
  have hA_selfadj : (1 * (1 * Matrix.diagonal κ * 1)) * fl.AMat p.1 p.2 e =
      (fl.AMat p.1 p.2 e)ᵀ * (1 * (1 * Matrix.diagonal κ * 1)) := by
    simp only [Matrix.one_mul, Matrix.mul_one]; exact hWA
  have h51 := fl.F.lemma_5_1_invConvex hconv hκ_pos hκ_pos (fl.hF_pos κ hκ_pos)
    (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1) (by simp)
    hA_selfadj 0 fl.hp_ne hc_pos
  simp only [Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero] at h51
  have hcoeff0 : (fl.p_exp + 1) / fl.p_exp = 0 := by rw [hp_neg1]; norm_num
  rw [hcoeff0, zero_mul, zero_mul] at h51
  have hf_neg : fl.f p.1 p.2 < 0 := fl.f_neg_of_p_neg (y := p.1) hp (by linarith)
  have hmul := mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt hf_neg)) h51
  linarith

theorem lemma_5_2_flat_crit_invConvex_min (hflat : IsFlatMetric gN)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1) :
    0 ≤ deriv (fl.u p.1) p.2 := by
  obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn hp
  exact le_trans (fl.lemma_5_2_flat_critical_invConvex hflat hp_neg1 hφ_one hconv hp e κ hκ_pos horth heig)
    (fl.parabolicOperator_u_le_deriv_at_localMin hp hmin e κ hκ_pos horth heig)

/-- The ratio `d_W f(Λ^♯) / f` in (5.4) and (5.6). -/
def lambdaRatio {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) : ℝ :=
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f_op := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
  (fl.f p.1 p.2)⁻¹ * fderiv ℝ f_op (Matrix.diagonal κ) (fl.LambdaMat hp e)

/-- The lower bound for `L u` in a spaceform, (5.6). -/
theorem lemma_5_2_eq_5_6_spaceform {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    (hp_pos : 0 < fl.p_exp) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let α : ℝ := K_N * ∑ i : Fin n, f' i
    let fv := fl.f p.1 p.2
    let uv := fl.u p.1 p.2
    fl.lambdaRatio hp e κ = α ∧
    ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 - (4 / fl.p_exp) * α * uv + (2 / fl.p_exp) * α ^ 2 +
      fl.σ * (1 - fl.p_exp) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fv⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) ≤
      fl.parabolicOperator hp e κ fl.u := by
  intro c f' α fv uv
  have h37 := ((fl.parabolicOperator_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).symm.le
  dsimp only at h37
  have hpar := hcsc.hasParallelCurvature
  have hΛ_eq := fl.HasConstSectCurv_LambdaMat_eq hcsc hp e
  have hlφ_const : Real.log ∘ fl.φ = fun _ => (0 : ℝ) := by funext x; simp [hφ_one]
  have hlφ'0 : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = 0 := by rw [hlφ_const, deriv_const]
  have hlφ''0 : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = 0 := by
    have : deriv (Real.log ∘ fl.φ) = fun _ => (0 : ℝ) := by funext x; rw [hlφ_const, deriv_const]
    rw [this, deriv_const]
  have hDRm0 : ∑ i : Fin n, f' i *
      (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
        nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpar, hpar]; ring
  have hcomm0 : fl.AMat p.1 p.2 e * fl.LambdaMat hp e - fl.LambdaMat hp e * fl.AMat p.1 p.2 e = 0 := by
    rw [hΛ_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]
  have heul := fl.sum_fDeriv_h_eq hp e κ hκ_pos horth heig
  dsimp only at heul
  have hf_pos : 0 < fv := fl.f_pos_of_p_pos (y := p.1) hp hp_pos
  have hf_ne : fv ≠ 0 := ne_of_gt hf_pos
  have h1mp : 1 - fv⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i) = 1 - fl.p_exp := by
    rw [heul]; field_simp [hf_ne]; dsimp only [fv]; ring
  rw [hlφ'0, hlφ''0, hcomm0, Matrix.mul_zero, Matrix.trace_zero, h1mp, hDRm0] at h37
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h37
  -- Bound `secondDirDeriv f_op W_mat Wdot_mat` via `lemma_5_1_convex` and `∑ f'_i h(A e_i, A e_i)` via `remark_2_10`.
  let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
  let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
  let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
  let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
  let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hWA := fl.WMat_mul_AMat_eq_transpose hcsc hp e κ horth heig
  have hA_selfadj : (1 * (1 * Matrix.diagonal κ * 1)) * A_mat =
      A_matᵀ * (1 * (1 * Matrix.diagonal κ * 1)) := by
    simp only [Matrix.one_mul, Matrix.mul_one]; exact hWA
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
  have h51 := fl.F.lemma_5_1_convex hconv hκ_pos hκ_pos (fl.hF_pos κ hκ_pos)
    (g := 1) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1) (by simp)
    hA_selfadj (K_N * fv) fl.hp_ne hc_pos
  simp only [Matrix.one_mul, Matrix.mul_one] at h51
  rw [← hΛ_eq, hf_val] at h51
  have h210 := fl.sum_fDeriv_hAA_ge_remark_2_10 hp e κ hκ_pos horth heig
  dsimp only at h210
  have hu_dec := fl.u_eq_logφ_add_fderiv hp e κ hκ_pos heig
  dsimp only at hu_dec
  rw [hlφ'0, zero_mul, zero_add] at hu_dec
  have hfd_Wdot : fderiv ℝ f_op W_mat Wdot_mat = fv * uv := by
    calc fderiv ℝ f_op W_mat Wdot_mat = fv * (fv⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) := by
          field_simp [hf_ne]
      _ = fv * uv := by rw [← hu_dec]
  have hfd_Λ : fderiv ℝ f_op W_mat Λ_mat = fv * α := by
    rw [fl.fderiv_f_op_eq_sum_diag hp κ hκ_pos Λ_mat]
    dsimp only [Λ_mat]
    rw [hΛ_eq]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Finset.mul_sum, α]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [fv, f', c]
    ring
  constructor
  · change fv⁻¹ * fderiv ℝ f_op W_mat Λ_mat = α
    rw [hfd_Λ, inv_mul_cancel_left₀ hf_ne]
  rw [hfd_Wdot] at h51
  rw [hfd_Wdot, hfd_Λ] at h210
  have h51' := mul_le_mul_of_nonneg_left h51 (inv_nonneg.mpr (le_of_lt hf_pos))
  have h210' := mul_le_mul_of_nonneg_left h210 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (le_of_lt hf_pos)))
  have hcomb_eq :
      fv⁻¹ * (((fl.p_exp - 1) / fl.p_exp) * fv⁻¹ * (fv * uv) ^ 2) +
      2 * fv⁻¹ * ((1 / fl.p_exp) * fv⁻¹ * (fv * uv - fv * α) ^ 2) =
      ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 - (4 / fl.p_exp) * α * uv + (2 / fl.p_exp) * α ^ 2 := by
    have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
    field_simp [hf_ne, hp_ne]; ring
  linarith

/-- **Lemma 5.2 (Case 2a, spaceforms with convex `F`, `p > 0`, `φ ≡ 1`, Eq. (5.6))**:
at a spatial local minimum `(y, t)` (`t ∈ (0, T)`) of `u(·, t)`, in any spaceform
`HasConstSectCurv gN K_N` (Riemannian `σ = 1` or Lorentzian `σ = -1`) with convex `F`, `p > 0`,
and `φ ≡ 1`:
`∂_t u ≥ ((p + 1) / p) u² - (4 / p) α u + (2 / p) α² + σ (1 - p) Rm(ẋ, ν, ν, ẋ) + 2 f⁻¹ ∑ f'_i Rm(e_i, ẋ, ẋ, W e_i)`,
where `α = K_N * ∑_i f'_i` (`= d_W f(Λ^♯) / f`). -/
theorem lemma_5_2_spaceform_convex_min {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    (hp_pos : 0 < fl.p_exp) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let α : ℝ := K_N * ∑ i : Fin n, f' i
    let fv := fl.f p.1 p.2
    let uv := fl.u p.1 p.2
    ((fl.p_exp + 1) / fl.p_exp) * uv ^ 2 - (4 / fl.p_exp) * α * uv + (2 / fl.p_exp) * α ^ 2 +
      fl.σ * (1 - fl.p_exp) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fv⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) ≤
      deriv (fl.u p.1) p.2 := by
  exact le_trans (fl.lemma_5_2_eq_5_6_spaceform hcsc hp_pos hφ_one hconv hp e κ hκ_pos horth heig).2
    (fl.parabolicOperator_u_le_deriv_at_localMin hp hmin e κ hκ_pos horth heig)

/-- The Einstein case of (5.6), including the nonnegative curvature term. -/
theorem lemma_5_2_eq_5_6_mcf_einstein {R_scal c₀ : ℝ}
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
    fl.lambdaRatio hp e κ = β ∧ 0 ≤ B ∧ 2 * (fl.u p.1 p.2 - β) ^ 2 + B ≤ fl.parabolicOperator hp e κ fl.u := by
  intro β c f' B
  have hw := fl.toSpeedData.weighted_evolution heinst hσ hF hp1 hφ_one hp hψ_at e κ hκ_pos horth heig
  have hz : fl.toSpeedData.weightCurvature hp = 0 := fl.hRm_grad_weight p hp
  dsimp only at hw
  rw [hz, zero_div, add_zero] at hw
  exact hw

/-- **Lemma 5.2 (Case 2b, MCF `F = meanCurvatureOp n`, `p = 1`, `φ ≡ 1`, `ψ(p.1) = c₀`)**
in an arbitrary locally symmetric Riemannian Einstein manifold of nonnegative sectional curvature
and scalar curvature `R_scal`:
at any spatial local minimum `(y, t)` of `u(·, t)`,
`∂_t u ≥ 2 u² - 4 β u + 2 β² = 2 (u - β)²`, where **`β = c₀ * R_scal / (n + 1)`**. -/
theorem lemma_5_2_mcf_einstein_min_at {R_scal c₀ : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hψ_at : fl.ψ p.1 = c₀)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1) :
    let β : ℝ := c₀ * R_scal / (n + 1 : ℝ)
    2 * (fl.u p.1 p.2 - β) ^ 2 ≤ deriv (fl.u p.1) p.2 := by
  obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn hp
  obtain ⟨_, hB, h⟩ := fl.lemma_5_2_eq_5_6_mcf_einstein heinst hσ hF hp1 hφ_one hp hψ_at e κ hκ_pos horth heig
  exact le_trans (le_trans (le_add_of_nonneg_right hB) h)
    (fl.parabolicOperator_u_le_deriv_at_localMin hp hmin e κ hκ_pos horth heig)

/-- Lemma 5.2 for mean curvature flow with a constant weight. -/
theorem lemma_5_2_mcf_einstein_min {R_scal c₀ : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1) (hψ_const : fl.ψ = fun _ => c₀)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1) :
    let β : ℝ := c₀ * R_scal / (n + 1 : ℝ)
    2 * (fl.u p.1 p.2 - β) ^ 2 ≤ deriv (fl.u p.1) p.2 := by
  exact fl.lemma_5_2_mcf_einstein_min_at heinst hσ hF hp1 hφ_one hp
    (congrFun hψ_const p.1) hmin

/-! ### The estimate for the Harnack quantity, (5.4) -/

/-- The terms involving the support function in (5.5). -/
def supportTerms (p : M × ℝ) : ℝ :=
  let φv := fl.φ (fl.s_fn p)
  let φ' := deriv fl.φ (fl.s_fn p)
  let φ'' := deriv (deriv fl.φ) (fl.s_fn p)
  let fv := fl.f p.1 p.2
  φv⁻¹ ^ 2 * (φ'' * φv + ((1 - fl.p_exp) / fl.p_exp) * φ' ^ 2) * fv ^ 2 +
    (2 / fl.p_exp) * (φ' / φv) * fv * fl.u p.1 p.2

/-- The ambient curvature terms in (5.6), with the causal factor `σ` from (3.12). -/
def ambientTerms (p : M × ℝ) (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) : ℝ :=
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f' := fun i : Fin n =>
    |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
  fl.σ * (1 - fl.p_exp) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
    2 * (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n, f' i *
      nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i)))

/-- The expression in (5.4), with `α = d_W f(Λ^♯) / f`. -/
def harnackReaction {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) (β : ℝ) : ℝ :=
  let u := fl.u p.1 p.2
  let t := p.2
  let α := fl.lambdaRatio hp e κ
  t * fl.supportTerms p +
    ((fl.p_exp + 1) / fl.p_exp) * (u - β) * fl.harnackQ β p.1 t -
    t * ((fl.p_exp + 1) / fl.p_exp) * (u - β) ^ 2 +
    t * ((fl.p_exp - 1) / fl.p_exp) * u ^ 2 + (2 * t / fl.p_exp) * (u - α) ^ 2 +
    t * fl.ambientTerms p e κ

omit [T2Space M] [BoundarylessManifold I M] in
private lemma harnackReaction_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) (β : ℝ)
    (hp1 : fl.p_exp + 1 ≠ 0) :
    let u := fl.u p.1 p.2
    let α := fl.lambdaRatio hp e κ
    fl.harnackReaction hp e κ β = u - β + p.2 *
      (((fl.p_exp + 1) / fl.p_exp) * u ^ 2 + fl.supportTerms p -
        (4 / fl.p_exp) * α * u + (2 / fl.p_exp) * α ^ 2 + fl.ambientTerms p e κ) := by
  dsimp only [harnackReaction, harnackQ]
  field_simp [fl.hp_ne, hp1]
  ring

omit [T2Space M] [BoundarylessManifold I M] in
private lemma harnackReaction_flat (hflat : IsFlatMetric gN)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) (β : ℝ)
    (hp1 : fl.p_exp + 1 ≠ 0) :
    let u := fl.u p.1 p.2
    fl.harnackReaction hp e κ β = u - β +
      p.2 * (((fl.p_exp + 1) / fl.p_exp) * u ^ 2 + fl.supportTerms p) := by
  have ha : fl.lambdaRatio hp e κ = 0 := by
    have hz : fl.LambdaMat hp e = 0 := by
      rw [fl.HasConstSectCurv_LambdaMat_eq hflat.hasConstSectCurv_zero hp e]; simp
    simp [lambdaRatio, hz]
  have hb : fl.ambientTerms p e κ = 0 := by
    simp [ambientTerms, show ∀ y v w s z, nondegRm gN y v w s z = 0 from hflat]
  rw [fl.harnackReaction_eq hp e κ β hp1, ha, hb]
  simp

omit [T2Space M] [BoundarylessManifold I M] in
private lemma supportTerms_one (hφ_one : fl.φ = fun _ => 1) (p : M × ℝ) :
    fl.supportTerms p = 0 := by
  have h : deriv fl.φ = fun _ => (0 : ℝ) := by funext x; rw [hφ_one, deriv_const]
  simp [supportTerms, h]


/-- The lower bound in (5.4) for flat ambient spaces. -/
theorem lemma_5_2_eq_5_4_flat (hflat : IsFlatMetric gN)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hcurv : (0 < fl.p_exp ∧ ConcaveOn ℝ (posCone n) fl.F.dualΦ) ∨
             (fl.p_exp < -1 ∧ ConvexOn ℝ (posCone n) fl.F.dualΦ))
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ) :
    fl.harnackReaction hp e κ β ≤ fl.parabolicOperator hp e κ (fl.harnackQ β) := by
  have hp1 : fl.p_exp + 1 ≠ 0 := by rcases hcurv with h | h <;> linarith [h.1]
  rw [fl.parabolicOperator_harnackQ hp, fl.harnackReaction_flat hflat hp e κ β hp1]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  dsimp only [supportTerms]
  rw [← add_assoc]
  exact fl.lemma_5_2_eq_5_5_flat hflat hsdot hcurv hp e κ hκ_pos horth heig

/-- The reversed inequality in (5.4) for flat ambient spaces and `-1 < p < 0`. -/
theorem lemma_5_2_eq_5_4_flat_reversed (hflat : IsFlatMetric gN)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
      fl.φ = fun _ => 1)
    (hp_lower : -1 < fl.p_exp) (hp_neg : fl.p_exp < 0) (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ) :
    fl.parabolicOperator hp e κ (fl.harnackQ β) ≤ fl.harnackReaction hp e κ β := by
  have hp1 : fl.p_exp + 1 ≠ 0 := by linarith
  rw [fl.parabolicOperator_harnackQ hp, fl.harnackReaction_flat hflat hp e κ β hp1]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  dsimp only [supportTerms]
  rw [← add_assoc]
  exact fl.lemma_5_2_eq_5_5_flat_reversed hflat hsdot hp_neg hconc hp e κ hκ_pos horth heig

/-- The lower bound in (5.4) for a spaceform with convex speed function `F`. -/
theorem lemma_5_2_eq_5_4_spaceform {K_N : ℝ} (hcsc : HasConstSectCurv gN K_N)
    (hp_pos : 0 < fl.p_exp) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ) :
    fl.harnackReaction hp e κ β ≤ fl.parabolicOperator hp e κ (fl.harnackQ β) := by
  obtain ⟨ha, hu⟩ := fl.lemma_5_2_eq_5_6_spaceform hcsc hp_pos hφ_one hconv hp e κ hκ_pos horth heig
  rw [fl.parabolicOperator_harnackQ hp, fl.harnackReaction_eq hp e κ β (by linarith)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  rw [ha, fl.supportTerms_one hφ_one, add_zero]
  dsimp only [ambientTerms]
  rw [← add_assoc]
  exact hu

/-- The lower bound in (5.4) for weighted mean curvature flow in an Einstein manifold. -/
theorem lemma_5_2_eq_5_4_mcf_einstein {R_scal c₀ : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hψ_at : fl.ψ p.1 = c₀)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ) :
    fl.harnackReaction hp e κ β ≤ fl.parabolicOperator hp e κ (fl.harnackQ β) := by
  obtain ⟨ha, _, hu⟩ := fl.lemma_5_2_eq_5_6_mcf_einstein heinst hσ hF hp1 hφ_one hp hψ_at e κ hκ_pos horth heig
  rw [fl.parabolicOperator_harnackQ hp, fl.harnackReaction_eq hp e κ β (by linarith)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  rw [ha, fl.supportTerms_one hφ_one, add_zero]
  dsimp only [ambientTerms]
  rw [hp1] at hu ⊢
  simp only [sub_self, mul_zero, zero_mul, zero_add]
  refine le_trans (le_of_eq ?_) hu
  ring_nf

/-! ## 5. Theorem 5.3 & Theorem 1.1: Flat Spaces (Euclidean `ℝ^{n+1}`, Flat Quotients, Minkowski `ℝ^{n,1}`) -/

/-- **Theorem 5.3 / Theorem 1.1 (non-critical `p > 0` or `p < -1`)** on any flat semi-Riemannian
manifold `(N, gN)` (covering compact hypersurfaces in `ℝ^{n+1}`, flat quotients `𝕋^n` in
Remark 1.2, and co-compact / standard spacelike hypersurfaces in Minkowski space `ℝ^{n,1}`):
for all `y ∈ M` and `t ∈ (0, T)`,
`t * u(y, t) + p / (p + 1) ≥ 0`. -/
theorem theorem_5_3_flat_pos_or_lt_neg1 (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨ fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
        ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2)
    (hcurv : (0 < fl.p_exp ∧ ConcaveOn ℝ (posCone n) fl.F.dualΦ) ∨
             (fl.p_exp < -1 ∧ ConvexOn ℝ (posCone n) fl.F.dualΦ)) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, 0 ≤ t * fl.u y t + fl.p_exp / (fl.p_exp + 1) := by
  have hp1_ne : fl.p_exp + 1 ≠ 0 := by rcases hcurv with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hpp1_pos : 0 < fl.p_exp / (fl.p_exp + 1) := by
    rcases hcurv with ⟨h, _⟩ | ⟨h, _⟩
    · exact div_pos h (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  intro y_arg t_arg ht_arg
  refine nonneg_of_shifted_nonneg ht_arg.1 fun ε hε_pos hε_lt => ?_
  let T₀ : ℝ := t_arg - ε
  have hT₀ : 0 ≤ T₀ := by linarith
  let q : M → ℝ → ℝ := fun y s => s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1)
  have hmem : ∀ s ∈ Set.Icc 0 T₀, ε + s ∈ Set.Ioo 0 fl.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht_arg.2]⟩
  -- Continuity of `u`, `f`, `s_fn`, `φ`, `φ'` on compact `K × [0, T₀]` gives uniform bound `C₀` on `coeff`!
  have hu_cont : ContinuousOn (fun p : M × ℝ => fl.u p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
    intro ⟨y, s⟩ ⟨_, hs⟩
    exact ((fl.contMDiffAt_u (p := (y, ε + s)) (hmem s hs)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s))
      (g := fun q : M × ℝ => fl.u q.1 q.2)
      (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
  have hq_cont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T₀) :=
    (continuous_snd.continuousOn.mul hu_cont).add continuousOn_const
  let coeff : M × ℝ → ℝ := fun p =>
    ((fl.p_exp + 1) / fl.p_exp) * fl.u p.1 (ε + p.2) +
      (2 / fl.p_exp) * (deriv fl.φ (fl.s_fn (p.1, ε + p.2)) / fl.φ (fl.s_fn (p.1, ε + p.2))) *
        fl.f p.1 (ε + p.2)
  have hcoeff_cont : ContinuousOn coeff (K ×ˢ Set.Icc 0 T₀) := by
    have hs_c : ContinuousOn (fun p : M × ℝ => fl.s_fn (p.1, ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
      intro ⟨y, s⟩ _
      exact ((fl.hs_sm (y, ε + s)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s)) (g := fl.s_fn)
        (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
    have hf_c : ContinuousOn (fun p : M × ℝ => fl.f p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
      intro ⟨y, s⟩ _
      exact ((fl.hf_sm (y, ε + s)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s)) (g := fun q : M × ℝ => fl.f q.1 q.2)
        (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
    have hrat_c : ContinuousOn (fun p : M × ℝ =>
        deriv fl.φ (fl.s_fn (p.1, ε + p.2)) / fl.φ (fl.s_fn (p.1, ε + p.2))) (K ×ˢ Set.Icc 0 T₀) := by
      intro p hp
      have hφ := fl.hφ_sm (p.1, ε + p.2) (hmem p.2 hp.2)
      have hne := (fl.hφ_pos (p.1, ε + p.2) (hmem p.2 hp.2)).ne'
      have hrat := (weight_deriv_differentiableAt hφ).continuousAt.div hφ.continuousAt hne
      exact hrat.comp_continuousWithinAt (f := fun q : M × ℝ => fl.s_fn (q.1, ε + q.2))
        (x := p) (hs_c p hp)
    exact (continuousOn_const.mul hu_cont).add ((continuousOn_const.mul hrat_c).mul hf_c)
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_abs_bound_on_compact (hK.prod isCompact_Icc) hcoeff_cont
  have hmp := parabolic_mp_nonneg_of_fundamental_onK hK hT₀ (q := q) hq_cont
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund_u x (ε + s) (hmem s hs)
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x _ s hs => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have hcomp : DifferentiableAt ℝ (fun r => fl.u x (ε + r)) s :=
        hu_d.comp s ((differentiableAt_const ε).add differentiableAt_id)
      exact ((differentiableAt_id.mul hcomp).add (differentiableAt_const _)))
    (fun x _ => by simp only [q, zero_mul, zero_add]; exact le_of_lt hpp1_pos)
    C₀ hC₀
    (fun x hxK s hs hmin hq_neg => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hmin_u : IsLocalMin (fun y => fl.u y (ε + s)) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hle := hmin (Set.mem_univ y)
        change s * fl.u x (ε + s) + fl.p_exp / (fl.p_exp + 1) ≤
          s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1) at hle
        exact le_of_mul_le_mul_left (by linarith) hs.1
      have h52 := fl.lemma_5_2_flat_min hflat hsdot hcurv (p := (x, ε + s)) ht hmin_u
      dsimp only at h52
      -- Compute `deriv (q x) s = u + s * deriv (u x) (ε + s)`:
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun r : ℝ => ε + r) 1 s := by simpa using (hasDerivAt_id s).const_add ε
      have hshift_d := hu_d.hasDerivAt.comp s h1
      have hq_d := ((hasDerivAt_id s).fun_mul hshift_d).add_const (fl.p_exp / (fl.p_exp + 1))
      have hqd_eq : deriv (q x) s = fl.u x (ε + s) + s * deriv (fl.u x) (ε + s) := by
        have hd := hq_d.deriv
        change deriv (q x) s = _ at hd
        simpa only [one_mul, mul_one, Function.comp_apply, id_eq] using hd
      rw [hqd_eq]
      -- Multiply `h52` by `s > 0` and substitute `s * u = q x s - p / (p + 1)`!
      have hsm := mul_le_mul_of_nonneg_left h52 (le_of_lt hs.1)
      have halg : fl.u x (ε + s) + s * (
          ((fl.p_exp + 1) / fl.p_exp) * fl.u x (ε + s) ^ 2 +
          (fl.φ (fl.s_fn (x, ε + s)))⁻¹ ^ 2 *
            (deriv (deriv fl.φ) (fl.s_fn (x, ε + s)) * fl.φ (fl.s_fn (x, ε + s)) +
              ((1 - fl.p_exp) / fl.p_exp) * deriv fl.φ (fl.s_fn (x, ε + s)) ^ 2) *
            fl.f x (ε + s) ^ 2 +
          (2 / fl.p_exp) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) *
            fl.f x (ε + s) * fl.u x (ε + s)) =
        coeff (x, s) * q x s +
        s * (fl.φ (fl.s_fn (x, ε + s)))⁻¹ ^ 2 *
          (deriv (deriv fl.φ) (fl.s_fn (x, ε + s)) * fl.φ (fl.s_fn (x, ε + s)) +
            ((1 - fl.p_exp) / fl.p_exp) * deriv fl.φ (fl.s_fn (x, ε + s)) ^ 2) *
          fl.f x (ε + s) ^ 2 -
        (2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) *
          fl.f x (ε + s) := by
        dsimp only [coeff, q]
        have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
        field_simp [hp_ne, hp1_ne]; ring
      -- Both extra terms are `≥ 0`!
      have hterm1 : 0 ≤ s * (fl.φ (fl.s_fn (x, ε + s)))⁻¹ ^ 2 *
          (deriv (deriv fl.φ) (fl.s_fn (x, ε + s)) * fl.φ (fl.s_fn (x, ε + s)) +
            ((1 - fl.p_exp) / fl.p_exp) * deriv fl.φ (fl.s_fn (x, ε + s)) ^ 2) *
          fl.f x (ε + s) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs.1) (sq_nonneg _)) (hφ_cond x (ε + s) ht)) (sq_nonneg _)
      have hterm2 : 0 ≤ -((2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) *
          fl.f x (ε + s)) := by
        have hrat : deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hφ_anti x (ε + s) ht) (le_of_lt (fl.hφ_pos (x, ε + s) ht))
        rcases hcurv with ⟨hp_pos, _⟩ | ⟨hp_lt, _⟩
        · have hf_pos := fl.f_pos_of_p_pos (y := x) ht hp_pos
          have h1 : 0 < 2 / (fl.p_exp + 1) := div_pos (by norm_num) (by linarith)
          have h2 : (2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) * fl.f x (ε + s) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) hrat) (le_of_lt hf_pos)
          linarith
        · have hf_neg := fl.f_neg_of_p_neg (y := x) ht (by linarith)
          have h1 : 2 / (fl.p_exp + 1) < 0 := div_neg_of_pos_of_neg (by norm_num) (by linarith)
          have h2 : 0 ≤ (2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) :=
            mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) hrat
          have h3 : (2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) * fl.f x (ε + s) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h2 (le_of_lt hf_neg)
          linarith
      have hbd : coeff (x, s) ≤ C₀ := (abs_le.mp (hC₀_bd (x, s) ⟨hxK, ⟨le_of_lt hs.1, hs.2⟩⟩)).2
      have hcq : -C₀ * |q x s| ≤ coeff (x, s) * q x s := by
        rw [abs_of_neg hq_neg]
        nlinarith
      linarith)
  have hres := hmp y_arg T₀ ⟨hT₀, le_rfl⟩
  simpa only [q, T₀, add_sub_cancel] using hres

/-- **Theorem 5.3 / Theorem 1.1 (`-1 < p < 0`)** on any flat semi-Riemannian manifold `(N, gN)`:
for all `y ∈ M` and `t ∈ (0, T)`,
`t * u(y, t) + p / (p + 1) ≤ 0` (and multiplying by `f < 0` yields `∂_t f + (p / ((p + 1) t)) f ≥ 0`
in Eq. (1.4)!). -/
theorem theorem_5_3_flat_between_neg1_zero (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨ fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
        ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2 ≤ 0)
    (hp_gt : -1 < fl.p_exp) (hp_lt : fl.p_exp < 0)
    (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, t * fl.u y t + fl.p_exp / (fl.p_exp + 1) ≤ 0 := by
  have hp1_pos : 0 < fl.p_exp + 1 := by linarith
  have hp1_ne : fl.p_exp + 1 ≠ 0 := ne_of_gt hp1_pos
  have hpp1_neg : fl.p_exp / (fl.p_exp + 1) < 0 := div_neg_of_neg_of_pos hp_lt hp1_pos
  intro y_arg t_arg ht_arg
  refine nonpos_of_shifted_nonpos ht_arg.1 fun ε hε_pos hε_lt => ?_
  let T₀ : ℝ := t_arg - ε
  have hT₀ : 0 ≤ T₀ := by linarith
  let q : M → ℝ → ℝ := fun y s => s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1)
  have hmem : ∀ s ∈ Set.Icc 0 T₀, ε + s ∈ Set.Ioo 0 fl.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht_arg.2]⟩
  have hu_cont : ContinuousOn (fun p : M × ℝ => fl.u p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
    intro ⟨y, s⟩ ⟨_, hs⟩
    exact ((fl.contMDiffAt_u (p := (y, ε + s)) (hmem s hs)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s))
      (g := fun q : M × ℝ => fl.u q.1 q.2)
      (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
  have hq_cont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T₀) :=
    (continuous_snd.continuousOn.mul hu_cont).add continuousOn_const
  let coeff : M × ℝ → ℝ := fun p =>
    ((fl.p_exp + 1) / fl.p_exp) * fl.u p.1 (ε + p.2) +
      (2 / fl.p_exp) * (deriv fl.φ (fl.s_fn (p.1, ε + p.2)) / fl.φ (fl.s_fn (p.1, ε + p.2))) *
        fl.f p.1 (ε + p.2)
  have hcoeff_cont : ContinuousOn coeff (K ×ˢ Set.Icc 0 T₀) := by
    have hs_c : ContinuousOn (fun p : M × ℝ => fl.s_fn (p.1, ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
      intro ⟨y, s⟩ _
      exact ((fl.hs_sm (y, ε + s)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s)) (g := fl.s_fn)
        (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
    have hf_c : ContinuousOn (fun p : M × ℝ => fl.f p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
      intro ⟨y, s⟩ _
      exact ((fl.hf_sm (y, ε + s)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s)) (g := fun q : M × ℝ => fl.f q.1 q.2)
        (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
    have hrat_c : ContinuousOn (fun p : M × ℝ =>
        deriv fl.φ (fl.s_fn (p.1, ε + p.2)) / fl.φ (fl.s_fn (p.1, ε + p.2))) (K ×ˢ Set.Icc 0 T₀) := by
      intro p hp
      have hφ := fl.hφ_sm (p.1, ε + p.2) (hmem p.2 hp.2)
      have hne := (fl.hφ_pos (p.1, ε + p.2) (hmem p.2 hp.2)).ne'
      have hrat := (weight_deriv_differentiableAt hφ).continuousAt.div hφ.continuousAt hne
      exact hrat.comp_continuousWithinAt (f := fun q : M × ℝ => fl.s_fn (q.1, ε + q.2))
        (x := p) (hs_c p hp)
    exact (continuousOn_const.mul hu_cont).add ((continuousOn_const.mul hrat_c).mul hf_c)
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_abs_bound_on_compact (hK.prod isCompact_Icc) hcoeff_cont
  have hmp := parabolic_mp_nonpos_of_fundamental_onK hK hT₀ (q := q) hq_cont
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund_u x (ε + s) (hmem s hs)
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x _ s hs => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have hcomp : DifferentiableAt ℝ (fun r => fl.u x (ε + r)) s :=
        hu_d.comp s ((differentiableAt_const ε).add differentiableAt_id)
      exact ((differentiableAt_id.mul hcomp).add (differentiableAt_const _)))
    (fun x _ => by simp only [q, zero_mul, zero_add]; exact le_of_lt hpp1_neg)
    C₀ hC₀
    (fun x hxK s hs hmax hq_pos => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hmax_u : IsLocalMax (fun y => fl.u y (ε + s)) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hle := hmax (Set.mem_univ y)
        change s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1) ≤
          s * fl.u x (ε + s) + fl.p_exp / (fl.p_exp + 1) at hle
        exact le_of_mul_le_mul_left (by linarith) hs.1
      have h52 := fl.lemma_5_2_flat_max hflat hsdot hp_lt hconc (p := (x, ε + s)) ht hmax_u
      dsimp only at h52
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun r : ℝ => ε + r) 1 s := by simpa using (hasDerivAt_id s).const_add ε
      have hshift_d := hu_d.hasDerivAt.comp s h1
      have hq_d := ((hasDerivAt_id s).fun_mul hshift_d).add_const (fl.p_exp / (fl.p_exp + 1))
      have hqd_eq : deriv (q x) s = fl.u x (ε + s) + s * deriv (fl.u x) (ε + s) := by
        have hd := hq_d.deriv
        change deriv (q x) s = _ at hd
        simpa only [one_mul, mul_one, Function.comp_apply, id_eq] using hd
      rw [hqd_eq]
      have hsm := mul_le_mul_of_nonneg_left h52 (le_of_lt hs.1)
      have halg : fl.u x (ε + s) + s * (
          ((fl.p_exp + 1) / fl.p_exp) * fl.u x (ε + s) ^ 2 +
          (fl.φ (fl.s_fn (x, ε + s)))⁻¹ ^ 2 *
            (deriv (deriv fl.φ) (fl.s_fn (x, ε + s)) * fl.φ (fl.s_fn (x, ε + s)) +
              ((1 - fl.p_exp) / fl.p_exp) * deriv fl.φ (fl.s_fn (x, ε + s)) ^ 2) *
            fl.f x (ε + s) ^ 2 +
          (2 / fl.p_exp) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) *
            fl.f x (ε + s) * fl.u x (ε + s)) =
        coeff (x, s) * q x s +
        s * (fl.φ (fl.s_fn (x, ε + s)))⁻¹ ^ 2 *
          (deriv (deriv fl.φ) (fl.s_fn (x, ε + s)) * fl.φ (fl.s_fn (x, ε + s)) +
            ((1 - fl.p_exp) / fl.p_exp) * deriv fl.φ (fl.s_fn (x, ε + s)) ^ 2) *
          fl.f x (ε + s) ^ 2 -
        (2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) *
          fl.f x (ε + s) := by
        dsimp only [coeff, q]
        have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
        field_simp [hp_ne, hp1_ne]; ring
      have hterm1 : s * (fl.φ (fl.s_fn (x, ε + s)))⁻¹ ^ 2 *
          (deriv (deriv fl.φ) (fl.s_fn (x, ε + s)) * fl.φ (fl.s_fn (x, ε + s)) +
            ((1 - fl.p_exp) / fl.p_exp) * deriv fl.φ (fl.s_fn (x, ε + s)) ^ 2) *
          fl.f x (ε + s) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hs.1) (sq_nonneg _)) (hφ_cond x (ε + s) ht))
          (sq_nonneg _)
      have hterm2 : -((2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) *
          fl.f x (ε + s)) ≤ 0 := by
        have hrat : deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hφ_anti x (ε + s) ht) (le_of_lt (fl.hφ_pos (x, ε + s) ht))
        have hf_neg := fl.f_neg_of_p_neg (y := x) ht hp_lt
        have h1 : 0 < 2 / (fl.p_exp + 1) := div_pos (by norm_num) hp1_pos
        have h2 : 0 ≤ (2 / (fl.p_exp + 1)) * (deriv fl.φ (fl.s_fn (x, ε + s)) / fl.φ (fl.s_fn (x, ε + s))) * fl.f x (ε + s) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) hrat) (le_of_lt hf_neg)
        linarith
      have hbd : coeff (x, s) ≤ C₀ := (abs_le.mp (hC₀_bd (x, s) ⟨hxK, ⟨le_of_lt hs.1, hs.2⟩⟩)).2
      have hcq : coeff (x, s) * q x s ≤ C₀ * |q x s| := by
        rw [abs_of_pos hq_pos]
        nlinarith
      linarith)
  have hres := hmp y_arg T₀ ⟨hT₀, le_rfl⟩
  simpa only [q, T₀, add_sub_cancel] using hres

/-- **Theorem 1.1 (speed form Eq. (1.4))**:
- for `p > -1` (`p ≠ 0`) with `F` inverse concave:
  `∂_t f + (p / ((p + 1) t)) f ≥ 0` (in normal-static parametrization, where `∂_t f = ∂_t f̃ - h̃(grad_{h̃} f̃, grad_{h̃} f̃)`!);
- for `p < -1` with `F` inverse convex:
  `∂_t f + (p / ((p + 1) t)) f ≤ 0`! -/
theorem theorem_1_1_speed_form_gt_neg1 (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨ fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ realSgn (fl.p_exp * (fl.p_exp + 1)) *
        (deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
          ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2))
    (hp_gt : -1 < fl.p_exp) (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (fl.f y) t + (fl.p_exp / ((fl.p_exp + 1) * t)) * fl.f y t := by
  intro y t ht
  have hf_ne : fl.f y t ≠ 0 := fl.hf_ne y t ht
  have ht_pos : 0 < t := ht.1
  have hdtf : deriv (fl.f y) t = fl.u y t * fl.f y t := by
    change deriv (fl.f y) t = (deriv (fl.f y) t / fl.f y t) * fl.f y t
    field_simp [hf_ne]
  rcases lt_or_gt_of_ne fl.hp_ne with hp_lt | hp_pos
  · -- `-1 < p < 0`: `f < 0`, `t * u + p / (p + 1) ≤ 0`, so `(t * u + p / (p + 1)) * f ≥ 0`!
    have hcond : ∀ y' : M, ∀ t' ∈ Set.Ioo 0 fl.T,
        deriv (deriv fl.φ) (fl.s_fn (y', t')) * fl.φ (fl.s_fn (y', t')) +
          ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y', t'))) ^ 2 ≤ 0 := fun y' t' ht' => by
      have h := hφ_cond y' t' ht'
      have hneg : fl.p_exp * (fl.p_exp + 1) < 0 := mul_neg_of_neg_of_pos hp_lt (by linarith)
      rw [realSgn_neg_of_neg hneg] at h
      linarith
    have h53 := fl.theorem_5_3_flat_between_neg1_zero hflat hK hfund_u hsdot hφ_anti hcond hp_gt hp_lt hconc y t ht
    have hf_neg := fl.f_neg_of_p_neg (y := y) ht hp_lt
    have hmul : 0 ≤ (t * fl.u y t + fl.p_exp / (fl.p_exp + 1)) * fl.f y t :=
      mul_nonneg_of_nonpos_of_nonpos h53 (le_of_lt hf_neg)
    have hdiv := div_nonneg hmul (le_of_lt ht_pos)
    refine le_trans hdiv (le_of_eq ?_)
    rw [hdtf]; have hp1_ne : fl.p_exp + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt ht_pos, hp1_ne]
  · -- `p > 0`: `f > 0`, `t * u + p / (p + 1) ≥ 0`, so `(t * u + p / (p + 1)) * f ≥ 0`!
    have hcond : ∀ y' : M, ∀ t' ∈ Set.Ioo 0 fl.T,
        0 ≤ deriv (deriv fl.φ) (fl.s_fn (y', t')) * fl.φ (fl.s_fn (y', t')) +
          ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y', t'))) ^ 2 := fun y' t' ht' => by
      have h := hφ_cond y' t' ht'
      have hpos : 0 < fl.p_exp * (fl.p_exp + 1) := mul_pos hp_pos (by linarith)
      rw [realSgn_pos_of_pos hpos, one_mul] at h
      exact h
    have h53 := fl.theorem_5_3_flat_pos_or_lt_neg1 hflat hK hfund_u hsdot hφ_anti hcond (Or.inl ⟨hp_pos, hconc⟩) y t ht
    have hf_pos := fl.f_pos_of_p_pos (y := y) ht hp_pos
    have hmul : 0 ≤ (t * fl.u y t + fl.p_exp / (fl.p_exp + 1)) * fl.f y t :=
      mul_nonneg h53 (le_of_lt hf_pos)
    have hdiv := div_nonneg hmul (le_of_lt ht_pos)
    refine le_trans hdiv (le_of_eq ?_)
    rw [hdtf]; have hp1_ne : fl.p_exp + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt ht_pos, hp1_ne]

theorem theorem_1_1_speed_form_lt_neg1 (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hsdot : (∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨ fl.φ = fun _ => 1)
    (hφ_anti : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
        ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2)
    (hp_lt : fl.p_exp < -1) (hconv : ConvexOn ℝ (posCone n) fl.F.dualΦ) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      deriv (fl.f y) t + (fl.p_exp / ((fl.p_exp + 1) * t)) * fl.f y t ≤ 0 := by
  intro y t ht
  have hf_ne : fl.f y t ≠ 0 := fl.hf_ne y t ht
  have ht_pos : 0 < t := ht.1
  have hdtf : deriv (fl.f y) t = fl.u y t * fl.f y t := by
    change deriv (fl.f y) t = (deriv (fl.f y) t / fl.f y t) * fl.f y t
    field_simp [hf_ne]
  have h53 := fl.theorem_5_3_flat_pos_or_lt_neg1 hflat hK hfund_u hsdot hφ_anti hφ_cond (Or.inr ⟨hp_lt, hconv⟩) y t ht
  have hf_neg := fl.f_neg_of_p_neg (y := y) ht (by linarith)
  have hmul : (t * fl.u y t + fl.p_exp / (fl.p_exp + 1)) * fl.f y t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h53 (le_of_lt hf_neg)
  have hdiv := div_nonpos_of_nonpos_of_nonneg hmul (le_of_lt ht_pos)
  refine le_trans (le_of_eq ?_) hdiv
  rw [hdtf]; have hp1_ne : fl.p_exp + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt ht_pos, hp1_ne]

/-- **Theorem 5.3 / Theorem 1.1 (critical case `p = -1, φ ≡ 1`, mathematically corrected sign)**:
when `F` is inverse concave (e.g., inverse mean curvature flow `F = H`, `f = -H⁻¹ < 0`),
`t ↦ sup_y u(y, t)` is **nonincreasing**: for all `0 < t₁ ≤ t₂ < T` and all `x ∈ M`,
`u(x, t₂) ≤ ⨆ y, u(y, t₁)`. -/
theorem theorem_5_3_flat_crit_invConcave_sup_anti [Nonempty M] (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconc : ConcaveOn ℝ (posCone n) fl.F.dualΦ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < fl.T) :
    ∀ x : M, fl.u x t₂ ≤ ⨆ y : M, fl.u y t₁ := by
  have hsub : ∀ t ∈ Set.Icc t₁ t₂, t ∈ Set.Ioo 0 fl.T := fun t ht =>
    ⟨lt_of_lt_of_le ht₁ ht.1, lt_of_le_of_lt ht.2 ht₂⟩
  exact parabolic_mp_sup_anti_of_fundamental hK ht₁₂ (u := fl.u)
    (fun p hp => (fl.contMDiffAt_u (hsub p.2 hp.2)).continuousAt.continuousWithinAt)
    (fun x t ht => hfund_u x t (hsub t ht))
    (fun x t ht => (contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) t
        (fl.contMDiffAt_u (p := (x, t)) (hsub t ⟨le_of_lt ht.1, ht.2⟩))
        ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp))
    (fun x t ht hmax => fl.lemma_5_2_flat_crit_invConcave_max hflat hp_neg1 hφ_one hconc
      (p := (x, t)) (hsub t ⟨le_of_lt ht.1, ht.2⟩) (hmax.isLocalMax Filter.univ_mem))

/-- **Theorem 5.3 / Theorem 1.1 (critical case `p = -1, φ ≡ 1`, mathematically corrected sign)**:
when `F` is inverse convex, `t ↦ inf_y u(y, t)` is **nondecreasing**: for all `0 < t₁ ≤ t₂ < T`
and all `x ∈ M`, `(⨅ y, u(y, t₁)) ≤ u(x, t₂)`. -/
theorem theorem_5_3_flat_crit_invConvex_inf_mono [Nonempty M] (hflat : IsFlatMetric gN)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hp_neg1 : fl.p_exp = -1) (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.dualΦ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < fl.T) :
    ∀ x : M, (⨅ y : M, fl.u y t₁) ≤ fl.u x t₂ := by
  have hsub : ∀ t ∈ Set.Icc t₁ t₂, t ∈ Set.Ioo 0 fl.T := fun t ht =>
    ⟨lt_of_lt_of_le ht₁ ht.1, lt_of_le_of_lt ht.2 ht₂⟩
  exact parabolic_mp_inf_mono_of_fundamental hK ht₁₂ (u := fl.u)
    (fun p hp => (fl.contMDiffAt_u (hsub p.2 hp.2)).continuousAt.continuousWithinAt)
    (fun x t ht => hfund_u x t (hsub t ht))
    (fun x t ht => (contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) t
        (fl.contMDiffAt_u (p := (x, t)) (hsub t ⟨le_of_lt ht.1, ht.2⟩))
        ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp))
    (fun x t ht hmin => fl.lemma_5_2_flat_crit_invConvex_min hflat hp_neg1 hφ_one hconv
      (p := (x, t)) (hsub t ⟨le_of_lt ht.1, ht.2⟩) (hmin.isLocalMin Filter.univ_mem))

/-! ## 6. Theorem 5.4 & Theorem 1.6: MCF in Locally Symmetric Riemannian Einstein Spaces -/

/-- At a negative minimum of `q = s (u - β) + 1/2` we have `u < β`.
Thus any constant `β ≤ ψ(x) R_scal / (n+1)` on the compact set suffices in
the proof of Theorem 5.4, even when the weight depends on the normal. -/
theorem theorem_5_4_mcf_einstein_of_bonus_le {R_scal β : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hβ : ∀ x ∈ K, β ≤ fl.ψ x * R_scal / (n + 1 : ℝ)) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ t * (fl.u y t - β) + 1 / 2 := by
  intro y_arg t_arg ht_arg
  refine nonneg_of_shifted_nonneg ht_arg.1 fun ε hε_pos hε_lt => ?_
  let T₀ : ℝ := t_arg - ε
  have hT₀ : 0 ≤ T₀ := by linarith
  let q : M → ℝ → ℝ := fun y s => s * (fl.u y (ε + s) - β) + 1 / 2
  have hmem : ∀ s ∈ Set.Icc 0 T₀, ε + s ∈ Set.Ioo 0 fl.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht_arg.2]⟩
  have hu_cont : ContinuousOn (fun p : M × ℝ => fl.u p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
    intro ⟨y, s⟩ ⟨_, hs⟩
    exact ((fl.contMDiffAt_u (p := (y, ε + s)) (hmem s hs)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s))
      (g := fun q : M × ℝ => fl.u q.1 q.2)
      (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
  have hq_cont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T₀) :=
    (continuous_snd.continuousOn.mul (hu_cont.sub continuousOn_const)).add continuousOn_const
  let coeff : M × ℝ → ℝ := fun p => 2 * (fl.u p.1 (ε + p.2) - β)
  have hcoeff_cont : ContinuousOn coeff (K ×ˢ Set.Icc 0 T₀) :=
    continuousOn_const.mul (hu_cont.sub continuousOn_const)
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_abs_bound_on_compact (hK.prod isCompact_Icc) hcoeff_cont
  have hmp := parabolic_mp_nonneg_of_fundamental_onK hK hT₀ (q := q) hq_cont
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund_u x (ε + s) (hmem s hs)
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x _ s hs => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have hcomp : DifferentiableAt ℝ (fun r => fl.u x (ε + r) - β) s :=
        (hu_d.comp s ((differentiableAt_const ε).add differentiableAt_id)).sub (differentiableAt_const β)
      exact (differentiableAt_id.mul hcomp).add (differentiableAt_const _))
    (fun x _ => by norm_num [q])
    C₀ hC₀
    (fun x hxK s hs hmin hq_neg => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hmin_u : IsLocalMin (fun y => fl.u y (ε + s)) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hle := hmin (Set.mem_univ y)
        change s * (fl.u x (ε + s) - β) + 1 / 2 ≤ s * (fl.u y (ε + s) - β) + 1 / 2 at hle
        have hsub : fl.u x (ε + s) - β ≤ fl.u y (ε + s) - β :=
          le_of_mul_le_mul_left (by linarith : s * (fl.u x (ε + s) - β) ≤ s * (fl.u y (ε + s) - β)) hs.1
        linarith
      have h52_at := fl.lemma_5_2_mcf_einstein_min_at heinst hσ hF hp1 hφ_one
        (p := (x, ε + s)) ht (c₀ := fl.ψ x) rfl hmin_u
      dsimp only at h52_at
      have h52 : 2 * (fl.u x (ε + s) - β) ^ 2 ≤ deriv (fl.u x) (ε + s) := by
        have hle : fl.u x (ε + s) ≤ β := by
          by_contra! h
          have hpos := mul_pos hs.1 (sub_pos.mpr h)
          dsimp only [q] at hq_neg
          linarith only [hq_neg, hpos]
        refine le_trans ?_ h52_at
        have h₁ := sub_nonneg.mpr hle
        have h₂ := sub_le_sub_left (hβ x hxK) (fl.u x (ε + s))
        nlinarith only [h₁, h₂]
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun r : ℝ => ε + r) 1 s := by simpa using (hasDerivAt_id s).const_add ε
      have hshift_d := (hu_d.hasDerivAt.comp s h1).sub_const β
      have hq_d := ((hasDerivAt_id s).fun_mul hshift_d).add_const (1 / 2 : ℝ)
      have hqd_eq : deriv (q x) s = (fl.u x (ε + s) - β) + s * deriv (fl.u x) (ε + s) := by
        have hd := hq_d.deriv
        change deriv (q x) s = _ at hd
        simpa only [one_mul, mul_one, Function.comp_apply, id_eq] using hd
      rw [hqd_eq]
      have hsm := mul_le_mul_of_nonneg_left h52 (le_of_lt hs.1)
      have halg : (fl.u x (ε + s) - β) + s * (2 * (fl.u x (ε + s) - β) ^ 2) =
          coeff (x, s) * q x s := by
        dsimp only [coeff, q]; ring
      have hbd : coeff (x, s) ≤ C₀ := (abs_le.mp (hC₀_bd (x, s) ⟨hxK, ⟨le_of_lt hs.1, hs.2⟩⟩)).2
      have hcq : -C₀ * |q x s| ≤ coeff (x, s) * q x s := by
        rw [abs_of_neg hq_neg]; nlinarith
      linarith)
  have hres := hmp y_arg T₀ ⟨hT₀, le_rfl⟩
  simpa only [q, T₀, add_sub_cancel] using hres

/-- **Theorem 5.4 (corrected constant-weight version)**:
In any locally symmetric Riemannian Einstein manifold `(N, gN)` of nonnegative sectional curvature
and scalar curvature `R_scal`, along any strictly convex compact (or co-compact) solution to the
weighted mean curvature flow `f = c₀ H` (`c₀ > 0` constant, `φ ≡ 1`), for all `y ∈ M, t ∈ (0, T)`:
`t * (u(y, t) - c₀ * R_scal / (n + 1)) + 1 / 2 ≥ 0`. -/
theorem theorem_5_4_mcf_einstein {R_scal c₀ : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1) (hψ_const : fl.ψ = fun _ => c₀) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ t * (fl.u y t - c₀ * R_scal / (n + 1 : ℝ)) + 1 / 2 := by
  apply fl.theorem_5_4_mcf_einstein_of_bonus_le heinst hK hfund_u hσ hF hp1 hφ_one
  intro x _
  rw [hψ_const]

/-- For a compact hypersurface the minimum of the weighted Einstein constant gives
a uniform bonus in Theorem 5.4. -/
theorem theorem_5_4_mcf_einstein_anisotropic [CompactSpace M] {R_scal : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ t * (fl.u y t - ⨅ z : M, fl.ψ z * R_scal / (n + 1 : ℝ)) + 1 / 2 := by
  apply fl.theorem_5_4_mcf_einstein_of_bonus_le heinst isCompact_univ
    (fun x _ _ => ⟨x, Set.mem_univ x, rfl⟩) hσ hF hp1 hφ_one
  intro x _
  have hc : Continuous (fun z : M => fl.ψ z * R_scal / (n + 1 : ℝ)) :=
    (fl.hψ_sm.continuous.mul continuous_const).div_const _
  exact ciInf_le (isCompact_range hc).bddBelow x

/-- **Theorem 1.6**: Compact strictly convex mean curvature flow (`f = H`, i.e., `φ ≡ 1, ψ ≡ 1, p = 1`)
in a locally symmetric Riemannian Einstein manifold of nonnegative sectional curvature and scalar
curvature `R_scal` satisfies `∂_t H - (R_scal / (n + 1)) H + (1 / (2 t)) H ≥ 0` (in normal-static
parametrization, i.e., `∂_t H̃ - h̃(grad_{h̃} H̃, grad_{h̃} H̃) - (R_scal / (n + 1)) H̃ + (1 / (2 t)) H̃ ≥ 0`). -/
theorem theorem_1_6_mcf_einstein [CompactSpace M] {R_scal : ℝ}
    (heinst : IsRiemannianLocallySymmetricEinsteinNonneg gN R_scal n)
    (hσ : fl.σ = 1) (hF : fl.F = meanCurvatureOp n) (hp1 : fl.p_exp = 1)
    (hφ_one : fl.φ = fun _ => 1) (hψ_one : fl.ψ = fun _ => 1) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (fl.f y) t - (R_scal / (n + 1 : ℝ)) * fl.f y t + (1 / (2 * t)) * fl.f y t := by
  intro y t ht
  have h54 := fl.theorem_5_4_mcf_einstein heinst isCompact_univ
    (fun x _ _ => ⟨x, Set.mem_univ x, rfl⟩) hσ hF hp1 hφ_one hψ_one y t ht
  rw [one_mul] at h54
  have hf_pos : 0 < fl.f y t := fl.f_pos_of_p_pos (y := y) ht (by linarith)
  have hf_ne : fl.f y t ≠ 0 := ne_of_gt hf_pos
  have ht_pos : 0 < t := ht.1
  have hdtf : deriv (fl.f y) t = fl.u y t * fl.f y t := by
    change deriv (fl.f y) t = (deriv (fl.f y) t / fl.f y t) * fl.f y t
    field_simp [hf_ne]
  have hmul : 0 ≤ (t * (fl.u y t - R_scal / (n + 1 : ℝ)) + 1 / 2) * fl.f y t :=
    mul_nonneg h54 (le_of_lt hf_pos)
  have hdiv := div_nonneg hmul (le_of_lt ht_pos)
  refine le_trans hdiv (le_of_eq ?_)
  rw [hdtf]; field_simp [ne_of_gt ht_pos]

/-! ## 7. Theorem 5.5 & Theorem 1.7 (i): Riemannian Spaceforms (`σ = 1, K_N = 1`) -/

/-- **Theorem 5.5 / Theorem 1.7 (i)**:
In a Riemannian spaceform of constant sectional curvature `K_N = 1` (`σ = 1`), along any strictly
convex compact (or co-compact) solution with convex `F`, `0 < p ≤ 1`, and `φ ≡ 1`:
`t * u(y, t) + p / (p + 1) ≥ 0` (and in speed form, `∂_t f + (p / ((p + 1) t)) f ≥ 0`). -/
theorem theorem_5_5_riem_spaceform (hcsc : HasConstSectCurv gN 1)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hσ : fl.σ = 1) (hp_pos : 0 < fl.p_exp) (hp_le1 : fl.p_exp ≤ 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, 0 ≤ t * fl.u y t + fl.p_exp / (fl.p_exp + 1) := by
  have hp1_pos : 0 < fl.p_exp + 1 := by linarith
  have hp1_ne : fl.p_exp + 1 ≠ 0 := ne_of_gt hp1_pos
  have hpp1_pos : 0 < fl.p_exp / (fl.p_exp + 1) := div_pos hp_pos hp1_pos
  intro y_arg t_arg ht_arg
  refine nonneg_of_shifted_nonneg ht_arg.1 fun ε hε_pos hε_lt => ?_
  let T₀ : ℝ := t_arg - ε
  have hT₀ : 0 ≤ T₀ := by linarith
  let q : M → ℝ → ℝ := fun y s => s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1)
  have hmem : ∀ s ∈ Set.Icc 0 T₀, ε + s ∈ Set.Ioo 0 fl.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht_arg.2]⟩
  have hu_cont : ContinuousOn (fun p : M × ℝ => fl.u p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
    intro ⟨y, s⟩ ⟨_, hs⟩
    exact ((fl.contMDiffAt_u (p := (y, ε + s)) (hmem s hs)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s))
      (g := fun q : M × ℝ => fl.u q.1 q.2)
      (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
  have hq_cont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T₀) :=
    (continuous_snd.continuousOn.mul hu_cont).add continuousOn_const
  let coeff : M × ℝ → ℝ := fun p => ((fl.p_exp + 1) / fl.p_exp) * fl.u p.1 (ε + p.2)
  have hcoeff_cont : ContinuousOn coeff (K ×ˢ Set.Icc 0 T₀) := continuousOn_const.mul hu_cont
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_abs_bound_on_compact (hK.prod isCompact_Icc) hcoeff_cont
  have hmp := parabolic_mp_nonneg_of_fundamental_onK hK hT₀ (q := q) hq_cont
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund_u x (ε + s) (hmem s hs)
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x _ s hs => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have hcomp : DifferentiableAt ℝ (fun r => fl.u x (ε + r)) s :=
        hu_d.comp s ((differentiableAt_const ε).add differentiableAt_id)
      exact (differentiableAt_id.mul hcomp).add (differentiableAt_const _))
    (fun x _ => by simp only [q, zero_mul, zero_add]; exact le_of_lt hpp1_pos)
    C₀ hC₀
    (fun x hxK s hs hmin hq_neg => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hmin_u : IsLocalMin (fun y => fl.u y (ε + s)) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hle := hmin (Set.mem_univ y)
        change s * fl.u x (ε + s) + fl.p_exp / (fl.p_exp + 1) ≤
          s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1) at hle
        exact le_of_mul_le_mul_left (by linarith) hs.1
      obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn (p := (x, ε + s)) ht
      have h52 := fl.lemma_5_2_spaceform_convex_min hcsc hp_pos hφ_one hconv (p := (x, ε + s)) ht hmin_u
        e κ hκ_pos horth heig
      dsimp only at h52
      let c : ℝ := fl.φ (fl.s_fn (x, ε + s)) * fl.ψ x
      let f' : Fin n → ℝ := fun i =>
        |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
      let α : ℝ := 1 * ∑ i : Fin n, f' i
      have hf'_pos : ∀ i : Fin n, 0 < f' i := fun i =>
        mul_pos (mul_pos (mul_pos (abs_pos.mpr fl.hp_ne) (mul_pos (fl.hφ_pos (x, ε + s) ht) (fl.hψ_pos x)))
          (Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) _)) (fl.hF_mono κ hκ_pos i)
      have hα_nn : 0 ≤ α := by
        dsimp only [α]; rw [one_mul]
        exact Finset.sum_nonneg fun i _ => le_of_lt (hf'_pos i)
      have hf_pos : 0 < fl.f x (ε + s) := fl.f_pos_of_p_pos (y := x) ht hp_pos
      -- Curvature term 1: `σ * (1 - p) * Rm(ẋ, ν, ν, ẋ) = (1 - p) * g_t(V, V) ≥ 0`!
      have hV_sq : fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) =
          ∑ k : Fin n, (fl.gMetric (ε + s) ht x (e k) (fl.V_field x (ε + s))) ^ 2 :=
        fl.g_norm_sq_ge_coord_sq ht e horth _
      have hV_nn : 0 ≤ fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) := by
        rw [hV_sq]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
      have hcurv1 : 0 ≤ fl.σ * (1 - fl.p_exp) *
          nondegRm gN (fl.x (x, ε + s)) (fl.xdot (x, ε + s)) (fl.ν (x, ε + s)) (fl.ν (x, ε + s))
            (fl.xdot (x, ε + s)) := by
        have h1 := fl.HasConstSectCurv_sigma_Rm_xdot_ν hcsc (p := (x, ε + s)) ht
        rw [one_mul] at h1
        calc 0 ≤ (1 - fl.p_exp) * fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) :=
              mul_nonneg (by linarith) hV_nn
          _ = (1 - fl.p_exp) * (fl.σ * nondegRm gN (fl.x (x, ε + s)) (fl.xdot (x, ε + s))
                (fl.ν (x, ε + s)) (fl.ν (x, ε + s)) (fl.xdot (x, ε + s))) := by rw [h1]
          _ = _ := by ring
      -- Curvature term 2: `2 * f⁻¹ * ∑ f'_i Rm(e_i, ẋ, ẋ, W e_i) ≥ 0` since `σ = 1` and `g(V, V) ≥ g(e_i, V)²`!
      have hcurv2 : 0 ≤ 2 * (fl.f x (ε + s))⁻¹ * ∑ i : Fin n, f' i *
          nondegRm gN (fl.x (x, ε + s)) (fl.dx (x, ε + s) (e i)) (fl.xdot (x, ε + s))
            (fl.xdot (x, ε + s)) (fl.dx (x, ε + s) (fl.W (x, ε + s) (e i))) := by
        refine mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt hf_pos))) ?_
        refine Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hf'_pos i)) ?_
        rw [fl.HasConstSectCurv_Rm_e_xdot_W hcsc (p := (x, ε + s)) ht (by simp [horth i i]) (heig i), hσ]
        have hbessel : (fl.gMetric (ε + s) ht x (e i) (fl.V_field x (ε + s))) ^ 2 ≤
            fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) := by
          rw [hV_sq]
          exact Finset.single_le_sum (f := fun k => (fl.gMetric (ε + s) ht x (e k) (fl.V_field x (ε + s))) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hpos_in : 0 ≤ 1 * (fl.f x (ε + s)) ^ 2 +
            (fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) -
              (fl.gMetric (ε + s) ht x (e i) (fl.V_field x (ε + s))) ^ 2) := by
          nlinarith [sq_nonneg (fl.f x (ε + s))]
        exact mul_nonneg (by linarith [hκ_pos i]) hpos_in
      -- Combine with `deriv (q x) s = u + s * deriv (u x) (ε + s)`:
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun r : ℝ => ε + r) 1 s := by simpa using (hasDerivAt_id s).const_add ε
      have hshift_d := hu_d.hasDerivAt.comp s h1
      have hq_d := ((hasDerivAt_id s).fun_mul hshift_d).add_const (fl.p_exp / (fl.p_exp + 1))
      have hqd_eq : deriv (q x) s = fl.u x (ε + s) + s * deriv (fl.u x) (ε + s) := by
        have hd := hq_d.deriv
        change deriv (q x) s = _ at hd
        simpa only [one_mul, mul_one, Function.comp_apply, id_eq] using hd
      rw [hqd_eq]
      have h52' : ((fl.p_exp + 1) / fl.p_exp) * fl.u x (ε + s) ^ 2 -
          (4 / fl.p_exp) * α * fl.u x (ε + s) + (2 / fl.p_exp) * α ^ 2 ≤
          deriv (fl.u x) (ε + s) := by linarith
      have hsm := mul_le_mul_of_nonneg_left h52' (le_of_lt hs.1)
      have halg : fl.u x (ε + s) + s * (
          ((fl.p_exp + 1) / fl.p_exp) * fl.u x (ε + s) ^ 2 -
          (4 / fl.p_exp) * α * fl.u x (ε + s) + (2 / fl.p_exp) * α ^ 2) =
        coeff (x, s) * q x s + (-(4 / fl.p_exp) * α * q x s) +
        (4 / (fl.p_exp + 1)) * α + (2 / fl.p_exp) * s * α ^ 2 := by
        dsimp only [coeff, q]
        have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
        field_simp [hp_ne, hp1_ne]; ring
      -- Since `q x s < 0`, `α ≥ 0`, `p > 0`: `-(4 / p) * α * q x s ≥ 0`, `(4 / (p + 1)) * α ≥ 0`, `(2 / p) * s * α² ≥ 0`!
      have hdrop1 : 0 ≤ -(4 / fl.p_exp) * α * q x s := by
        have h1 : 0 ≤ (4 / fl.p_exp) * α := mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp_pos)) hα_nn
        nlinarith
      have hdrop2 : 0 ≤ (4 / (fl.p_exp + 1)) * α :=
        mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp1_pos)) hα_nn
      have hdrop3 : 0 ≤ (2 / fl.p_exp) * s * α ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp_pos)) (le_of_lt hs.1)) (sq_nonneg α)
      have hbd : coeff (x, s) ≤ C₀ := (abs_le.mp (hC₀_bd (x, s) ⟨hxK, ⟨le_of_lt hs.1, hs.2⟩⟩)).2
      have hcq : -C₀ * |q x s| ≤ coeff (x, s) * q x s := by
        rw [abs_of_neg hq_neg]; nlinarith
      linarith)
  have hres := hmp y_arg T₀ ⟨hT₀, le_rfl⟩
  simpa only [q, T₀, add_sub_cancel] using hres

/-- **Theorem 1.7 (i)** (speed form on compact `M` in a Riemannian spaceform of curvature `K_N = 1`):
`∂_t f + (p / ((p + 1) t)) f ≥ 0`. -/
theorem theorem_1_7_i_speed_form [CompactSpace M] (hcsc : HasConstSectCurv gN 1)
    (hσ : fl.σ = 1) (hp_pos : 0 < fl.p_exp) (hp_le1 : fl.p_exp ≤ 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (fl.f y) t + (fl.p_exp / ((fl.p_exp + 1) * t)) * fl.f y t := by
  intro y t ht
  have h55 := fl.theorem_5_5_riem_spaceform hcsc isCompact_univ
    (fun x _ _ => ⟨x, Set.mem_univ x, rfl⟩) hσ hp_pos hp_le1 hφ_one hconv y t ht
  have hf_pos := fl.f_pos_of_p_pos (y := y) ht hp_pos
  have hf_ne : fl.f y t ≠ 0 := ne_of_gt hf_pos
  have ht_pos : 0 < t := ht.1
  have hdtf : deriv (fl.f y) t = fl.u y t * fl.f y t := by
    change deriv (fl.f y) t = (deriv (fl.f y) t / fl.f y t) * fl.f y t
    field_simp [hf_ne]
  have hdiv := div_nonneg (mul_nonneg h55 (le_of_lt hf_pos)) (le_of_lt ht_pos)
  refine le_trans hdiv (le_of_eq ?_)
  rw [hdtf]; have hp1_ne : fl.p_exp + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt ht_pos, hp1_ne]

/-! ## 8. Theorem 5.7 & Theorem 1.7 (ii): Lorentzian Spaceforms (`σ = -1, K_N = 1`, de Sitter) -/

/-- **Theorem 5.7 / Theorem 1.7 (ii)**:
In a Lorentzian spaceform of constant sectional curvature `K_N = 1` (`σ = -1`, e.g., de Sitter
space `𝕊^{n,1}`), along any compact (or co-compact) spacelike solution with convex `F`,
`0 < p ≤ 1`, `φ ≡ 1`, and principal curvatures bounded by `1` (`h(v, v) ≤ g_t(v, v)` for all
tangent vectors `v`, equivalently `0 < κ_i ≤ 1`):
`t * u(y, t) + p / (p + 1) ≥ 0`. -/
theorem theorem_5_7_lorentz_spaceform (hcsc : HasConstSectCurv gN 1)
    {K : Set M} (hK : IsCompact K)
    (hfund_u : ∀ x : M, ∀ t ∈ Set.Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t)
    (hσ : fl.σ = -1) (hp_pos : 0 < fl.p_exp) (hp_le1 : fl.p_exp ≤ 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ)
    (hκ_le1 : ∀ (y : M) (t : ℝ) (ht : t ∈ Set.Ioo 0 fl.T) (v : TangentSpace I y),
      fl.h (y, t) v v ≤ fl.gMetric t ht y v v) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T, 0 ≤ t * fl.u y t + fl.p_exp / (fl.p_exp + 1) := by
  have hp1_pos : 0 < fl.p_exp + 1 := by linarith
  have hp1_ne : fl.p_exp + 1 ≠ 0 := ne_of_gt hp1_pos
  have hpp1_pos : 0 < fl.p_exp / (fl.p_exp + 1) := div_pos hp_pos hp1_pos
  intro y_arg t_arg ht_arg
  refine nonneg_of_shifted_nonneg ht_arg.1 fun ε hε_pos hε_lt => ?_
  let T₀ : ℝ := t_arg - ε
  have hT₀ : 0 ≤ T₀ := by linarith
  let q : M → ℝ → ℝ := fun y s => s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1)
  have hmem : ∀ s ∈ Set.Icc 0 T₀, ε + s ∈ Set.Ioo 0 fl.T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht_arg.2]⟩
  have hu_cont : ContinuousOn (fun p : M × ℝ => fl.u p.1 (ε + p.2)) (K ×ˢ Set.Icc 0 T₀) := by
    intro ⟨y, s⟩ ⟨_, hs⟩
    exact ((fl.contMDiffAt_u (p := (y, ε + s)) (hmem s hs)).continuousAt.comp (f := fun z : M × ℝ => (z.1, ε + z.2)) (x := (y, s))
      (g := fun q : M × ℝ => fl.u q.1 q.2)
      (continuousAt_fst.prodMk ((continuousAt_const (y := ε)).add continuousAt_snd))).continuousWithinAt
  have hq_cont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (K ×ˢ Set.Icc 0 T₀) :=
    (continuous_snd.continuousOn.mul hu_cont).add continuousOn_const
  let coeff : M × ℝ → ℝ := fun p => ((fl.p_exp + 1) / fl.p_exp) * fl.u p.1 (ε + p.2)
  have hcoeff_cont : ContinuousOn coeff (K ×ˢ Set.Icc 0 T₀) := continuousOn_const.mul hu_cont
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_abs_bound_on_compact (hK.prod isCompact_Icc) hcoeff_cont
  have hmp := parabolic_mp_nonneg_of_fundamental_onK hK hT₀ (q := q) hq_cont
    (fun x s hs => by
      obtain ⟨y, hyK, hy⟩ := hfund_u x (ε + s) (hmem s hs)
      exact ⟨y, hyK, by simp [q, hy]⟩)
    (fun x _ s hs => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have hcomp : DifferentiableAt ℝ (fun r => fl.u x (ε + r)) s :=
        hu_d.comp s ((differentiableAt_const ε).add differentiableAt_id)
      exact (differentiableAt_id.mul hcomp).add (differentiableAt_const _))
    (fun x _ => by simp only [q, zero_mul, zero_add]; exact le_of_lt hpp1_pos)
    C₀ hC₀
    (fun x hxK s hs hmin hq_neg => by
      have ht : ε + s ∈ Set.Ioo 0 fl.T := hmem s ⟨le_of_lt hs.1, hs.2⟩
      have hmin_u : IsLocalMin (fun y => fl.u y (ε + s)) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hle := hmin (Set.mem_univ y)
        change s * fl.u x (ε + s) + fl.p_exp / (fl.p_exp + 1) ≤
          s * fl.u y (ε + s) + fl.p_exp / (fl.p_exp + 1) at hle
        exact le_of_mul_le_mul_left (by linarith) hs.1
      obtain ⟨e, κ, hκ_pos, horth, heig⟩ := fl.exists_orthonormal_eigenbasis_W fl.hn (p := (x, ε + s)) ht
      have h52 := fl.lemma_5_2_spaceform_convex_min hcsc hp_pos hφ_one hconv (p := (x, ε + s)) ht hmin_u
        e κ hκ_pos horth heig
      dsimp only at h52
      let c : ℝ := fl.φ (fl.s_fn (x, ε + s)) * fl.ψ x
      let f' : Fin n → ℝ := fun i =>
        |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
      let α : ℝ := 1 * ∑ i : Fin n, f' i
      let fv : ℝ := fl.f x (ε + s)
      have hf'_pos : ∀ i : Fin n, 0 < f' i := fun i =>
        mul_pos (mul_pos (mul_pos (abs_pos.mpr fl.hp_ne) (mul_pos (fl.hφ_pos (x, ε + s) ht) (fl.hψ_pos x)))
          (Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) _)) (fl.hF_mono κ hκ_pos i)
      have hα_nn : 0 ≤ α := by
        dsimp only [α]; rw [one_mul]
        exact Finset.sum_nonneg fun i _ => le_of_lt (hf'_pos i)
      have hf_pos : 0 < fv := fl.f_pos_of_p_pos (y := x) ht hp_pos
      have hf_ne : fv ≠ 0 := ne_of_gt hf_pos
      -- Principal curvature bound `κ i ≤ 1`:
      have hκi_le1 : ∀ i : Fin n, κ i ≤ 1 := fun i => by
        have h1 := hκ_le1 x (ε + s) ht (e i)
        have hh_ii : fl.h (x, ε + s) (e i) (e i) = κ i := by
          rw [← fl.g_W_eq_h ht, heig i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth i i]
          simp
        rw [hh_ii, horth i i] at h1
        simpa using h1
      -- Hence `p * f = ∑_i f'_i * κ_i ≤ ∑_i f'_i = α`!
      have hpf_le_α : fl.p_exp * fv ≤ α := by
        have heul := fl.sum_fDeriv_h_eq (p := (x, ε + s)) ht e κ hκ_pos horth heig
        dsimp only at heul
        have hh_ii : ∀ i : Fin n, fl.h (x, ε + s) (e i) (e i) = κ i := fun i => by
          rw [← fl.g_W_eq_h ht, heig i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth i i]
          simp
        simp_rw [hh_ii] at heul
        rw [← heul]
        dsimp only [α]; rw [one_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := mul_le_mul_of_nonneg_left (hκi_le1 i) (le_of_lt (hf'_pos i))
        linarith
      -- Curvature term 1: `σ * (1 - p) * Rm(ẋ, ν, ν, ẋ) = (1 - p) * g_t(V, V) ≥ 0` (universal for `σ = -1` too!)
      have hV_sq : fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) =
          ∑ k : Fin n, (fl.gMetric (ε + s) ht x (e k) (fl.V_field x (ε + s))) ^ 2 :=
        fl.g_norm_sq_ge_coord_sq ht e horth _
      have hV_nn : 0 ≤ fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) := by
        rw [hV_sq]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
      have hcurv1 : 0 ≤ fl.σ * (1 - fl.p_exp) *
          nondegRm gN (fl.x (x, ε + s)) (fl.xdot (x, ε + s)) (fl.ν (x, ε + s)) (fl.ν (x, ε + s))
            (fl.xdot (x, ε + s)) := by
        have h1 := fl.HasConstSectCurv_sigma_Rm_xdot_ν hcsc (p := (x, ε + s)) ht
        rw [one_mul] at h1
        calc 0 ≤ (1 - fl.p_exp) * fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) :=
              mul_nonneg (by linarith) hV_nn
          _ = (1 - fl.p_exp) * (fl.σ * nondegRm gN (fl.x (x, ε + s)) (fl.xdot (x, ε + s))
                (fl.ν (x, ε + s)) (fl.ν (x, ε + s)) (fl.xdot (x, ε + s))) := by rw [h1]
          _ = _ := by ring
      -- Curvature term 2: `2 * f⁻¹ * ∑ f'_i Rm(e_i, ẋ, ẋ, W e_i) ≥ -2 * p * f²`!
      have hcurv2 : -(2 * fl.p_exp * fv ^ 2) ≤ 2 * fv⁻¹ * ∑ i : Fin n, f' i *
          nondegRm gN (fl.x (x, ε + s)) (fl.dx (x, ε + s) (e i)) (fl.xdot (x, ε + s))
            (fl.xdot (x, ε + s)) (fl.dx (x, ε + s) (fl.W (x, ε + s) (e i))) := by
        have hsum_ge : ∑ i : Fin n, f' i * (-κ i * fv ^ 2) ≤ ∑ i : Fin n, f' i *
            nondegRm gN (fl.x (x, ε + s)) (fl.dx (x, ε + s) (e i)) (fl.xdot (x, ε + s))
              (fl.xdot (x, ε + s)) (fl.dx (x, ε + s) (fl.W (x, ε + s) (e i))) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hf'_pos i))
          rw [fl.HasConstSectCurv_Rm_e_xdot_W hcsc (p := (x, ε + s)) ht (by simp [horth i i]) (heig i), hσ]
          have hbessel : (fl.gMetric (ε + s) ht x (e i) (fl.V_field x (ε + s))) ^ 2 ≤
              fl.gMetric (ε + s) ht x (fl.V_field x (ε + s)) (fl.V_field x (ε + s)) := by
            rw [hV_sq]
            exact Finset.single_le_sum
              (f := fun k => (fl.gMetric (ε + s) ht x (e k) (fl.V_field x (ε + s))) ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ i)
          have hκ_pos_i := hκ_pos i
          nlinarith
        have hsum_eval : ∑ i : Fin n, f' i * (-κ i * fv ^ 2) = -(fl.p_exp * fv ^ 3) := by
          have heul := fl.sum_fDeriv_h_eq (p := (x, ε + s)) ht e κ hκ_pos horth heig
          dsimp only at heul
          have hh_ii : ∀ i : Fin n, fl.h (x, ε + s) (e i) (e i) = κ i := fun i => by
            rw [← fl.g_W_eq_h ht, heig i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              horth i i]
            simp
          simp_rw [hh_ii] at heul
          change ∑ i : Fin n, f' i * κ i = fl.p_exp * fv at heul
          calc ∑ i : Fin n, f' i * (-κ i * fv ^ 2)
              = -(fv ^ 2) * ∑ i : Fin n, f' i * κ i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = -(fv ^ 2) * (fl.p_exp * fv) := by rw [heul]
            _ = -(fl.p_exp * fv ^ 3) := by ring
        have hmul := mul_le_mul_of_nonneg_left hsum_ge
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (le_of_lt hf_pos)))
        rw [hsum_eval] at hmul
        refine le_trans (le_of_eq ?_) hmul
        field_simp [hf_ne]
      -- Cancellation `(2 / p) * α² - 2 * p * f² = (2 / p) * (α² - (p * f)²) ≥ 0` since `α ≥ p * f > 0`!
      have hα_sq_ge : 0 ≤ (2 / fl.p_exp) * α ^ 2 - 2 * fl.p_exp * fv ^ 2 := by
        have hdiff : (2 / fl.p_exp) * α ^ 2 - 2 * fl.p_exp * fv ^ 2 =
            (2 / fl.p_exp) * (α - fl.p_exp * fv) * (α + fl.p_exp * fv) := by
          field_simp [fl.hp_ne]; ring
        rw [hdiff]
        have hpf_pos : 0 < fl.p_exp * fv := mul_pos hp_pos hf_pos
        exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp_pos)) (by linarith)) (by linarith)
      -- Assemble with `deriv (q x) s`:
      have hu_d : DifferentiableAt ℝ (fl.u x) (ε + s) :=
        (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (g := fun r : M × ℝ => fl.u r.1 r.2) (ε + s) (fl.contMDiffAt_u (p := (x, ε + s)) ht)
            ((contMDiffAt_const (c := x)).prodMk contMDiffAt_id))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun r : ℝ => ε + r) 1 s := by simpa using (hasDerivAt_id s).const_add ε
      have hshift_d := hu_d.hasDerivAt.comp s h1
      have hq_d := ((hasDerivAt_id s).fun_mul hshift_d).add_const (fl.p_exp / (fl.p_exp + 1))
      have hqd_eq : deriv (q x) s = fl.u x (ε + s) + s * deriv (fl.u x) (ε + s) := by
        have hd := hq_d.deriv
        change deriv (q x) s = _ at hd
        simpa only [one_mul, mul_one, Function.comp_apply, id_eq] using hd
      rw [hqd_eq]
      have h52' : ((fl.p_exp + 1) / fl.p_exp) * fl.u x (ε + s) ^ 2 -
          (4 / fl.p_exp) * α * fl.u x (ε + s) ≤ deriv (fl.u x) (ε + s) := by linarith
      have hsm := mul_le_mul_of_nonneg_left h52' (le_of_lt hs.1)
      have halg : fl.u x (ε + s) + s * (
          ((fl.p_exp + 1) / fl.p_exp) * fl.u x (ε + s) ^ 2 -
          (4 / fl.p_exp) * α * fl.u x (ε + s)) =
        coeff (x, s) * q x s + (-(4 / fl.p_exp) * α * q x s) + (4 / (fl.p_exp + 1)) * α := by
        dsimp only [coeff, q]
        have hp_ne : fl.p_exp ≠ 0 := fl.hp_ne
        field_simp [hp_ne, hp1_ne]; ring
      have hdrop1 : 0 ≤ -(4 / fl.p_exp) * α * q x s := by
        have h1 : 0 ≤ (4 / fl.p_exp) * α := mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp_pos)) hα_nn
        nlinarith
      have hdrop2 : 0 ≤ (4 / (fl.p_exp + 1)) * α :=
        mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp1_pos)) hα_nn
      have hbd : coeff (x, s) ≤ C₀ := (abs_le.mp (hC₀_bd (x, s) ⟨hxK, ⟨le_of_lt hs.1, hs.2⟩⟩)).2
      have hcq : -C₀ * |q x s| ≤ coeff (x, s) * q x s := by
        rw [abs_of_neg hq_neg]; nlinarith
      linarith)
  have hres := hmp y_arg T₀ ⟨hT₀, le_rfl⟩
  simpa only [q, T₀, add_sub_cancel] using hres

/-- **Theorem 1.7 (ii)** (speed form on compact `M` in a Lorentzian spaceform of curvature `K_N = 1`):
`∂_t f + (p / ((p + 1) t)) f ≥ 0`. -/
theorem theorem_1_7_ii_speed_form [CompactSpace M] (hcsc : HasConstSectCurv gN 1)
    (hσ : fl.σ = -1) (hp_pos : 0 < fl.p_exp) (hp_le1 : fl.p_exp ≤ 1)
    (hφ_one : fl.φ = fun _ => 1)
    (hconv : ConvexOn ℝ (posCone n) fl.F.Φ)
    (hκ_le1 : ∀ (y : M) (t : ℝ) (ht : t ∈ Set.Ioo 0 fl.T) (v : TangentSpace I y),
      fl.h (y, t) v v ≤ fl.gMetric t ht y v v) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 fl.T,
      0 ≤ deriv (fl.f y) t + (fl.p_exp / ((fl.p_exp + 1) * t)) * fl.f y t := by
  intro y t ht
  have h57 := fl.theorem_5_7_lorentz_spaceform hcsc isCompact_univ
    (fun x _ _ => ⟨x, Set.mem_univ x, rfl⟩) hσ hp_pos hp_le1 hφ_one hconv hκ_le1 y t ht
  have hf_pos := fl.f_pos_of_p_pos (y := y) ht hp_pos
  have hf_ne : fl.f y t ≠ 0 := ne_of_gt hf_pos
  have ht_pos : 0 < t := ht.1
  have hdtf : deriv (fl.f y) t = fl.u y t * fl.f y t := by
    change deriv (fl.f y) t = (deriv (fl.f y) t / fl.f y t) * fl.f y t
    field_simp [hf_ne]
  have hdiv := div_nonneg (mul_nonneg h57 (le_of_lt hf_pos)) (le_of_lt ht_pos)
  refine le_trans hdiv (le_of_eq ?_)
  rw [hdtf]; have hp1_ne : fl.p_exp + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt ht_pos, hp1_ne]

end CurvatureSpeedFlow

end FlowIdentities

/-! ## 9. Remarks 1.8 & 5.8: Sharpness / Counterexamples -/

section Remarks

/-- **Sharpness of the `c₀` factor in Theorem 5.4 / Remark 1.8**:
on the unit sphere `𝕊^{n+1}` (`R̄ / (n + 1) = n`), a round geodesic sphere of principal curvature
`κ(t) = cot r(t) > 0` (`H = n κ`) evolving by weighted MCF `f = c₀ H` (constant `c₀ > 0`) satisfies
`u = H' / H = c₀ (n + H² / n)`. If `0 < c₀ < 1`, then for `H` sufficiently small (`c₀ H² / n < (1 - c₀) n / 2`)
and sufficiently large `t > 1 / ((1 - c₀) n)`, the unweighted inequality `t (u - n) + 1/2 ≥ 0`
**fails strictly** (`t (u - n) + 1/2 < 0`), confirming that the bonus term in Theorem 5.4 /
Remark 1.8 must be `c₀ R̄ / (n + 1)` rather than `R̄ / (n + 1)`. -/
theorem remark_1_8_constant_weight_counterexample {n : ℕ} (hn : 1 ≤ n) {c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_lt : c₀ < 1) :
    ∃ (H t : ℝ), 0 < H ∧ 0 < t ∧
      let u := c₀ * ((n : ℝ) + H ^ 2 / (n : ℝ))
      t * (u - (n : ℝ)) + 1 / 2 < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (1 - c₀) * (n : ℝ)
  have hδ_pos : 0 < δ := mul_pos (by linarith) hn_pos
  -- Choose `H > 0` small enough that `c₀ * H² / n ≤ δ / 2`, and `t = 2 / δ`!
  let H : ℝ := Real.sqrt (δ * (n : ℝ) / (2 * c₀))
  have hH_sq_pos : 0 < δ * (n : ℝ) / (2 * c₀) := div_pos (mul_pos hδ_pos hn_pos) (by linarith)
  have hH_pos : 0 < H := Real.sqrt_pos.mpr hH_sq_pos
  have hH_sq : H ^ 2 = δ * (n : ℝ) / (2 * c₀) := Real.sq_sqrt (le_of_lt hH_sq_pos)
  let t : ℝ := 2 / δ
  have ht_pos : 0 < t := div_pos (by norm_num) hδ_pos
  refine ⟨H, t, hH_pos, ht_pos, ?_⟩
  dsimp only
  have hterm : c₀ * (H ^ 2 / (n : ℝ)) = δ / 2 := by
    rw [hH_sq]
    field_simp [ne_of_gt hc₀_pos, ne_of_gt hn_pos]
  have hu_sub : c₀ * ((n : ℝ) + H ^ 2 / (n : ℝ)) - (n : ℝ) = -(δ / 2) := by
    have h1 : c₀ * ((n : ℝ) + H ^ 2 / (n : ℝ)) = c₀ * (n : ℝ) + c₀ * (H ^ 2 / (n : ℝ)) := by ring
    rw [h1, hterm]
    dsimp only [δ]; ring
  rw [hu_sub]
  have hprod : t * -(δ / 2) = -1 := by
    dsimp only [t]; field_simp [ne_of_gt hδ_pos]
  linarith

/-- **Remark 5.8 (Obstruction to a bonus-term Harnack inequality for MCF in de Sitter space `𝕊^{n,1}`)**:
if a compact spacelike ancient solution (`t ∈ (-∞, T)`) to mean curvature flow in de Sitter space
(`∂_t H = Δ H - |A|² H + n H`) with `H > 0` satisfied a bonus-term Harnack inequality
`∂_t H - n H + H / (2 (t - t₀)) ≥ 0` for every starting time `t₀ < t`, then sending `t₀ → -∞`
forces `∂_t H - n H ≥ 0`, hence at a spatial maximum `y₀` of `H(·, t)` (where `Δ H ≤ 0` and
`|A|² ≥ H² / n > 0`), `0 ≤ ∂_t H - n H = Δ H - |A|² H < 0`, a contradiction! -/
theorem remark_5_8_deSitter_ancient_mcf_obstruction {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {H_fn : M → ℝ → ℝ} {dtH ΔH normASq : M → ℝ → ℝ} {t : ℝ}
    (hH_cont : Continuous (fun y => H_fn y t))
    (hH_pos : ∀ y : M, 0 < H_fn y t)
    (hevol : ∀ y : M, dtH y t = ΔH y t - normASq y t * H_fn y t + (n : ℝ) * H_fn y t)
    (hmax_Δ : ∀ y : M, IsMaxOn (fun z => H_fn z t) Set.univ y → ΔH y t ≤ 0)
    (hnormA_pos : ∀ y : M, (H_fn y t) ^ 2 / (n : ℝ) ≤ normASq y t)
    (hancient_harnack : ∀ y : M, ∀ t₀ : ℝ, t₀ < t →
      0 ≤ dtH y t - (n : ℝ) * H_fn y t + H_fn y t / (2 * (t - t₀))) :
    False := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hH_cont.continuousOn
  -- Send `t₀ → -∞` at `y₀` to deduce `0 ≤ dtH y₀ t - n * H_fn y₀ t`:
  have hge0 : 0 ≤ dtH y₀ t - (n : ℝ) * H_fn y₀ t := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := -(dtH y₀ t - (n : ℝ) * H_fn y₀ t)
    have hδ : 0 < δ := by linarith
    let s : ℝ := H_fn y₀ t / δ + 1
    have hs_pos : 0 < s := add_pos (div_pos (hH_pos y₀) hδ) one_pos
    have h := hancient_harnack y₀ (t - s) (by linarith)
    have hsub : t - (t - s) = s := by ring
    rw [hsub] at h
    have hfrac : H_fn y₀ t / (2 * s) < δ := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * s)]
      have h1 : δ * (H_fn y₀ t / δ) = H_fn y₀ t := by field_simp [ne_of_gt hδ]
      dsimp only [s]
      nlinarith [hH_pos y₀]
    linarith
  have hΔ := hmax_Δ y₀ hy₀_max
  have hA := hnormA_pos y₀
  have hH_pos0 := hH_pos y₀
  have hA_pos : 0 < normASq y₀ t := lt_of_lt_of_le (div_pos (sq_pos_of_pos hH_pos0) hn_pos) hA
  have hprod_pos : 0 < normASq y₀ t * H_fn y₀ t := mul_pos hA_pos hH_pos0
  have hev := hevol y₀
  linarith

end Remarks

end HarnackFlows
