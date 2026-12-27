import HarnackFlows.Harnack.WeightedEinstein

/-!
# Lemma 5.2 for powers of mean curvature

For $f=ψ H^p$ the derivative with respect to the Weingarten map is a
scalar multiple of the trace. Consequently the commutator in (3.12)
has trace zero and the second variation in (5.2) is explicit, even when
the variation of the Weingarten map is not selfadjoint. Local symmetry
removes the derivatives of the ambient curvature in both signatures.

We retain the contraction from differentiating the parallel weight in
(5.6) and (5.4). A separate specialization gives the printed inequalities
when this term vanishes.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ}

namespace SpeedData

variable (fl : SpeedData I M gN n)

/-- Scalar derivative of a power of mean curvature in a principal frame. -/
private lemma mean_commutator {κ : Fin n → ℝ} (hk : κ ∈ posCone n)
    (r : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.diagonal (fun i => r * fderiv ℝ (meanCurvatureOp n).Φ κ (Pi.single i 1)) *
      (A * B - B * A)).trace = 0 := by
  have he := (meanCurvatureOp n).gradOp_diagonal hk
  rw [meanCurvatureOp_gradOp] at he
  have h : Matrix.diagonal (fun i => r * fderiv ℝ (meanCurvatureOp n).Φ κ (Pi.single i 1)) =
      r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [he]
    ext i j
    simp [Matrix.diagonal_apply, mul_ite]
  rw [h, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm A B, sub_self, smul_zero]

/-- For $F = H$, the first summand on the right of (5.2) vanishes. -/
private lemma trace_second (W Y : Matrix (Fin n) (Fin n) ℝ) :
    secondDirDeriv (meanCurvatureOp n).val W Y = 0 := by
  have he : (meanCurvatureOp n).val = traceCLM n := funext meanCurvatureOp_val
  have hd : fderiv ℝ (meanCurvatureOp n).val = fun _ => traceCLM n :=
    funext fun _ => by rw [he]; exact (traceCLM n).fderiv
  unfold secondDirDeriv
  rw [hd]
  exact deriv_const _ _

omit [T2Space M] [BoundarylessManifold I M] in
omit [T2Space N] in
private lemma sliceGrad_power_u {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) :
    fl.sliceGrad ht fl.u = fun y => fl.gradGTildeU (y, t) :=
  funext fun y => (fl.gradGTildeU_eq (q := (y, t)) ht).symm

omit [BoundarylessManifold I M] in
private lemma parabolicOperator_power_u {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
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
  simp_rw [hhess, fl.sliceGrad_power_u hp]

/-- The ambient curvature terms in (5.6), with the causal factor `σ` from (3.12). -/
def ambientTerms (p : M × ℝ) (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) : ℝ :=
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f' := fun i : Fin n =>
    |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
  fl.σ * (1 - fl.p_exp) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
    2 * (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n, f' i *
      nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i)))

private lemma combine {p f u α E : ℝ} (hp : 0 < p) (hf : 0 < f)
    (h : 1 / p * f⁻¹ * (f * u - f * α)^2 ≤ E) :
    (p+1)/p * u^2 - 4/p * α * u + 2/p * α^2 ≤
      f⁻¹ * ((p-1)/(p*f) * (f*u)^2) + 2 * f⁻¹ * E := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))
  exact le_of_eq (by field_simp; ring)

/-- Equation (5.6) for the weighted speed $ψ H^p$ in any locally symmetric
ambient space, retaining the curvature contraction from Lemma 3.7. -/
theorem lemma_5_2_eq_5_6_weighted_powers (hpar : HasParallelCurvature gN)
    (hp_pos : 0 < fl.p_exp) (hφ_one : fl.φ = fun _ => 1) (hF : fl.F = meanCurvatureOp n)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let α := fl.lambdaRatio hp e κ
    let u := fl.u p.1 p.2
    (fl.p_exp+1)/fl.p_exp * u^2 - 4/fl.p_exp * α * u + 2/fl.p_exp * α^2 +
      fl.ambientTerms p e κ + fl.weightCurvature hp / fl.ψ p.1 ≤
        fl.parabolicOperator hp e κ fl.u := by
  intro α uv
  let fv := fl.f p.1 p.2
  let c := fl.φ (fl.s_fn p) * fl.ψ p.1
  let f' := fun i : Fin n =>
    |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
  have h37 := ((fl.parabolicOperator_power_u hp e κ).trans
    (fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig)).symm.le
  dsimp only at h37
  have hlφ_const : Real.log ∘ fl.φ = fun _ => (0 : ℝ) := by funext x; simp [hφ_one]
  have hlφ'0 : deriv (Real.log ∘ fl.φ) (fl.s_fn p) = 0 := by rw [hlφ_const, deriv_const]
  have hlφ''0 : deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p) = 0 := by
    have : deriv (Real.log ∘ fl.φ) = fun _ => (0 : ℝ) := by funext x; rw [hlφ_const, deriv_const]
    rw [this, deriv_const]
  have hDRm0 : ∑ i : Fin n, f' i *
      (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
        nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hpar, hpar]; ring
  have hcomm : (Matrix.diagonal f' * (fl.AMat p.1 p.2 e * fl.LambdaMat hp e -
      fl.LambdaMat hp e * fl.AMat p.1 p.2 e)).trace = 0 := by
    unfold f'
    rw [hF]
    exact mean_commutator hκ_pos _ _ _
  have heul := fl.sum_fDeriv_h_eq hp e κ hκ_pos horth heig
  dsimp only at heul
  have hf_pos : 0 < fv := fl.f_pos_of_p_pos (y := p.1) hp hp_pos
  have hf_ne : fv ≠ 0 := ne_of_gt hf_pos
  have h1mp : 1 - fv⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i) = 1 - fl.p_exp := by
    rw [heul]
    field_simp [hf_ne]
    dsimp only [fv]
    ring
  rw [hlφ'0, hlφ''0, hcomm, h1mp, hDRm0] at h37
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h37
  -- For a power of the trace, (5.2) is exact in every matrix direction.
  let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
  let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
  let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
  let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
  let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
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
  have hs : secondDirDeriv fl.F.val W_mat Wdot_mat = 0 := by
    rw [hF]
    exact trace_second _ _
  have hpos : 0 < fl.F.val W_mat := by
    rw [show W_mat = Matrix.diagonal κ from rfl, fl.F.val_diagonal]
    exact fl.hF_pos κ hκ_pos
  have h51 := fl.F.secondDirDeriv_speed_eq (fl.F.diag_mem_Ω hκ_pos) hpos fl.hp_ne hc_pos Wdot_mat
  dsimp only at h51
  rw [hs, mul_zero, zero_add, hf_val] at h51
  -- Remark 2.10 bounds the quadratic term involving the metric variation.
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
    change _ = fv * (fv⁻¹ * fderiv ℝ f_op W_mat Λ_mat)
    rw [mul_inv_cancel_left₀ hf_ne]
  rw [hfd_Wdot] at h51
  rw [hfd_Wdot, hfd_Λ] at h210
  have hi := combine hp_pos hf_pos h210
  have hc : fl.φ (fl.s_fn p) * fl.ψ p.1 = fl.ψ p.1 := by rw [hφ_one, one_mul]
  rw [h51] at h37
  refine le_trans ?_ h37
  refine add_le_add ?_ (le_of_eq ?_)
  · dsimp only [ambientTerms]
    rw [← add_assoc]
    exact add_le_add (add_le_add hi le_rfl) le_rfl
  · rw [hc]

/-- The test function in Lemma 5.2. -/
def harnackQ (β : ℝ) (y : M) (t : ℝ) : ℝ :=
  t * (fl.u y t - β) + fl.p_exp / (fl.p_exp + 1)

omit [T2Space N] [T2Space M] [BoundarylessManifold I M] in
private lemma sliceGrad_harnackQ {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T) (β : ℝ) :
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
    rw [fl.sliceGrad_power_u hp]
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


/-- The right hand side of (5.4) for a constant support weight $φ=1$,
before the curvature contraction from Lemma 3.7 is added. -/
def powerReaction {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ) (β : ℝ) : ℝ :=
  let u := fl.u p.1 p.2
  let t := p.2
  let α := fl.lambdaRatio hp e κ
  ((fl.p_exp + 1) / fl.p_exp) * (u - β) * fl.harnackQ β p.1 t -
    t * ((fl.p_exp + 1) / fl.p_exp) * (u - β) ^ 2 +
    t * ((fl.p_exp - 1) / fl.p_exp) * u ^ 2 + (2 * t / fl.p_exp) * (u - α) ^ 2 +
    t * fl.ambientTerms p e κ

private lemma reaction_eq {p u t α β K C : ℝ} (hp : 0 < p) :
    (p + 1) / p * (u - β) * (t * (u - β) + p / (p + 1)) - t * ((p + 1) / p) * (u - β)^2 +
      t * ((p - 1) / p) * u^2 + 2 * t / p * (u - α)^2 + t * K + t * C =
    u - β + t * ((p + 1) / p * u^2 - 4 / p * α * u + 2 / p * α^2 + K + C) := by
  field_simp
  ring

/-- Lemma 5.2, case 2, for arbitrary positive powers of mean curvature.
The term involving derivatives of the weight is included in both signatures. -/
theorem lemma_5_2_eq_5_4_weighted_powers
    (hpar : HasParallelCurvature gN) (hp_pos : 0 < fl.p_exp)
    (hφ_one : fl.φ = fun _ => 1) (hF : fl.F = meanCurvatureOp n)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ) :
    fl.powerReaction hp e κ β + p.2 * (fl.weightCurvature hp / fl.ψ p.1) ≤
      fl.parabolicOperator hp e κ (fl.harnackQ β) := by
  rw [fl.parabolicOperator_harnackQ hp]
  unfold powerReaction harnackQ
  rw [reaction_eq hp_pos]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fl.lemma_5_2_eq_5_6_weighted_powers hpar hp_pos hφ_one hF hp e κ hκ_pos horth heig)
    hp.1.le)

/-- The printed estimate at any point where the extra term is nonnegative. -/
theorem lemma_5_2_mean_powers_of_nonneg
    (hpar : HasParallelCurvature gN) (hp_pos : 0 < fl.p_exp)
    (hφ_one : fl.φ = fun _ => 1) (hF : fl.F = meanCurvatureOp n)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ)
    (hc : 0 ≤ fl.weightCurvature hp) :
    fl.powerReaction hp e κ β ≤ fl.parabolicOperator hp e κ (fl.harnackQ β) :=
  (le_add_of_nonneg_right (mul_nonneg hp.1.le (div_nonneg hc (fl.hψ_pos p.1).le))).trans
    (fl.lemma_5_2_eq_5_4_weighted_powers hpar hp_pos hφ_one hF hp e κ hκ_pos horth heig β)

end SpeedData

namespace CurvatureSpeedFlow

variable (fl : CurvatureSpeedFlow I M gN n)

/-- Formula (5.6) under the cancellation in footnote 8. -/
theorem lemma_5_2_eq_5_6_mean_powers
    (hpar : HasParallelCurvature gN) (hp_pos : 0 < fl.p_exp)
    (hφ_one : fl.φ = fun _ => 1) (hF : fl.F = meanCurvatureOp n)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let α := fl.lambdaRatio hp e κ
    let u := fl.u p.1 p.2
    (fl.p_exp+1)/fl.p_exp * u^2 - 4/fl.p_exp * α * u + 2/fl.p_exp * α^2 +
      fl.ambientTerms p e κ ≤ fl.parabolicOperator hp e κ fl.u := by
  have he := fl.toSpeedData.lemma_5_2_eq_5_6_weighted_powers hpar hp_pos hφ_one hF
    hp e κ hκ_pos horth heig
  dsimp only at he
  rw [show fl.weightCurvature hp = 0 from fl.hRm_grad_weight p hp, zero_div, add_zero] at he
  exact he

/-- Formula (5.4) under the cancellation in footnote 8. -/
theorem lemma_5_2_eq_5_4_mean_powers
    (hpar : HasParallelCurvature gN) (hp_pos : 0 < fl.p_exp)
    (hφ_one : fl.φ = fun _ => 1) (hF : fl.F = meanCurvatureOp n)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) (β : ℝ) :
    fl.harnackReaction hp e κ β ≤ fl.parabolicOperator hp e κ (fl.harnackQ β) := by
  have hs : fl.supportTerms p = 0 := by
    have h : deriv fl.φ = fun _ => (0 : ℝ) := by funext x; rw [hφ_one, deriv_const]
    simp [supportTerms, h]
  dsimp only [harnackReaction]
  rw [hs, mul_zero, zero_add]
  exact fl.toSpeedData.lemma_5_2_mean_powers_of_nonneg hpar hp_pos hφ_one hF
    hp e κ hκ_pos horth heig β (fl.hRm_grad_weight p hp).ge

end CurvatureSpeedFlow

namespace NormalStaticFlow

variable {x : NormalStaticFlow I M gN} {r : ℝ} (hr : 0 < r)
variable (B : UnitWeight gN) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
  (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = B.value ⟨x.x (y,t),x.ν (y,t)⟩ * (x.meanCurvature y t)^r)

include hr hn hd hf in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem weightedMeanPowerLaw :
    x.SpeedLaw (meanCurvatureOp n) r (fun _ => 1) (fun _ => 0) B.toParallelWeight := by
  have hu (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
      Transport.UnitVector gN ⟨x.x (y,t),x.ν (y,t)⟩ := by
    change |gN (x.x (y,t)) (x.ν (y,t)) (x.ν (y,t))| = 1
    rw [x.hν_unit (y,t) ht, ← Real.sqrt_sq_eq_abs, x.hσ, Real.sqrt_one]
  refine ⟨hn, fun _ hk => meanCurvatureOp_pos hd hk, mean_mono, ?_, hr.ne',
    fun _ _ => contDiffAt_const, fun _ _ => one_pos, fun y t ht => B.positive (hu y t ht), ?_⟩
  · intro κ _ a _
    simp [meanCurvatureOp_Φ, Finset.mul_sum]
  intro y t ht e κ _ hw
  let W : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
    { toFun := x.W (y,t), map_add' := x.W_add (y,t), map_smul' := x.W_smul (y,t) }
  rw [realSgn_pos_of_pos hr, one_mul, one_mul, normalWeight,
    B.value_eq (hu y t ht), ← (meanCurvatureOp n).spectral_value W e e κ hw,
    meanCurvatureOp_val, ← LinearMap.trace_eq_matrix_trace]
  exact hf y t ht

include hr hn hd hf in
/-- Lemma 5.2 in the parametrization (1.1) with a parallel weight on the
unit bundle. No principal frame or curvature cancellation is assumed.
The additional summand is expressed using the projected vertical gradient. -/
theorem lemma_5_2_weighted_powers (hpar : HasParallelCurvature gN)
    {p : M × ℝ} (hp : p.2 ∈ Ioo 0 x.T) :
    let fl := (weightedMeanPowerLaw hr B hn hd hf).data hp contMDiff_const
    ∃ (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧
      (∀ i j, x.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, x.W p (e i) = κ i • e i) ∧
      ∀ β : ℝ, fl.powerReaction hp e κ β +
          p.2 * (x.contraction B.toParallelWeight p / B.value ⟨x.x p,x.ν p⟩) ≤
        fl.parabolicOperator hp e κ (fl.harnackQ β) := by
  intro fl
  obtain ⟨e,κ,hk,ho,hw⟩ := x.exists_orthonormal_eigenbasis_W hn hp
  refine ⟨e,κ,hk,ho,hw,fun β => ?_⟩
  have hc : fl.weightCurvature hp = x.contraction B.toParallelWeight p := by
    rw [x.contraction_projected B.toParallelWeight hp]
    simp only [fl, SpeedLaw.data, SpeedData.weightCurvature, one_mul,
      x.normalWeight_WInv_grad B.toParallelWeight hp]
  have hu : Transport.UnitVector gN ⟨x.x p,x.ν p⟩ := by
    change |gN (x.x p) (x.ν p) (x.ν p)| = 1
    rw [x.hν_unit p hp, ← Real.sqrt_sq_eq_abs, x.hσ, Real.sqrt_one]
  have hb : fl.ψ p.1 = B.value ⟨x.x p,x.ν p⟩ := B.value_eq hu
  rw [← hc, ← hb]
  exact fl.lemma_5_2_eq_5_4_weighted_powers hpar hr rfl rfl hp e κ hk ho hw β

end NormalStaticFlow

end HarnackFlows
