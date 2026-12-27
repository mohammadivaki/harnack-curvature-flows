import HarnackFlows.Harnack.Standard

/-!
# Cross curvature flow, §6

We compute the Einstein tensor of the induced metric by the Gauss equation.
All matrix components below refer to orthonormal frames. In such frames the
metric determinant equals one, and raising the two indices of the Einstein
tensor leaves its components unchanged.

The main entry points are `StandardLabels.xcf` for the metric evolution,
`eq_6_1` for the extrinsic realization, and `StandardLabels.eq_6_1_intrinsic`
for the intrinsic metric. On a covering with compact representatives
`eq_6_1_detSpeed_cocompact` also constructs the labels and derives the required
property of the speed ratio. The intrinsic results use `StandardLabels.RealizesMetric`,
the equality of the two metric families supplied by the uniqueness argument
in §6. The independent proof in `HarnackFlows.Intrinsic.CrossCurvature`
starts from local isometric embeddability of the individual slices.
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

namespace NormalStaticFlow

variable (fl : NormalStaticFlow I M gN)

omit [BoundarylessManifold I M] [T2Space N] in
/-- Tangential component of the Gauss formula. -/
private lemma tangent_cov {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (v w : TangentSpace I p.1) :
    gN (fl.x p) (fl.Dx (fun q => fl.dx q (Y q.1)) p v) (fl.dx p w) =
      fl.gMetric p.2 hp p.1 (fl.cov p.2 hp Y p.1 v) w := by
  rw [fl.gauss_formula hp hY v, map_sub, FunLike.coe_sub, Pi.sub_apply,
    map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fl.gN_ν_dx hp w,
    mul_zero, sub_zero, fl.gN_dx_dx hp]

omit [BoundarylessManifold I M] in
/-- Pair the second covariant derivative along the immersion with a tangent vector. -/
private lemma tangent_cov_cov {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    {Y Z W : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (v : TangentSpace I p.1) :
    gN (fl.x p)
      (fl.Dx (fun q => fl.Dx (fun r => fl.dx r (Z r.1)) q (Y q.1)) p v)
      (fl.dx p (W p.1)) =
    fl.gMetric p.2 hp p.1
      (fl.cov p.2 hp (fun y => fl.cov p.2 hp Z y (Y y)) p.1 v) (W p.1) -
      fl.σ * fl.h p v (W p.1) * fl.h p (Y p.1) (Z p.1) := by
  have := nondegLCContMDiff gN
  have := nondegLCContMDiff (fl.gMetric p.2 hp)
  have hcov : CMDiff ∞ (T% (fun y => fl.cov p.2 hp Z y (Y y))) :=
    (fl.gMetric p.2 hp).leviCivitaConnection.contMDiff_apply (n := ∞) hY (by simpa using hZ)
  have hDZ := fl.contMDiffAt_Dx_lift (fl.contMDiff_dx_lift hZ p) (hY p.1)
  have hDW := fl.contMDiff_dx_lift hW
  have hmd := nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (hDZ.mdifferentiableAt (by simp)) (hDW.mdifferentiable (by simp) p)
  have hpair := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (hDZ.mdifferentiableAt (by simp)) (hDW.mdifferentiable (by simp) p) (v, (0 : ℝ))
  rw [mvfderiv_prod_liftField I hmd v] at hpair
  have hfun : (fun y : M => gN (fl.x (y, p.2))
      (fl.Dx (fun q => fl.dx q (Z q.1)) (y, p.2) (Y y)) (fl.dx (y, p.2) (W y))) =
      fun y => fl.gMetric p.2 hp y (fl.cov p.2 hp Z y (Y y)) (W y) :=
    funext fun y => fl.tangent_cov (p := (y, p.2)) hp hZ (Y y) (W y)
  have hm := (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (hcov.mdifferentiable (by simp) p.1) (hW.mdifferentiable (by simp) p.1) v
  change mvfderiv I (fun y : M => gN (fl.x (y, p.2))
      (fl.Dx (fun q => fl.dx q (Z q.1)) (y, p.2) (Y y)) (fl.dx (y, p.2) (W y))) p.1 v =
    gN (fl.x p)
      (fl.Dx (fun q => fl.Dx (fun r => fl.dx r (Z r.1)) q (Y q.1)) p v)
      (fl.dx p (W p.1)) +
    gN (fl.x p) (fl.Dx (fun q => fl.dx q (Z q.1)) p (Y p.1))
      (fl.Dx (fun q => fl.dx q (W q.1)) p v) at hpair
  rw [hfun, hm, fl.gauss_formula hp hW v, map_sub, map_smul, smul_eq_mul,
    fl.tangent_cov hp hZ, fl.gN_Dx_dx_nu hp hZ] at hpair
  unfold cov at *
  linarith

omit [BoundarylessManifold I M] in
/-- Gauss equation for the induced curvature tensor in a flat ambient manifold. -/
theorem gauss_equation_flat (hflat : IsFlatMetric gN)
    {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) (u v w z : TangentSpace I p.1) :
    nondegRm (fl.gMetric p.2 hp) p.1 u v w z =
      fl.σ * (fl.h p u z * fl.h p v w - fl.h p v z * fl.h p u w) := by
  have := nondegLCContMDiff gN
  have := nondegLCContMDiff (fl.gMetric p.2 hp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hcurve := fl.Dx_Dx_sub_Dx_Dx (fl.contMDiff_dx_lift hZ p) hX hY
  have hb := congrArg (fun ξ => gN (fl.x p) ξ (fl.dx p (W p.1))) hcurve
  have h0 := hflat (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1))
    (fl.dx p (Z p.1)) (fl.dx p (W p.1))
  unfold nondegRm at h0 ⊢
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
    fl.tangent_cov_cov hp hY hZ hW, fl.tangent_cov_cov hp hX hZ hW, fl.tangent_cov hp hZ,
    h0] at hb
  rw [(fl.gMetric p.2 hp).leviCivitaConnection.curvatureTensor_apply p.1 hX hY hZ,
    CovariantDerivative.curvatureOperator_apply]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  unfold cov at hb
  linarith

end NormalStaticFlow

namespace CrossCurvature

/-- Ricci curvature in an orthonormal frame. -/
def ricci (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {y : M}
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ a : Fin 3, nondegRm g y (e i) (e a) (e a) (e j)

/-- Einstein tensor in an orthonormal frame. -/
def einstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {y : M}
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ricci g e i j - (ricci g e).trace / 2 * g y (e i) (e j)

/-- Cross curvature tensor in an orthonormal frame. -/
def cross (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.det • A⁻¹

/-- Contraction of the raised Einstein tensor with two copies of a covector. -/
def contract (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * u i * u j

/-- The eigenvectors are a basis of the actual tangent space of the time slice. -/
structure PrincipalFrame (fl : CurvatureSpeedFlow I M gN 3) (y : M) {t : ℝ}
    (ht : t ∈ Ioo 0 fl.T) where
  e : Module.Basis (Fin 3) ℝ (TangentSpace I y)
  κ : Fin 3 → ℝ
  pos : ∀ i, 0 < κ i
  orth : ∀ i j, fl.gMetric t ht y (e i) (e j) = if i = j then 1 else 0
  eig : ∀ i, fl.W (y, t) (e i) = κ i • e i

variable (fl : CurvatureSpeedFlow I M gN 3)

/-- Choose a principal frame at a point. No smoothness of the choice is needed. -/
def principalFrame (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) : PrincipalFrame fl y ht :=
  Classical.choice (by
    obtain ⟨e, κ, hκ, ho, hw⟩ :=
      fl.exists_orthonormal_eigenbasis_W fl.hn (p := (y, t)) ht
    exact ⟨⟨e, κ, hκ, ho, hw⟩⟩)

namespace PrincipalFrame

variable {fl} {y : M} {t : ℝ} {ht : t ∈ Ioo 0 fl.T} (b : PrincipalFrame fl y ht)

/-- Gauss curvature of a strictly convex spacelike three-dimensional hypersurface. -/
def K : ℝ := b.κ 0 * b.κ 1 * b.κ 2

omit [T2Space M] [BoundarylessManifold I M] in
lemma K_pos : 0 < b.K := mul_pos (mul_pos (b.pos 0) (b.pos 1)) (b.pos 2)

omit [T2Space M] [BoundarylessManifold I M] in
lemma h_entry (i j : Fin 3) :
    fl.h (y, t) (b.e i) (b.e j) = b.κ i * (if i = j then 1 else 0) := by
  rw [← fl.g_W_eq_h (p := (y, t)) ht, b.eig, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, b.orth]

omit [BoundarylessManifold I M] in
/-- The contracted Gauss equation gives the intrinsic Einstein tensor
with diagonal entries κ₂κ₃, κ₁κ₃, κ₁κ₂. -/
theorem einstein_eq (hflat : IsFlatMetric gN) (hσ : fl.σ = -1) :
    einstein (fl.gMetric t ht) b.e = Matrix.diagonal (fun i => b.K / b.κ i) := by
  have hr : ∀ i a j : Fin 3,
      nondegRm (fl.gMetric t ht) y (b.e i) (b.e a) (b.e a) (b.e j) =
        -(b.κ i * (if i = j then 1 else 0) * b.κ a -
          (b.κ a * (if a = j then 1 else 0)) * (b.κ i * (if i = a then 1 else 0))) := by
    intro i a j
    rw [fl.gauss_equation_flat hflat (p := (y, t)) ht, hσ]
    simp only [b.h_entry, ↓reduceIte, mul_one, neg_one_mul]
  have h0 := (b.pos 0).ne'
  have h1 := (b.pos 1).ne'
  have h2 := (b.pos 2).ne'
  ext i j
  simp only [einstein, ricci, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three, hr, b.orth, K]
  fin_cases i <;> fin_cases j <;> norm_num <;> field_simp <;> ring

omit [BoundarylessManifold I M] in
theorem einstein_posDef (hflat : IsFlatMetric gN) (hσ : fl.σ = -1) :
    (einstein (fl.gMetric t ht) b.e).PosDef := by
  rw [b.einstein_eq hflat hσ]
  exact Matrix.PosDef.diagonal fun i => div_pos b.K_pos (b.pos i)

omit [BoundarylessManifold I M] in
theorem det_einstein (hflat : IsFlatMetric gN) (hσ : fl.σ = -1) :
    (einstein (fl.gMetric t ht) b.e).det = b.K ^ 2 := by
  rw [b.einstein_eq hflat hσ, Matrix.det_diagonal, Fin.prod_univ_three]
  have h0 := (b.pos 0).ne'
  have h1 := (b.pos 1).ne'
  have h2 := (b.pos 2).ne'
  unfold K
  field_simp

omit [BoundarylessManifold I M] in
/-- Andrews' identity, in the frame used for the Gauss equation. -/
theorem cross_eq (hflat : IsFlatMetric gN) (hσ : fl.σ = -1) (i j : Fin 3) :
    cross (einstein (fl.gMetric t ht) b.e) i j = b.K * fl.h (y, t) (b.e i) (b.e j) := by
  have hinv : (einstein (fl.gMetric t ht) b.e)⁻¹ = Matrix.diagonal (fun i => b.κ i / b.K) := by
    apply Matrix.inv_eq_right_inv
    rw [b.einstein_eq hflat hσ, Matrix.diagonal_mul_diagonal]
    ext a b'
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · field_simp [b.K_pos.ne', (b.pos a).ne']
    · rfl
  rw [cross, Matrix.smul_apply, smul_eq_mul, b.det_einstein hflat hσ, hinv,
    Matrix.diagonal_apply, b.h_entry]
  split_ifs
  · field_simp [b.K_pos.ne']
  · ring

omit [BoundarylessManifold I M] in
/-- Coordinates of the metric dual of the differential in the principal frame. -/
lemma df_entry (i : Fin 3) :
    mvfderiv I (fun z => fl.f z t) y (b.e i) =
      b.κ i * b.e.repr (fl.V_field y t) i := by
  have hg : fl.h (y, t) (fl.V_field y t) (b.e i) =
      mvfderiv I (fun z => fl.f z t) y (b.e i) := fl.hV_grad (y, t) ht _
  rw [← hg, fl.h_symm (p := (y, t)) ht, ← fl.g_W_eq_h (p := (y, t)) ht,
    b.eig, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  conv_lhs => rw [← b.e.sum_repr (fl.V_field y t)]
  rw [map_sum]
  simp [map_smul, b.orth]

omit [BoundarylessManifold I M] in
/-- The correction term in (6.1) equals the derivative in the direction grad_h f. -/
theorem gradient_correction (hflat : IsFlatMetric gN) (hσ : fl.σ = -1) :
    1 / b.K * contract (einstein (fl.gMetric t ht) b.e)
      (fun i => mvfderiv I (fun z => fl.f z t) y (b.e i)) =
    mvfderiv I (fun z => fl.f z t) y (fl.V_field y t) := by
  rw [b.einstein_eq hflat hσ, contract]
  conv_rhs => rw [← b.e.sum_repr (fl.V_field y t)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, b.df_entry, map_smul, smul_eq_mul, b.df_entry]
    field_simp [b.K_pos.ne', (b.pos i).ne']
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

end PrincipalFrame

/-- The specialization of (1.1) to positive Gauss curvature in a flat Lorentzian space. -/
structure IsGaussFlow : Prop where
  flat : IsFlatMetric gN
  lorentz : fl.σ = -1
  root : fl.F = gaussCurv3DRootOp
  degree : fl.p_exp = 3
  weight : fl.φ = fun _ => 1
  isotropic : fl.ψ = fun _ => 1

variable {fl} {y : M} {t : ℝ} {ht : t ∈ Ioo 0 fl.T}

/-- Strict monotonicity of the geometric mean in each principal curvature. -/
theorem root_partial_pos (κ : Fin 3 → ℝ) (hκ : κ ∈ posCone 3) (i : Fin 3) :
    0 < fderiv ℝ gaussCurv3DRootOp.Φ κ (Pi.single i 1) := by
  let P := fun i : Fin 3 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have h0 := hκ 0
  have h1 := hκ 1
  have h2 := hκ 2
  have hd := (((P 0).hasFDerivAt (x := κ)).fun_mul (P 1).hasFDerivAt).fun_mul
    (P 2).hasFDerivAt
  have hdp := hd.rpow_const (p := 1 / 3)
    (Or.inl (show κ 0 * κ 1 * κ 2 ≠ 0 from (mul_pos (mul_pos h0 h1) h2).ne'))
  have he : gaussCurv3DRootOp.Φ = (fun x => (P 0 x * P 1 x * P 2 x) ^ (1 / 3 : ℝ)) :=
    funext gaussCurv3DRootOp_Φ
  rw [he, hdp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply,
    P, ContinuousLinearMap.proj_apply]
  apply mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _))
  fin_cases i <;> norm_num [Pi.single_apply] <;> positivity

theorem root_homogeneous (κ : Fin 3 → ℝ) (hκ : κ ∈ posCone 3) (r : ℝ) (hr : 0 < r) :
    gaussCurv3DRootOp.Φ (r • κ) = r * gaussCurv3DRootOp.Φ κ := by
  simp only [gaussCurv3DRootOp_Φ, Pi.smul_apply, smul_eq_mul]
  have hp := mul_pos (mul_pos (hκ 0) (hκ 1)) (hκ 2)
  rw [show r * κ 0 * (r * κ 1) * (r * κ 2) = r ^ 3 * (κ 0 * κ 1 * κ 2) by ring,
    Real.mul_rpow (by positivity) hp.le, ← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le]
  norm_num

/-- The basis-independent determinant of the Weingarten operator. -/
def gaussCurvature (x : NormalStaticFlow I M gN) (y : M) (t : ℝ) : ℝ :=
  LinearMap.det ({ toFun := x.W (y,t), map_add' := x.W_add (y,t), map_smul' := x.W_smul (y,t) } :
    TangentSpace I y →ₗ[ℝ] TangentSpace I y)

omit [BoundarylessManifold I M] [T2Space N] in
lemma gaussCurvature_pos (x : NormalStaticFlow I M gN) (hn : Module.finrank ℝ E = 3)
    (y : M) {t : ℝ} (ht : t ∈ Ioo 0 x.T) : 0 < gaussCurvature x y t := by
  obtain ⟨e, κ, hκ, _, heig⟩ := x.exists_orthonormal_eigenbasis_W hn (p := (y,t)) ht
  let W : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
    { toFun := x.W (y,t), map_add' := x.W_add (y,t), map_smul' := x.W_smul (y,t) }
  have hw : LinearMap.toMatrix e e W = Matrix.diagonal κ := by
    ext i j
    simp only [W, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  change 0 < LinearMap.det W
  rw [← LinearMap.det_toMatrix e W, hw, Matrix.det_diagonal, Fin.prod_univ_three]
  exact mul_pos (mul_pos (hκ 0) (hκ 1)) (hκ 2)

/-- A solution of (1.1) with f = det W has the speed data required by Theorem 1.1.
Since the weight is one the auxiliary variable s can be taken constant. -/
def ofDetSpeed (x : NormalStaticFlow I M gN) (hn : Module.finrank ℝ E = 3)
    (hflat : IsFlatMetric gN)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t) :
    CurvatureSpeedFlow I M gN 3 where
  toNormalStaticFlow := x
  hn := hn
  F := gaussCurv3DRootOp
  hF_pos := fun κ hκ => by
    rw [gaussCurv3DRootOp_Φ]
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos (hκ 0) (hκ 1)) (hκ 2)) _
  hF_mono := root_partial_pos
  hF_hom := root_homogeneous
  p_exp := 3
  hp_ne := by norm_num
  φ := fun _ => 1
  s_fn := fun _ => 0
  hφ_sm := fun _ _ => contDiffAt_const
  hs_sm := contMDiff_const
  hφ_pos := fun _ _ => one_pos
  ψ := fun _ => 1
  hψ_sm := contMDiff_const
  hψ_pos := fun _ => one_pos
  hf_eq := by
    intro y t ht B W
    rw [gaussCurv3DRootOp_val_eq_det, LinearMap.det_toMatrix,
      realSgn_pos_of_pos (by norm_num : (0 : ℝ) < 3), one_mul, one_mul, one_mul]
    change x.f y t = (gaussCurvature x y t ^ (1 / 3 : ℝ)) ^ (3 : ℝ)
    rw [hspeed y t ht, ← Real.rpow_mul (gaussCurvature_pos x hn y ht).le]
    norm_num
  hRm_grad_weight := fun _ _ => hflat _ _ _ _ _

omit [BoundarylessManifold I M] in
theorem ofDetSpeed_isGaussFlow (x : NormalStaticFlow I M gN) (hn : Module.finrank ℝ E = 3)
    (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t) :
    IsGaussFlow (ofDetSpeed x hn hflat hspeed) :=
  ⟨hflat, hσ, rfl, rfl, rfl, rfl⟩

omit [T2Space M] [BoundarylessManifold I M] in
/-- With p = 3 the speed is the product of the three principal curvatures. -/
theorem PrincipalFrame.speed_eq (b : PrincipalFrame fl y ht) (h : IsGaussFlow fl) :
    fl.f y t = b.K := by
  have hw : fl.WMat y t b.e = Matrix.diagonal b.κ := by
    ext i j
    simp only [CurvatureSpeedFlow.WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk,
      AddHom.coe_mk, b.eig j, map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [fl.hf_eq_basis ht b.e, hw, h.root, gaussCurv3DRootOp.val_diagonal, gaussCurv3DRootOp_Φ,
    h.degree, h.weight, h.isotropic, realSgn_pos_of_pos (by norm_num : (0 : ℝ) < 3),
    one_mul, one_mul, one_mul]
  change (b.K ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = b.K
  rw [← Real.rpow_mul b.K_pos.le]
  norm_num

omit [BoundarylessManifold I M] in
/-- At fixed normal-static coordinates, the metric rate differs from 2c by the
Lie derivative in the direction −grad_h f. -/
theorem PrincipalFrame.xcf_metric (b : PrincipalFrame fl y ht) (h : IsGaussFlow fl)
    (i j : Fin 3) :
    deriv (fun s => gN (fl.x (y,s)) (fl.dx (y,s) (b.e i)) (fl.dx (y,s) (b.e j))) t +
      fl.gMetric t ht y (fl.cov t ht (fun z => fl.V_field z t) y (b.e i)) (b.e j) +
      fl.gMetric t ht y (b.e i) (fl.cov t ht (fun z => fl.V_field z t) y (b.e j)) =
    2 * cross (einstein (fl.gMetric t ht) b.e) i j := by
  rw [fl.lemma_3_2_eq_3_4 (p := (y,t)) ht, fl.A_eq (p := (y,t)) ht,
    fl.A_eq (p := (y,t)) ht, h.lorentz, b.speed_eq h, b.cross_eq h.flat h.lorentz]
  simp only [map_add, FunLike.coe_add, Pi.add_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [fl.g_W_eq_h (p := (y,t)) ht, ← fl.g_W_symm (p := (y,t)) ht,
    fl.g_W_eq_h (p := (y,t)) ht]
  ring

/-- The square root of the intrinsic Einstein determinant at each time slice. -/
def einsteinSpeed (fl : CurvatureSpeedFlow I M gN 3) (y : M) (t : ℝ) : ℝ :=
  if ht : t ∈ Ioo 0 fl.T then
    Real.sqrt (einstein (fl.gMetric t ht) (principalFrame fl y ht).e).det
  else 0

omit [BoundarylessManifold I M] in
theorem einsteinSpeed_eq (h : IsGaussFlow fl) (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    einsteinSpeed fl y t = fl.f y t := by
  let b := principalFrame fl y ht
  rw [einsteinSpeed, dite_eq_left ht, b.det_einstein h.flat h.lorentz, Real.sqrt_sq b.K_pos.le,
    b.speed_eq h]

/-- Standard labels solve the time-dependent ODE generated by grad_h f. -/
structure StandardLabels (fl : CurvatureSpeedFlow I M gN 3) where
  Φ : ℝ → M ≃ₘ^(⊤ : ℕ∞)⟮I, I⟯ M
  velocity : ∀ (z : M) (s : ℝ), s ∈ Ioo 0 fl.T →
    HasMFDerivAt 𝓘(ℝ) I (fun r => Φ r z) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fl.V_field (Φ s z) s))

/-- On a closed manifold the ODE gives global diffeomorphisms. -/
def compactLabels [CompactSpace M] (fl : CurvatureSpeedFlow I M gN 3) (s₀ : ℝ) :
    StandardLabels fl := by
  let V : ℝ → (y : M) → TangentSpace I y := fun s z => fl.V_field z s
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) :=
    (fl.hV_sm.comp (contMDiff_snd.prodMk contMDiff_fst)).of_le (by simp)
  have hc := TauCeti.isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    (I := I) (hsm.of_le (by simp))
  refine ⟨fun s => TauCeti.timeDependentFlowDiffeomorph hc le_top hsm s₀ s, ?_⟩
  intro z s _
  exact TauCeti.hasMFDerivAt_timeDependentFlowOf (hsm.of_le (by simp))
    (TauCeti.mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _))

/-- Standard labels on a covering manifold with compact representatives.
The speed and the second fundamental form determine the vector field. -/
def cocompactLabels (fl : CurvatureSpeedFlow I M gN 3) {D : Set M}
    (hD : fl.CompactRepresentatives D) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 fl.T) :
    StandardLabels fl :=
  ⟨(hD.standardParam hs₀).φ, (hD.standardParam hs₀).ode⟩

namespace StandardLabels

variable (L : StandardLabels fl)

omit [BoundarylessManifold I M] in
/-- Velocity of the induced reparametrized immersion. -/
theorem normal_velocity (h : IsGaussFlow fl) (z : M) (ht : t ∈ Ioo 0 fl.T) :
    curveVelocity IN (fun s => fl.x (L.Φ s z, s)) t =
      einsteinSpeed fl (L.Φ t z) t • fl.ν (L.Φ t z, t) := by
  let p := (L.Φ t z, t)
  have hpair := (L.velocity z t ht).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) t)
  have hcomp := (HasMFDerivAt.comp (f := fun s : ℝ => (L.Φ s z, s)) (g := fl.x)
    t (fl.hx_sm.mdifferentiable (by simp) p).hasMFDerivAt hpair).mfderiv
  have he : curveVelocity IN (fun s => fl.x (L.Φ s z, s)) t =
      mfderiv (I.prod 𝓘(ℝ)) IN fl.x p (fl.V_field p.1 t, (1 : ℝ)) := by
    unfold curveVelocity curveVelocityWithin
    rw [mfderivWithin_univ]
    change mfderiv 𝓘(ℝ) IN (fl.x ∘ fun s : ℝ => (L.Φ s z, s)) t (1 : ℝ) = _
    rw [hcomp]
    change mfderiv (I.prod 𝓘(ℝ)) IN fl.x p
      (((1 : ℝ →L[ℝ] ℝ).smulRight (fl.V_field p.1 t) (1 : ℝ)), (1 : ℝ)) = _
    congr 1
    exact Prod.ext (one_smul ℝ _) rfl
  let vv : TangentSpace (I.prod 𝓘(ℝ)) p := (fl.V_field p.1 t, (0 : ℝ))
  have hs : ((fl.V_field p.1 t, (1 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      dtField I p + vv :=
    Prod.ext (zero_add _).symm (add_zero _).symm
  rw [he, hs, map_add, fl.hflow p ht, sub_add_cancel, h.lorentz,
    neg_neg, one_mul, einsteinSpeed_eq h _ ht]

/-- The standard-coordinate scalar in (6.1). -/
def speed (z : M) (s : ℝ) : ℝ := einsteinSpeed fl (L.Φ s z) s

/-- The orthonormal frame in standard labels is transported by the inverse of dΦ. -/
def frame (z : M) (ht : t ∈ Ioo 0 fl.T) (i : Fin 3) : TangentSpace I z :=
  ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).symm
    ((principalFrame fl (L.Φ t z) ht).e i)

omit [BoundarylessManifold I M] in
theorem speed_deriv (h : IsGaussFlow fl) (z : M) (ht : t ∈ Ioo 0 fl.T) :
    deriv (L.speed z) t =
      deriv (fl.f (L.Φ t z)) t +
        mvfderiv I (fun y => fl.f y t) (L.Φ t z) (fl.V_field (L.Φ t z) t) := by
  have hev : L.speed z =ᶠ[𝓝 t] fun s => fl.f (L.Φ s z) s :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => einsteinSpeed_eq h _ hs
  have hd := hasDerivAt_prod_curve I fl.hf_sm (L.velocity z t ht).mdifferentiableAt
  have hv : curveVelocity I (fun s => L.Φ s z) t = fl.V_field (L.Φ t z) t := by
    unfold curveVelocity curveVelocityWithin
    rw [mfderivWithin_univ, (L.velocity z t ht).mfderiv]
    exact one_smul ℝ _
  rw [hev.deriv_eq, hd.deriv, hv]

omit [BoundarylessManifold I M] in
theorem speed_gradient (h : IsGaussFlow fl) (z : M) (ht : t ∈ Ioo 0 fl.T) (i : Fin 3) :
    mvfderiv I (fun q => L.speed q t) z (L.frame z ht i) =
    mvfderiv I (fun y => fl.f y t) (L.Φ t z) ((principalFrame fl (L.Φ t z) ht).e i) := by
  have he : (fun q => L.speed q t) = (fun y => fl.f y t) ∘ L.Φ t :=
    funext fun _ => einsteinSpeed_eq h _ ht
  have hfd : MDifferentiableAt I 𝓘(ℝ) (fun y => fl.f y t) (L.Φ t z) :=
    (fl.hf_sm.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
  rw [he, mvfderiv_comp_apply z hfd ((L.Φ t).mdifferentiable (by simp) z)]
  congr 1
  exact ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _

end StandardLabels

/-- Equation (6.1) in standard labels. Here L.speed is √det E, and the sum in
contract is E^{ij}∇ᵢ(√det E)∇ⱼ(√det E). The compact set D may be a fundamental
domain. The realization by an expanding Gauss curvature flow is the geometric
input for which the paper cites Buckland's uniqueness theorem. -/
theorem eq_6_1 (h : IsGaussFlow fl) (L : StandardLabels fl)
    {D : Set M} (hD : IsCompact D)
    (hfund : ∀ x : M, ∀ s ∈ Ioo 0 fl.T, ∃ y ∈ D, fl.u x s = fl.u y s)
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    0 ≤ deriv (L.speed z) t -
        1 / L.speed z t * contract
          (einstein (fl.gMetric t ht) (principalFrame fl (L.Φ t z) ht).e)
          (fun i => mvfderiv I (fun q => L.speed q t) z (L.frame z ht i)) +
      3 / (4 * t) * L.speed z t := by
  let b := principalFrame fl (L.Φ t z) ht
  have hconc : ConcaveOn ℝ (posCone 3) fl.F.dualΦ := by
    rw [h.root]
    exact gaussCurv3DRootOp_invConcave
  have h11 := fl.theorem_1_1_speed_form_gt_neg1 h.flat hD hfund (Or.inr h.weight)
    (by intro x s _; simp [h.weight])
    (by intro x s _; simp [h.weight])
    (by rw [h.degree]; norm_num) hconc (L.Φ t z) t ht
  rw [h.degree, show (3 : ℝ) + 1 = 4 by norm_num] at h11
  have hs : L.speed z t = b.K := (einsteinSpeed_eq h _ ht).trans (b.speed_eq h)
  have hc := b.gradient_correction h.flat h.lorentz
  rw [← hs] at hc
  rw [L.speed_deriv h z ht, funext (L.speed_gradient h z ht), hc, add_sub_cancel_right,
    hs, ← b.speed_eq h]
  exact h11

/-- On a closed hypersurface the standard diffeomorphisms and the compact
fundamental set used in (6.1) are obtained without additional hypotheses. -/
theorem eq_6_1_compact [CompactSpace M] (h : IsGaussFlow fl) (s₀ : ℝ)
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    let L := compactLabels fl s₀
    0 ≤ deriv (L.speed z) t -
        1 / L.speed z t * contract
          (einstein (fl.gMetric t ht) (principalFrame fl (L.Φ t z) ht).e)
          (fun i => mvfderiv I (fun q => L.speed q t) z (L.frame z ht i)) +
      3 / (4 * t) * L.speed z t :=
  eq_6_1 h (compactLabels fl s₀) isCompact_univ
    (fun x _ _ => ⟨x, mem_univ x, rfl⟩) z ht

/-- Equation (6.1) on a covering manifold. Compact representatives for the
symmetries of f and h give both the change of labels and the extrema of u. -/
theorem eq_6_1_cocompact (h : IsGaussFlow fl) {D : Set M}
    (hD : fl.CompactRepresentatives D) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 fl.T)
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    let L := cocompactLabels fl hD hs₀
    0 ≤ deriv (L.speed z) t -
        1 / L.speed z t * contract
          (einstein (fl.gMetric t ht) (principalFrame fl (L.Φ t z) ht).e)
          (fun i => mvfderiv I (fun q => L.speed q t) z (L.frame z ht i)) +
      3 / (4 * t) * L.speed z t :=
  eq_6_1 h (cocompactLabels fl hD hs₀) hD.compact hD.fundamental z ht

namespace StandardLabels

variable (L : StandardLabels fl)

/-- The graph of the change of labels in space-time. -/
def graph (p : M × ℝ) : M × ℝ := (L.Φ p.2 p.1, p.2)

/-- Joint smoothness is only needed on the open time interval of the flow. -/
def SmoothInterior : Prop :=
  ∀ p : M × ℝ, p.2 ∈ Ioo 0 fl.T →
    ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ L.graph p

theorem graph_cocompact_smooth (fl : CurvatureSpeedFlow I M gN 3) {D : Set M}
    (hD : fl.CompactRepresentatives D) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 fl.T) :
    (cocompactLabels fl hD hs₀).SmoothInterior :=
  fun p hp => (hD.standardParam_smooth hs₀ (p := p) hp).prodMk contMDiffAt_snd

theorem graph_compact_smooth [CompactSpace M] (fl : CurvatureSpeedFlow I M gN 3) (s₀ : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (compactLabels fl s₀).graph := by
  let V : ℝ → (y : M) → TangentSpace I y := fun s z => fl.V_field z s
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) :=
    (fl.hV_sm.comp (contMDiff_snd.prodMk contMDiff_fst)).of_le (by simp)
  have hc := TauCeti.isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    (I := I) (hsm.of_le (by simp))
  exact ((TauCeti.contMDiff_timeDependentFlowOf hc le_top hsm).comp
    (((contMDiff_const (c := s₀)).prodMk contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd

/-- Immersion in standard labels. -/
def immersion : M × ℝ → N := fl.x ∘ L.graph

/-- Its spatial differential. -/
def dx (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace IN (L.immersion p) :=
  mfderiv (I.prod 𝓘(ℝ)) IN L.immersion p (v, (0 : ℝ))

/-- The spatial differential of the label diffeomorphism. -/
def dΦ (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace I (L.graph p).1 :=
  mfderiv I I (L.Φ p.2) p.1 v

/-- Induced metric in standard labels. -/
def metric (p : M × ℝ) (v w : TangentSpace I p.1) : ℝ :=
  gN (L.immersion p) (L.dx p v) (L.dx p w)

variable (hs : L.SmoothInterior)

include hs in
omit [T2Space M] [BoundarylessManifold I M] in
private lemma graph_spatial (p : M × ℝ) (hp : p.2 ∈ Ioo 0 fl.T) (v : TangentSpace I p.1) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) L.graph p (v, (0 : ℝ)) = (L.dΦ p v, (0 : ℝ)) := by
  have hι : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (y, p.2)) p.1
      ((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
        (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2)) :=
    (hasMFDerivAt_id (I := I) p.1).prodMk (hasMFDerivAt_const p.2 p.1)
  have hsp : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (L.Φ p.2 y,p.2)) p.1
      ((mfderiv I I (L.Φ p.2) p.1).prod
        (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2)) :=
    ((L.Φ p.2).mdifferentiable (by simp) p.1).hasMFDerivAt.prodMk
    (hasMFDerivAt_const p.2 p.1)
  have hcomp := (HasMFDerivAt.comp (f := fun z : M => (z,p.2)) (g := L.graph) p.1
    ((hs p hp).mdifferentiableAt (by simp)).hasMFDerivAt hι)
  exact congrArg (fun A => A v) (hcomp.mfderiv.symm.trans hsp.mfderiv)

include hs in
omit [T2Space M] [BoundarylessManifold I M] in
theorem dx_eq (p : M × ℝ) (hp : p.2 ∈ Ioo 0 fl.T) (v : TangentSpace I p.1) :
    L.dx p v = fl.dx (L.graph p) (L.dΦ p v) := by
  unfold dx immersion
  erw [mfderiv_comp_apply _ (fl.hx_sm.mdifferentiable (by simp) (L.graph p))
    ((hs p hp).mdifferentiableAt (by simp)), L.graph_spatial hs p hp v]
  rfl

include hs in
omit [BoundarylessManifold I M] in
private lemma time_eq (h : IsGaussFlow fl) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    mfderiv (I.prod 𝓘(ℝ)) IN L.immersion p (dtField I p) =
      fl.f (L.graph p).1 p.2 • fl.ν (L.graph p) := by
  have htime : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ => (p.1, s)) p.2
      ((0 : TangentSpace 𝓘(ℝ) p.2 →L[ℝ] TangentSpace I p.1).prod
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) p.2))) :=
    (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) p.2)
  have hcomp := congrArg (fun A => A (1 : ℝ))
    (HasMFDerivAt.comp (f := fun s : ℝ => (p.1,s)) (g := L.immersion) p.2
      (((fl.hx_sm (L.graph p)).comp p (hs p hp)).mdifferentiableAt (by simp)).hasMFDerivAt htime).mfderiv
  have hv := L.normal_velocity h p.1 hp
  rw [curveVelocity_apply, einsteinSpeed_eq h _ hp] at hv
  exact hcomp.symm.trans hv

include hs in
omit [BoundarylessManifold I M] in
private lemma tangential_rate (h : IsGaussFlow fl) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (w : TangentSpace I p.1) :
    gN (L.immersion p)
      (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) L.immersion
        (fun q => L.dx q (X q.1)) p (dtField I p)) (L.dx p w) =
    fl.f (L.graph p).1 p.2 * fl.h (L.graph p) (L.dΦ p (X p.1)) (L.dΦ p w) := by
  have hι : ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ L.immersion p :=
    (fl.hx_sm (L.graph p)).comp p (hs p hp)
  have htor : gN.leviCivitaConnection.IsTorsionFree := gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv htor
    (hι.of_le (by simp)) ((contMDiff_dtField I).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
  rw [mlieBracket_dtField_liftField I hX p, map_zero] at hcomm
  let U := fun q => mfderiv (I.prod 𝓘(ℝ)) IN L.immersion q (dtField I q)
  let n : ∀ q : M × ℝ, TangentSpace IN (L.immersion q) := fun q => fl.ν (L.graph q)
  let f := fun q : M × ℝ => fl.f (L.graph q).1 (L.graph q).2
  have hev : U =ᶠ[𝓝 p] fun q => f q • n q := by
    have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Ioo 0 fl.T :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
    filter_upwards [hmem] with q hq
    exact L.time_eq hs h hq
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (L.immersion p)
  have hn := mdifferentiableAt_sectionCoord L.immersion n
    (((fl.hν_sm (L.graph p)).comp p (hs p hp)).mdifferentiableAt (by simp)) he
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) f p :=
    ((fl.hf_sm (L.graph p)).comp p (hs p hp)).mdifferentiableAt (by simp)
  have hν := mdifferentiableAt_sectionCoord fl.x fl.ν
    (fl.hν_sm.mdifferentiable (by simp) (L.graph p)) he
  have hnc := gN.leviCivitaConnection.alongMap_comp (f := fl.x) (V := fl.ν) (g := L.graph)
    ((hs p hp).mdifferentiableAt (by simp)) (fl.hx_sm.mdifferentiable (by simp) (L.graph p)) hν
  have hd : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) L.immersion n p (liftField I X p) =
      fl.Dx fl.ν (L.graph p) (L.dΦ p (X p.1)) := by
    have hh := congrArg (fun A => A (liftField I X p)) hnc
    erw [ContinuousLinearMap.comp_apply, show liftField I X p = (X p.1, (0 : ℝ)) from rfl,
      L.graph_spatial hs p hp (X p.1)] at hh
    exact hh
  have hdt : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) L.immersion
        (fun q => L.dx q (X q.1)) p (dtField I p) =
      gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) L.immersion U p (liftField I X p) :=
    sub_eq_zero.mp hcomm
  rw [hdt, gN.leviCivitaConnection.alongMap_congr L.immersion U hev,
    gN.leviCivitaConnection.alongMap_fun_smul L.immersion n f hf hn]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, hd, map_add, map_smul, smul_eq_mul]
  have hzero : gN (L.immersion p) (n p) (L.dx p w) = 0 := by
    rw [L.dx_eq hs p hp]
    exact fl.gN_ν_dx (p := L.graph p) hp _
  erw [hzero, mul_zero, add_zero, L.dx_eq hs p hp, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

include hs in
omit [BoundarylessManifold I M] in
/-- The rate of the metric in standard coordinates is 2Kh. -/
theorem metric_deriv (h : IsGaussFlow fl) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    (v w : TangentSpace I p.1) :
    deriv (fun s => L.metric (p.1,s) v w) p.2 =
      2 * fl.f (L.graph p).1 p.2 * fl.h (L.graph p) (L.dΦ p v) (L.dΦ p w) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hι : ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ L.immersion p :=
    (fl.hx_sm (L.graph p)).comp p (hs p hp)
  have hd {Z : ∀ y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
        (fun q => TotalSpace.mk' EN (L.immersion q) (L.dx q (Z q.1))) p :=
    (hι.contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) p (liftField I Z p))
      (m := ∞) (by simp)).comp p (contMDiff_liftField I hZ p)
  have hmd := nondeg_mdifferentiableAt_alongMap gN (hι.mdifferentiableAt (by simp))
    ((hd hX).mdifferentiableAt (by simp)) ((hd hY).mdifferentiableAt (by simp))
  have hpv := nondeg_mvfderiv_alongMap gN (hι.mdifferentiableAt (by simp))
    ((hd hX).mdifferentiableAt (by simp)) ((hd hY).mdifferentiableAt (by simp)) (dtField I p)
  rw [mvfderiv_prod_dtField I hmd, gN.apply_comm (L.immersion p) (L.dx p (X p.1)),
    L.tangential_rate hs h hp hX, L.tangential_rate hs h hp hY,
    fl.h_symm (p := L.graph p) hp (L.dΦ p (Y p.1))] at hpv
  exact hpv.trans (by ring)

include hs in
omit [BoundarylessManifold I M] in
/-- In an orthonormal frame transported to the standard labels, the induced
metric solves the cross curvature flow equation ∂ₜgᵢⱼ = 2cᵢⱼ. -/
theorem xcf (h : IsGaussFlow fl) (z : M) (ht : t ∈ Ioo 0 fl.T) (i j : Fin 3) :
    deriv (fun s => L.metric (z,s) (L.frame z ht i) (L.frame z ht j)) t =
      2 * cross (einstein (fl.gMetric t ht) (principalFrame fl (L.Φ t z) ht).e) i j := by
  let b := principalFrame fl (L.Φ t z) ht
  have he (k : Fin 3) : L.dΦ (z,t) (L.frame z ht k) = b.e k :=
    ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _
  rw [L.metric_deriv hs h (p := (z,t)) ht, he, he, b.cross_eq h.flat h.lorentz]
  change 2 * fl.f (L.Φ t z) t * fl.h (L.Φ t z,t) (b.e i) (b.e j) = _
  rw [b.speed_eq h]
  ring

end StandardLabels

/-! ## Intrinsic formulation and the use of uniqueness -/

/-- In three dimensions det c = (det E)². -/
lemma det_cross (A : Matrix (Fin 3) (Fin 3) ℝ) : (cross A).det = A.det ^ 2 := by
  rw [cross, Matrix.det_smul, Fintype.card_fin]
  by_cases ha : A.det = 0
  · simp [ha]
  have hi := Matrix.det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr ha)
  calc A.det ^ 3 * A⁻¹.det = A.det ^ 2 * (A⁻¹.det * A.det) := by ring
    _ = _ := by rw [hi, mul_one]

/-- The positive sign of one diagonal component removes the sign ambiguity
in recovering the Einstein tensor from the cross curvature tensor. -/
lemma eq_of_cross_eq {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : 0 < A 0 0) (hB : 0 < B 0 0) (hdet : 0 < B.det)
    (hc : cross A = cross B) : A = B := by
  have hd : A.det ^ 2 = B.det ^ 2 := by rw [← det_cross, ← det_cross, hc]
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz] at hd
    nlinarith)
  have hb : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have he : A.det • B = B.det • A := by
    calc A.det • B = A * cross A * B := by
            rw [cross, Matrix.mul_smul, Matrix.mul_nonsing_inv A ha, Matrix.smul_mul, Matrix.one_mul]
      _ = A * cross B * B := by rw [hc]
      _ = B.det • A := by
            rw [Matrix.mul_assoc, cross, Matrix.smul_mul, Matrix.nonsing_inv_mul B hb,
              Matrix.mul_smul, Matrix.mul_one]
  have hscalar : A.det * B 0 0 = B.det * A 0 0 :=
    congrArg (fun C : Matrix (Fin 3) (Fin 3) ℝ => C 0 0) he
  have hpos : 0 < A.det := pos_of_mul_pos_left (hscalar.symm ▸ mul_pos hdet hA) hB.le
  have hdet_eq : A.det = B.det := by nlinarith
  ext i j
  have hij : A.det * B i j = B.det * A i j :=
    congrArg (fun C : Matrix (Fin 3) (Fin 3) ℝ => C i j) he
  rw [hdet_eq] at hij
  exact mul_left_cancel₀ hdet.ne' hij.symm

omit [BoundarylessManifold I M] in
/-- In dimension three E₁₁ is minus the sectional curvature of the plane
orthogonal to the first frame vector. -/
lemma einstein_first (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) (h : g y (e 0) (e 0) = 1) :
    einstein g e 0 0 = -nondegRm g y (e 1) (e 2) (e 2) (e 1) := by
  simp only [einstein, ricci, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    nondegRm_self_first, h]
  rw [nondegRm_pair_symm g y (e 1) (e 0), nondegRm_pair_symm g y (e 2) (e 0),
    nondegRm_pair_symm g y (e 2) (e 1)]
  ring

/-- Orthonormal frame at time t for an intrinsic metric. -/
def IsOrthonormal (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) : Prop :=
  ∀ i j, g y (e i) (e j) = if i = j then 1 else 0

/-- Negative sectional curvature and the intrinsic cross curvature flow equation
evaluated in all orthonormal frames, holding the vectors fixed in the time derivative. -/
structure IsCrossCurvatureFlow (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : ℝ) : Prop where
  negative : ∀ s ∈ Ioo 0 T, ∀ (z : M) (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)),
    IsOrthonormal (g s) e → nondegRm (g s) z (e 1) (e 2) (e 2) (e 1) < 0
  equation : ∀ s ∈ Ioo 0 T, ∀ (z : M) (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)),
    IsOrthonormal (g s) e → ∀ i j : Fin 3,
      deriv (fun r => g r z (e i) (e j)) s = 2 * cross (einstein (g s) e) i j

namespace StandardLabels

variable (L : StandardLabels fl)

/-- A basis of the tangent space at a fixed standard label. -/
def basis (z : M) (ht : t ∈ Ioo 0 fl.T) : Module.Basis (Fin 3) ℝ (TangentSpace I z) :=
  (principalFrame fl (L.Φ t z) ht).e.map
    ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).symm.toLinearEquiv

omit [BoundarylessManifold I M] in
lemma basis_apply (z : M) (ht : t ∈ Ioo 0 fl.T) (i : Fin 3) :
    L.basis z ht i = L.frame z ht i := by
  rw [basis, Module.Basis.map_apply]
  rfl

variable (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The metric identification used in §6 after applying uniqueness to
the metric induced by Gauss curvature flow. Only this identification
is needed. No time derivative or Harnack inequality is assumed here. -/
def RealizesMetric : Prop :=
  ∀ s ∈ Ioo 0 fl.T, ∀ (z : M) (v w : TangentSpace I z), g s z v w = L.metric (z,s) v w

omit [BoundarylessManifold I M] in
lemma basis_orthonormal (hs : L.SmoothInterior)
    (hr : L.RealizesMetric g) (z : M) (ht : t ∈ Ioo 0 fl.T) :
    IsOrthonormal (g t) (L.basis z ht) := by
  let b := principalFrame fl (L.Φ t z) ht
  have he (k : Fin 3) : L.dΦ (z,t) (L.frame z ht k) = b.e k :=
    ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _
  intro i j
  rw [hr t ht, L.basis_apply, L.basis_apply, metric, L.dx_eq hs (z,t) ht, L.dx_eq hs (z,t) ht, he, he]
  exact (fl.gN_dx_dx (p := (L.Φ t z,t)) ht (b.e i) (b.e j)).trans (b.orth _ _)

omit [BoundarylessManifold I M] in
theorem einstein_standard (h : IsGaussFlow fl)
    (hs : L.SmoothInterior)
    (hx : IsCrossCurvatureFlow g fl.T) (hr : L.RealizesMetric g) (z : M)
    (ht : t ∈ Ioo 0 fl.T) :
    einstein (g t) (L.basis z ht) =
      einstein (fl.gMetric t ht) (principalFrame fl (L.Φ t z) ht).e := by
  let b := principalFrame fl (L.Φ t z) ht
  have ho := L.basis_orthonormal g hs hr z ht
  apply eq_of_cross_eq
  · rw [einstein_first _ _ (by simpa using ho 0 0)]
    exact neg_pos.mpr (hx.negative t ht z _ ho)
  · rw [b.einstein_eq h.flat h.lorentz, Matrix.diagonal_apply_eq]
    exact div_pos b.K_pos (b.pos 0)
  · rw [b.det_einstein h.flat h.lorentz]
    exact sq_pos_of_pos b.K_pos
  · ext i j
    have hev : (fun r => g r z (L.basis z ht i) (L.basis z ht j)) =ᶠ[𝓝 t]
        fun r => L.metric (z,r) (L.frame z ht i) (L.frame z ht j) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr'
      rw [hr r hr', L.basis_apply, L.basis_apply]
    have he := hx.equation t ht z _ ho i j
    rw [hev.deriv_eq, L.xcf hs h z ht i j] at he
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he.symm

/-- The scalar √det E computed from the intrinsic metric in the standard frame. -/
def intrinsicSpeed (z : M) (t : ℝ) : ℝ :=
  if ht : t ∈ Ioo 0 fl.T then Real.sqrt (einstein (g t) (L.basis z ht)).det else 0

/-- Equation (6.1) for the intrinsic flow, using only equality of the metrics
from the extrinsic realization. -/
theorem eq_6_1_intrinsic (h : IsGaussFlow fl)
    (hs : L.SmoothInterior)
    (hx : IsCrossCurvatureFlow g fl.T) (hr : L.RealizesMetric g)
    {D : Set M} (hD : IsCompact D)
    (hfund : ∀ x : M, ∀ s ∈ Ioo 0 fl.T, ∃ y ∈ D, fl.u x s = fl.u y s)
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t := by
  have he : L.intrinsicSpeed g = L.speed := by
    funext y s
    by_cases hst : s ∈ Ioo 0 fl.T
    · simp only [intrinsicSpeed, speed, einsteinSpeed, dite_eq_left hst,
        L.einstein_standard g h hs hx hr y hst]
    · simp [intrinsicSpeed, speed, einsteinSpeed, hst]
  simp only [he, L.einstein_standard g h hs hx hr z ht, L.basis_apply]
  exact eq_6_1 h L hD hfund z ht

end StandardLabels

/-- For a closed manifold, it suffices to realize the intrinsic flow by a
solution of (1.1) with speed det W. The determinant, degree, weights, inverse
concavity, and change of labels are all handled by the preceding results. -/
theorem eq_6_1_detSpeed [CompactSpace M] (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hx : IsCrossCurvatureFlow g x.T) (s₀ : ℝ)
    (hr : (compactLabels (ofDetSpeed x hn hflat hspeed) s₀).RealizesMetric g)
    (z : M) (ht : t ∈ Ioo 0 x.T) :
    let L := compactLabels (ofDetSpeed x hn hflat hspeed) s₀
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t :=
  StandardLabels.eq_6_1_intrinsic _ g (ofDetSpeed_isGaussFlow x hn hflat hσ hspeed)
    (fun p _ => StandardLabels.graph_compact_smooth _ s₀ p) hx hr isCompact_univ
    (fun z _ _ => ⟨z, mem_univ z, rfl⟩) z ht

/-- For compact representatives the label flow exists throughout (0,T).
The metric identification therefore suffices for the intrinsic inequality. -/
theorem eq_6_1_intrinsic_cocompact (h : IsGaussFlow fl) {D : Set M}
    (hD : fl.CompactRepresentatives D) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 fl.T)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hx : IsCrossCurvatureFlow g fl.T) (hr : (cocompactLabels fl hD hs₀).RealizesMetric g)
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    let L := cocompactLabels fl hD hs₀
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t :=
  StandardLabels.eq_6_1_intrinsic _ g h (StandardLabels.graph_cocompact_smooth fl hD hs₀)
    hx hr hD.compact hD.fundamental z ht

/-- Equation (6.1) for an intrinsic flow realized on a covering manifold by
a spacelike solution of (1.1) with speed det W. -/
theorem eq_6_1_detSpeed_cocompact (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    {D : Set M} (hD : x.CompactRepresentatives D) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 x.T)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hx : IsCrossCurvatureFlow g x.T)
    (hr : (cocompactLabels (ofDetSpeed x hn hflat hspeed) hD hs₀).RealizesMetric g)
    (z : M) (ht : t ∈ Ioo 0 x.T) :
    let L := cocompactLabels (ofDetSpeed x hn hflat hspeed) hD hs₀
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t :=
  eq_6_1_intrinsic_cocompact (ofDetSpeed_isGaussFlow x hn hflat hσ hspeed)
    hD hs₀ g hx hr z ht

end CrossCurvature
end HarnackFlows
