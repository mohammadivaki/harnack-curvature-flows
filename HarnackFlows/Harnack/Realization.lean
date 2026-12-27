import HarnackFlows.Harnack.CrossCurvature
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

/-!
# Realization by Gauss curvature flow in Section 6

The Gauss equation identifies the Einstein tensor of the induced metric
in any orthonormal frame. Thus in standard labels the induced metric solves
the intrinsic cross curvature flow equation. See Bryan, Ivaki and Scheuer,
*Negatively Curved Three-Manifolds*, Lemma 3.4.4. On a covering the metric
must first descend to the closed base. Theorem 3.4.5 in the chapter and
Kotschwar, *An energy approach to uniqueness for higher-order geometric
flows*, Theorem 15, concern the closed base. The direct proof in
`HarnackFlows.Intrinsic.CrossCurvature` does not use this uniqueness step.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

/-- Naturality of the curvature four-tensor for a nondegenerate metric.
We apply TauCeti's naturality of the Levi-Civita connection twice. -/
theorem nondegRm_localIsometry
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {F : M → N}
    (h : g.IsLocalIsometry gN F) (z : M) (u v w q : TangentSpace I z) :
    nondegRm g z u v w q =
      nondegRm gN (F z) (mfderiv I IN F z u) (mfderiv I IN F z v)
        (mfderiv I IN F z w) (mfderiv I IN F z q) := by
  have := nondegLCContMDiff g
  have := nondegLCContMDiff gN
  have lift (a : TangentSpace I z) :
      ∃ V : ∀ y : N, TangentSpace IN y, CMDiff ∞ (T% V) ∧
        mpullback I IN F V z = a ∧ V (F z) = mfderiv I IN F z a := by
    obtain ⟨V, hV, he⟩ := exists_contMDiff_section_eq IN EN ∞ (mfderiv I IN F z a)
    refine ⟨V, hV, ?_, he⟩
    rw [mpullback_apply, he, (h.isInvertible_mfderiv z).inverse_apply_self]
  obtain ⟨X, hX, hx, hx'⟩ := lift u
  obtain ⟨Y, hY, hy, hy'⟩ := lift v
  obtain ⟨Z, hZ, hz, hz'⟩ := lift w
  have smooth {V : ∀ y : N, TangentSpace IN y} (hV : CMDiff ∞ (T% V)) :
      CMDiff ∞ (T% (mpullback I IN F V)) :=
    hV.mpullback_vectorField h.contMDiff h.isInvertible_mfderiv (by simp)
  have inner (V : ∀ y : N, TangentSpace IN y) :
      (fun x => g.leviCivitaConnection (mpullback I IN F Z) x (mpullback I IN F V x)) =
        mpullback I IN F (fun y => gN.leviCivitaConnection Z y (V y)) :=
    funext fun x => h.mpullback_apply_mpullback_of_isLeviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection gN.isLeviCivitaConnection_leviCivitaConnection
      (hZ.mdifferentiable (by simp) (F x))
  have hd {V : ∀ y : N, TangentSpace IN y} (hV : CMDiff ∞ (T% V)) :
      MDiffAt (T% (fun y => gN.leviCivitaConnection Z y (V y))) (F z) :=
    (gN.leviCivitaConnection.contMDiff_apply (n := ∞) hV (by simpa using hZ)).mdifferentiable
      (by simp) _
  have outer {V : ∀ y : N, TangentSpace IN y} (hV : MDiffAt (T% V) (F z))
      (a : TangentSpace I z) :=
    h.mfderiv_apply_mpullback_of_isLeviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection gN.isLeviCivitaConnection_leviCivitaConnection hV a
  have hb : mlieBracket I (mpullback I IN F X) (mpullback I IN F Y) z =
      mpullback I IN F (mlieBracket IN X Y) z := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold IN (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (mpullback_mlieBracket (hX.mdifferentiable (by simp) (F z))
      (hY.mdifferentiable (by simp) (F z)) h.contMDiff.contMDiffAt (by simp)).symm
  unfold nondegRm
  rw [← h.apply_mfderiv, ← hx', ← hy', ← hz',
    gN.leviCivitaConnection.curvatureTensor_apply _ hX hY hZ, ← hx, ← hy, ← hz,
    g.leviCivitaConnection.curvatureTensor_apply _ (smooth hX) (smooth hY) (smooth hZ),
    curvatureOperator_apply, curvatureOperator_apply, inner Y, inner X, hb,
    map_sub (mfderiv I IN F z), map_sub (mfderiv I IN F z),
    outer (hd hY), outer (hd hX), outer (hZ.mdifferentiable (by simp) (F z)),
    h.mfderiv_apply_mpullback, h.mfderiv_apply_mpullback, h.mfderiv_apply_mpullback]

/-- In dimension three the cross curvature of the adjugate of a nonsingular
matrix is the original matrix multiplied by its determinant. -/
theorem cross_adjugate (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.det ≠ 0) :
    cross A.adjugate = A.det • A := by
  have ha : IsUnit A.adjugate.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_adjugate]
    exact pow_ne_zero _ h)
  calc
    cross A.adjugate = A.adjugate.adjugate := by
      rw [cross, ← Matrix.one_mul A.adjugate.adjugate, ← Matrix.nonsing_inv_mul _ ha,
        Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = _ := by simp [Matrix.adjugate_adjugate']

/-- Contraction of the three-dimensional Gauss equation in an arbitrary
orthonormal basis. -/
theorem einstein_of_gauss {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {z : M} (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)) (ho : IsOrthonormal g e)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, A i j = A j i)
    (hr : ∀ i a j, nondegRm g z (e i) (e a) (e a) (e j) =
      -(A i j * A a a - A a j * A i a)) :
    einstein g e = A.adjugate := by
  unfold IsOrthonormal at ho
  ext i j
  simp only [einstein, ricci, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hr, ho,
    Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> norm_num [hs 1 0, hs 2 0, hs 2 1] <;> ring

variable [BoundarylessManifold I M]
  {fl : CurvatureSpeedFlow I M gN 3} {t : ℝ} {y : M}

omit [BoundarylessManifold I M] in
/-- The Weingarten matrix in any orthonormal frame equals the matrix of
the second fundamental form. -/
theorem WMat_of_orthonormal (ht : t ∈ Ioo 0 fl.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (ho : IsOrthonormal (fl.gMetric t ht) e) (i j : Fin 3) :
    fl.WMat y t e i j = fl.h (y,t) (e i) (e j) := by
  have he (v : TangentSpace I y) :
      fl.gMetric t ht y v (e i) = e.repr v i := by
    conv_lhs => rw [← e.sum_repr v]
    unfold IsOrthonormal at ho
    rw [map_sum]
    simp [map_smul, ho]
  rw [fl.h_symm (p := (y,t)) ht, ← fl.g_W_eq_h (p := (y,t)) ht, he, CurvatureSpeedFlow.WMat,
    LinearMap.toMatrix_apply]
  rfl

omit [BoundarylessManifold I M] in
/-- On a Gauss curvature flow the determinant of this matrix is the speed. -/
theorem det_WMat (h : IsGaussFlow fl) (ht : t ∈ Ioo 0 fl.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) :
    (fl.WMat y t e).det = fl.f y t := by
  have hd : (fl.WMat y t e).det = gaussCurvature fl.toNormalStaticFlow y t :=
    LinearMap.det_toMatrix e _
  rw [fl.hf_eq_basis ht e, h.root, gaussCurv3DRootOp_val_eq_det, h.degree,
    h.weight, h.isotropic, realSgn_pos_of_pos (by norm_num : (0 : ℝ) < 3),
    one_mul, one_mul, one_mul, hd, ← Real.rpow_mul
      (gaussCurvature_pos fl.toNormalStaticFlow fl.hn y ht).le]
  norm_num

omit [BoundarylessManifold I M] in
/-- The area determinant of the second fundamental form on the span of two
distinct basis vectors is positive by strict convexity. -/
theorem h_minor_pos (ht : t ∈ Ioo 0 fl.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) :
    0 < fl.h (y,t) (e 1) (e 1) * fl.h (y,t) (e 2) (e 2) -
      fl.h (y,t) (e 2) (e 1) * fl.h (y,t) (e 1) (e 2) := by
  let a := fl.h (y,t) (e 2) (e 2)
  let b := fl.h (y,t) (e 1) (e 2)
  have ha : 0 < a := fl.hh_pos (y,t) ht _ (e.ne_zero 2)
  have hv : a • e 1 - b • e 2 ≠ 0 := by
    intro he
    have hc := congrArg (fun v => e.repr v 1) he
    simp [map_smul] at hc
    exact ha.ne' hc
  have hh : 0 < fl.h (y,t) (a • e 1 - b • e 2) (a • e 1 - b • e 2) :=
    fl.hh_pos (y,t) ht _ hv
  have hsym := fl.h_symm (p := (y,t)) ht (e 2) (e 1)
  have hid : fl.h (y,t) (a • e 1 - b • e 2) (a • e 1 - b • e 2) =
      a * (fl.h (y,t) (e 1) (e 1) * fl.h (y,t) (e 2) (e 2) -
        fl.h (y,t) (e 2) (e 1) * fl.h (y,t) (e 1) (e 2)) := by
    have hw : fl.W (y,t) (a • e 1 - b • e 2) =
        a • fl.W (y,t) (e 1) - b • fl.W (y,t) (e 2) := by
      rw [sub_eq_add_neg, ← neg_smul, fl.W_add, fl.W_smul, fl.W_smul, neg_smul, sub_eq_add_neg]
    rw [← fl.g_W_eq_h (p := (y,t)) ht, hw]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, fl.g_W_eq_h (p := (y,t)) ht, hsym, a, b]
    ring
  exact pos_of_mul_pos_right (hid ▸ hh) ha.le

namespace StandardLabels

variable (L : StandardLabels fl)

/-- Pull the metric of the time slice back by the diffeomorphism of labels. -/
def inducedSlice (ht : t ∈ Ioo 0 fl.T) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨fun z =>
    (ContinuousLinearMap.precomp ℝ (mfderiv I I (L.Φ t) z)).comp
      (((fl.gMetric t ht) (L.Φ t z)).comp (mfderiv I I (L.Φ t) z)),
    fun z => contMDiffAt_bilinearForm_pullback (f := L.Φ t) (b := fl.gMetric t ht)
      ((fl.gMetric t ht).contMDiff _) ((L.Φ t).contMDiff.contMDiffAt.of_le (by simp))⟩
  symm z := ⟨fun v w => (fl.gMetric t ht).apply_comm _ _ _⟩
  nondegenerate z := by
    have hpos (v : TangentSpace I z) (hv : v ≠ 0) :
        0 < (fl.gMetric t ht) (L.Φ t z) (mfderiv I I (L.Φ t) z v)
          (mfderiv I I (L.Φ t) z v) :=
      fl.hg_pos t ht _ _ (fun he => hv (((L.Φ t).isInvertible_mfderiv
        (x := z) (by simp)).injective (he.trans (map_zero _).symm)))
    constructor <;> intro v h <;> by_contra hv <;> exact (hpos v hv).ne' (h v)

omit [T2Space M] [BoundarylessManifold I M] in
/-- The change of labels is an isometry at each positive time. -/
theorem induced_localIsometry (ht : t ∈ Ioo 0 fl.T) :
    (L.inducedSlice ht).IsLocalIsometry (fl.gMetric t ht) (L.Φ t) :=
  ⟨(L.Φ t).contMDiff, fun _ => (L.Φ t).isInvertible_mfderiv (by simp), fun _ _ _ => rfl⟩

omit [T2Space M] [BoundarylessManifold I M] in
/-- At every positive time the pullback is the first fundamental form of
the immersion in standard labels. -/
theorem inducedSlice_apply (hs : L.SmoothInterior) (ht : t ∈ Ioo 0 fl.T)
    (z : M) (v w : TangentSpace I z) :
    L.inducedSlice ht z v w = L.metric (z,t) v w := by
  rw [metric, L.dx_eq hs (z,t) ht, L.dx_eq hs (z,t) ht]
  exact (fl.gN_dx_dx (p := L.graph (z,t)) ht (L.dΦ (z,t) v) (L.dΦ (z,t) w)).symm

variable (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The pullback family with the prescribed initial value. Continuity at zero
is verified below using equality of the initial first fundamental forms. -/
def induced (t : ℝ) : ContMDiffNondegenerateMetric (I := I) (M := M) :=
  if ht : t ∈ Ioo 0 fl.T then L.inducedSlice ht else g₀

omit [T2Space M] [BoundarylessManifold I M] in
theorem induced_zero : L.induced g₀ 0 = g₀ := by simp [induced]

omit [T2Space M] [BoundarylessManifold I M] in
theorem induced_eq (ht : t ∈ Ioo 0 fl.T) : L.induced g₀ t = L.inducedSlice ht :=
  dite_eq_left ht

omit [T2Space M] [BoundarylessManifold I M] in
theorem induced_realizes (hs : L.SmoothInterior) : L.RealizesMetric (L.induced g₀) := by
  intro t ht z v w
  rw [L.induced_eq g₀ ht, L.inducedSlice_apply hs ht]

/-- Transport an arbitrary frame at the fixed label to the moving label. -/
def moveBasis (t : ℝ) {z : M} (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)) :
    Module.Basis (Fin 3) ℝ (TangentSpace I (L.Φ t z)) :=
  e.map ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv

omit [T2Space M] [BoundarylessManifold I M] in
lemma moveBasis_apply {z : M} (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)) (i : Fin 3) :
    L.moveBasis t e i = L.dΦ (z,t) (e i) := by
  rw [moveBasis, Module.Basis.map_apply]
  rfl

omit [T2Space M] [BoundarylessManifold I M] in
theorem moveBasis_orthonormal (ht : t ∈ Ioo 0 fl.T) {z : M}
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I z))
    (ho : IsOrthonormal (L.induced g₀ t) e) :
    IsOrthonormal (fl.gMetric t ht) (L.moveBasis t e) := by
  rw [L.induced_eq g₀ ht] at ho
  intro i j
  rw [L.moveBasis_apply, L.moveBasis_apply]
  exact ho i j

omit [BoundarylessManifold I M] in
/-- The Gauss equation in an arbitrary frame on the pullback manifold. -/
theorem induced_gauss (h : IsGaussFlow fl) (ht : t ∈ Ioo 0 fl.T)
    {z : M} (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)) (i a j : Fin 3) :
    let b := L.moveBasis t e
    let B := fun i j => fl.h (L.Φ t z,t) (b i) (b j)
    nondegRm (L.induced g₀ t) z (e i) (e a) (e a) (e j) =
      -(B i j * B a a - B a j * B i a) := by
  rw [L.induced_eq g₀ ht, nondegRm_localIsometry (L.induced_localIsometry ht),
    fl.gauss_equation_flat h.flat (p := (L.Φ t z,t)) ht, h.lorentz, neg_one_mul]
  simp only [L.moveBasis_apply]
  rfl

omit [BoundarylessManifold I M] in
/-- No cross curvature flow equation is used to compute this Einstein tensor. -/
theorem induced_einstein (h : IsGaussFlow fl) (ht : t ∈ Ioo 0 fl.T)
    {z : M} (e : Module.Basis (Fin 3) ℝ (TangentSpace I z))
    (ho : IsOrthonormal (L.induced g₀ t) e) :
    einstein (L.induced g₀ t) e = (fl.WMat (L.Φ t z) t (L.moveBasis t e)).adjugate := by
  have hw := WMat_of_orthonormal ht _ (L.moveBasis_orthonormal g₀ ht e ho)
  apply einstein_of_gauss e ho
  · intro i j
    rw [hw, hw, fl.h_symm (p := (L.Φ t z,t)) ht]
  · intro i a j
    rw [hw, hw, hw, hw]
    exact L.induced_gauss g₀ h ht e i a j

omit [BoundarylessManifold I M] in
/-- The pullback family has strictly negative sectional curvature and
solves the intrinsic cross curvature flow equation in every orthonormal
frame. This precedes any use of uniqueness. -/
theorem induced_xcf (h : IsGaussFlow fl) (hs : L.SmoothInterior) :
    IsCrossCurvatureFlow (L.induced g₀) fl.T where
  negative t ht z e _ := by
    rw [L.induced_gauss g₀ h ht e 1 2 1]
    exact neg_neg_of_pos (h_minor_pos ht (L.moveBasis t e))
  equation t ht z e ho i j := by
    have hev : (fun r => L.induced g₀ r z (e i) (e j)) =ᶠ[𝓝 t]
        fun r => L.metric (z,r) (e i) (e j) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact L.induced_realizes g₀ hs r hr z _ _
    have hb := L.moveBasis_orthonormal g₀ ht e ho
    have hd := det_WMat h ht (L.moveBasis t e)
    have hne : (fl.WMat (L.Φ t z) t (L.moveBasis t e)).det ≠ 0 := by
      rw [hd]; exact fl.hf_ne _ _ ht
    rw [hev.deriv_eq, L.metric_deriv hs h (p := (z,t)) ht, L.induced_einstein g₀ h ht e ho,
      cross_adjugate _ hne, Matrix.smul_apply, smul_eq_mul, hd, WMat_of_orthonormal ht _ hb,
      L.moveBasis_apply, L.moveBasis_apply, mul_assoc]
    rfl

end StandardLabels

/-- Smoothness up to the initial time, tested on smooth vector fields, and
positive definiteness of all time slices. -/
structure RegularMetric (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : ℝ) : Prop where
  positive : ∀ t ∈ Ico 0 T, ∀ (z : M) (v : TangentSpace I z), v ≠ 0 → 0 < g t z v v
  smooth : ∀ X Y : ∀ z : M, TangentSpace I z, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => g p.2 p.1 (X p.1) (Y p.1)) (univ ×ˢ Ico 0 T)

/-- The external uniqueness statement used in Section 6, restricted to a
given initial metric and time interval. No immersion or change of labels occurs in it. -/
def XCFUniqueness (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (T : ℝ) : Prop :=
  ∀ g₁ g₂ : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M),
    RegularMetric g₁ T → RegularMetric g₂ T →
    IsCrossCurvatureFlow g₁ T → IsCrossCurvatureFlow g₂ T →
    g₁ 0 = g₀ → g₂ 0 = g₀ → EqOn g₁ g₂ (Ioo 0 T)

namespace StandardLabels

variable (L : StandardLabels fl)

/-- Smoothness of the labels up to the initial time. -/
def SmoothFromZero : Prop :=
  ∀ p : M × ℝ, p.2 ∈ Ico 0 fl.T →
    ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ L.graph p

omit [T2Space M] [BoundarylessManifold I M] in
theorem smoothInterior (hs : L.SmoothFromZero) : L.SmoothInterior :=
  fun p hp => hs p ⟨hp.1.le, hp.2⟩

omit [T2Space M] [BoundarylessManifold I M] in
/-- Regularity of the induced metric follows from the immersion and the
smooth labels. At zero we use only the initial metric identification. -/
theorem induced_regular (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hs : L.SmoothFromZero) (hp : ∀ z v, v ≠ 0 → 0 < g₀ z v v)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g₀ z v w = L.metric (z,0) v w) :
    RegularMetric (L.induced g₀) fl.T where
  positive t ht z v hv := by
    rcases ht.1.eq_or_lt with he | he
    · rw [← he, L.induced_zero]
      exact hp z v hv
    · have hst : t ∈ Ioo 0 fl.T := ⟨he, ht.2⟩
      rw [L.induced_eq g₀ hst, ← (L.induced_localIsometry hst).apply_mfderiv]
      exact fl.hg_pos t hst _ _ (fun h => hv (((L.Φ t).isInvertible_mfderiv
        (x := z) (by simp)).injective (h.trans (map_zero _).symm)))
  smooth X Y hX hY := by
    have hsm : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => L.metric p (X p.1) (Y p.1)) (univ ×ˢ Ico 0 fl.T) := by
      intro p hp'
      have hι : ContMDiffAt (I.prod 𝓘(ℝ)) IN ∞ L.immersion p :=
        (fl.hx_sm (L.graph p)).comp p (hs p hp'.2)
      have hd {Z : ∀ y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
          ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
            (fun q => TotalSpace.mk' EN (L.immersion q) (L.dx q (Z q.1))) p :=
        (hι.contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) p (liftField I Z p))
          (m := ∞) (by simp)).comp p (contMDiff_liftField I hZ p)
      exact (nondeg_contMDiffAt_alongMap gN hι (hd hX) (hd hY)).contMDiffWithinAt
    refine hsm.congr ?_
    rintro ⟨z,t⟩ ⟨_, ht, ht'⟩
    change L.induced g₀ t z (X z) (Y z) = L.metric (z,t) (X z) (Y z)
    change 0 ≤ t at ht
    rcases ht.eq_or_lt with he | he
    · rw [← he, L.induced_zero, h₀]
    · exact L.induced_realizes g₀ (L.smoothInterior hs) t ⟨he, ht'⟩ z _ _

variable (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))

omit [BoundarylessManifold I M] in
/-- The uniqueness step in §6. The initial metric equality is needed only
at time zero. We supply the second solution and its evolution equation. -/
theorem eq_induced_of_initial (h : IsGaussFlow fl) (hs : L.SmoothFromZero)
    (hg : RegularMetric g fl.T) (hx : IsCrossCurvatureFlow g fl.T)
    (hu : XCFUniqueness (g 0) fl.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w = L.metric (z,0) v w) :
    EqOn g (L.induced (g 0)) (Ioo 0 fl.T) :=
  hu g _ hg (L.induced_regular _ hs (hg.positive 0 ⟨le_rfl, fl.hT⟩) h₀)
    hx (L.induced_xcf _ h (L.smoothInterior hs)) rfl (L.induced_zero _)

omit [BoundarylessManifold I M] in
theorem realizes_of_initial (h : IsGaussFlow fl) (hs : L.SmoothFromZero)
    (hg : RegularMetric g fl.T) (hx : IsCrossCurvatureFlow g fl.T)
    (hu : XCFUniqueness (g 0) fl.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w = L.metric (z,0) v w) :
    L.RealizesMetric g := by
  intro t ht z v w
  rw [L.eq_induced_of_initial g h hs hg hx hu h₀ ht]
  exact L.induced_realizes (g 0) (L.smoothInterior hs) t ht z v w

omit [BoundarylessManifold I M] in
/-- In the transported principal frame the intrinsic Einstein tensor is
computed from the Gauss equation, independently of uniqueness. -/
theorem einstein_induced_basis
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    einstein (L.induced g₀ t) (L.basis z ht) =
      einstein (fl.gMetric t ht) (principalFrame fl (L.Φ t z) ht).e := by
  let b := principalFrame fl (L.Φ t z) ht
  have he (k : Fin 3) : mfderiv I I (L.Φ t) z (L.basis z ht k) = b.e k := by
    rw [L.basis_apply]
    exact ((L.Φ t).mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _
  have hi := L.induced_localIsometry ht
  have hric : ricci (L.inducedSlice ht) (L.basis z ht) =
      ricci (fl.gMetric t ht) b.e := by
    ext i j
    simp only [ricci, nondegRm_localIsometry hi, he]
  ext i j
  rw [L.induced_eq g₀ ht]
  simp only [einstein, hric, ← hi.apply_mfderiv, he]
  rfl

/-- Equation (6.1) from an initial realization and the uniqueness theorem.
We use the extrinsic estimate only after identification of both metrics. -/
theorem eq_6_1_of_initial (h : IsGaussFlow fl) (hs : L.SmoothFromZero)
    (hg : RegularMetric g fl.T) (hx : IsCrossCurvatureFlow g fl.T)
    (hu : XCFUniqueness (g 0) fl.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w = L.metric (z,0) v w)
    {D : Set M} (hD : IsCompact D)
    (hfund : ∀ x : M, ∀ s ∈ Ioo 0 fl.T, ∃ y ∈ D, fl.u x s = fl.u y s)
    (z : M) (ht : t ∈ Ioo 0 fl.T) :
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t := by
  have hmet := L.eq_induced_of_initial g h hs hg hx hu h₀
  have he (y : M) {s : ℝ} (hst : s ∈ Ioo 0 fl.T) :
      einstein (g s) (L.basis y hst) =
        einstein (fl.gMetric s hst) (principalFrame fl (L.Φ s y) hst).e := by
    rw [hmet hst, L.einstein_induced_basis]
  have hv : L.intrinsicSpeed g = L.speed := by
    funext y s
    by_cases hst : s ∈ Ioo 0 fl.T
    · simp only [intrinsicSpeed, speed, einsteinSpeed, dite_eq_left hst, he y hst]
    · simp [intrinsicSpeed, speed, einsteinSpeed, hst]
  simp only [hv, he z ht, L.basis_apply]
  exact eq_6_1 h L hD hfund z ht

end StandardLabels

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ EN] [T2Space N] [IsManifold IN ∞ N] in
/-- The spatial metric computed with the product differential agrees
with the first fundamental form of the fixed time slice. -/
private theorem metric_slice (x : M × ℝ → N)
    (hx : ContMDiff (I.prod 𝓘(ℝ)) IN ∞ x) (t : ℝ) (z : M)
    (v : TangentSpace I z) :
    mfderiv (I.prod 𝓘(ℝ)) IN x (z,t) (v,(0 : ℝ)) =
      mfderiv I IN (fun q => x (q,t)) z v := by
  have hι : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (y,t)) z
      ((ContinuousLinearMap.id ℝ (TangentSpace I z)).prod
        (0 : TangentSpace I z →L[ℝ] TangentSpace 𝓘(ℝ) t)) :=
    (hasMFDerivAt_id (I := I) z).prodMk (hasMFDerivAt_const t z)
  have he := (HasMFDerivAt.comp (f := fun q : M => (q,t)) (g := x) z
    ((hx (z,t)).mdifferentiableAt (by simp)).hasMFDerivAt hι).mfderiv
  exact congrArg (fun A => A v) he.symm

/-- On a closed manifold, choose the label flow starting at the identity.
The initial metric is then the first fundamental form of the given immersion. -/
theorem compactLabels_initial [CompactSpace M] (fl : CurvatureSpeedFlow I M gN 3)
    (z : M) (v w : TangentSpace I z) :
    (compactLabels fl 0).metric (z,0) v w =
      gN (fl.x (z,0)) (fl.dx (z,0) v) (fl.dx (z,0) w) := by
  let L := compactLabels fl 0
  have he : (fun q => L.immersion (q,0)) = fun q => fl.x (q,0) := by
    funext q
    change fl.x (L.Φ 0 q, 0) = _
    have hid : L.Φ 0 q = q := TauCeti.timeDependentFlowOf_self
      (fun r y => fl.V_field y r) 0 q
    rw [hid]
  have hi : ContMDiff (I.prod 𝓘(ℝ)) IN ∞ L.immersion :=
    fl.hx_sm.comp (StandardLabels.graph_compact_smooth fl 0)
  let pair := fun F : M → N => gN (F z) (mfderiv I IN F z v) (mfderiv I IN F z w)
  change gN (L.immersion (z,0))
    (mfderiv (I.prod 𝓘(ℝ)) IN L.immersion (z,0) (v,(0 : ℝ)))
    (mfderiv (I.prod 𝓘(ℝ)) IN L.immersion (z,0) (w,(0 : ℝ))) =
    gN (fl.x (z,0))
    (mfderiv (I.prod 𝓘(ℝ)) IN fl.x (z,0) (v,(0 : ℝ)))
    (mfderiv (I.prod 𝓘(ℝ)) IN fl.x (z,0) (w,(0 : ℝ)))
  rw [metric_slice _ hi, metric_slice _ hi, metric_slice _ fl.hx_sm, metric_slice _ fl.hx_sm]
  exact congrArg pair he

/-- Equation (6.1) for a closed manifold with an initial isometric immersion,
given the extrinsic determinant-speed flow on the same interval and the cited
uniqueness result. There is no metric identification hypothesis at positive
times. -/
theorem eq_6_1_detSpeed_of_initial [CompactSpace M] (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    (g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg : RegularMetric g x.T) (hx : IsCrossCurvatureFlow g x.T)
    (hu : XCFUniqueness (g 0) x.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z), g 0 z v w =
      gN (x.x (z,0)) (x.dx (z,0) v) (x.dx (z,0) w))
    (z : M) (ht : t ∈ Ioo 0 x.T) :
    let L := compactLabels (ofDetSpeed x hn hflat hspeed) 0
    0 ≤ deriv (L.intrinsicSpeed g z) t -
        1 / L.intrinsicSpeed g z t * contract (einstein (g t) (L.basis z ht))
          (fun i => mvfderiv I (fun q => L.intrinsicSpeed g q t) z (L.basis z ht i)) +
      3 / (4 * t) * L.intrinsicSpeed g z t := by
  let fl := ofDetSpeed x hn hflat hspeed
  let L := compactLabels fl 0
  exact L.eq_6_1_of_initial g (ofDetSpeed_isGaussFlow x hn hflat hσ hspeed)
    (fun p _ => StandardLabels.graph_compact_smooth fl 0 p) hg hx hu
    (fun y v w => (h₀ y v w).trans (compactLabels_initial fl y v w).symm)
    isCompact_univ (fun y _ _ => ⟨y, mem_univ y, rfl⟩) z ht


end HarnackFlows.CrossCurvature
