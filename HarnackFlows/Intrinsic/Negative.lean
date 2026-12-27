import HarnackFlows.Intrinsic.Volume

/-!
# Negative sectional curvature and positivity of the Einstein tensor

The diagonal entry corresponding to the first vector of an orthonormal
basis is the negative sectional curvature of the plane orthogonal to
that vector, as in (3.4) of *Negatively Curved Three-Manifolds*.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix


variable [T2Space M] {b : Metric I M} {x : M} {t : ℝ} {y : M}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

lemma einstein_adjoint (ho : IsOrthonormal g e) (v w : TangentSpace I x) :
    g x (einsteinOp g x v) w = g x v (einsteinOp g x w) := by
  apply adjoint_of_matrix ho
  intro i j
  rw [matrix_einstein ho, einstein_dual ho]
  exact (curvatureComponents g e).dual_symm _ _

omit [T2Space M] in
lemma Metric.orthonormal (hd : Module.finrank ℝ E = 3)
    (ht : t ∈ Ioo 0 b.T) (x : M) :
    ∃ e : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (b.g t) e := by
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨e,_,ho,_⟩ := @principal_basis (TangentSpace I x) _ _ hfin 3 hd
    (b.g t x).toBilinForm ((b.g t).apply_comm x) (b.pos t ht x) LinearMap.id (fun _ _ => rfl)
  exact ⟨e,ho⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
lemma IsOrthonormal.permute (ho : IsOrthonormal g e) (p : Equiv.Perm (Fin 3)) :
    IsOrthonormal g (e.reindex p) := by
  intro i j
  unfold IsOrthonormal at ho
  simp [Module.Basis.reindex_apply, ho]

lemma diagonal_positive (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (ho : IsOrthonormal (b.g t) e) (i : Fin 3) :
    0 < b.g t x (einsteinOp (b.g t) x (e i)) (e i) := by
  let a := e.reindex (Equiv.swap 0 i)
  have he : a 0 = e i := by simp [a, Module.Basis.reindex_apply]
  have ha : IsOrthonormal (b.g t) a := ho.permute _
  rw [← he, ← matrix_entry ha, matrix_einstein ha,
    einstein_first (b.g t) a (by simp [ha 0 0])]
  exact neg_pos.mpr (hf.negative t ht x a ha)

theorem positive_einstein_frame (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T) (x : M) :
    ∃ (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ),
      IsOrthonormal (b.g t) e ∧ (∀ i, 0 < μ i) ∧
        ∀ i, einsteinOp (b.g t) x (e i) = μ i • e i := by
  obtain ⟨a,ha⟩ := Metric.orthonormal hd ht x
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨e,μ,ho,he⟩ := @principal_basis (TangentSpace I x) _ _ hfin 3 hd
    (b.g t x).toBilinForm ((b.g t).apply_comm x) (b.pos t ht x)
    (einsteinOp (b.g t) x) (einstein_adjoint ha)
  have ho' : IsOrthonormal (b.g t) e := ho
  refine ⟨e,μ,ho',fun i => ?_,he⟩
  have hp := diagonal_positive hf ht ho' i
  simpa only [he, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ho' i i, ite_true,
    mul_one] using hp

theorem einstein_det_pos (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T) (x : M) :
    0 < LinearMap.det (einsteinOp (b.g t) x) := by
  obtain ⟨_,_,_,hp,he⟩ := positive_einstein_frame hd hf ht x
  exact det_pos_of_eigen he hp

theorem einstein_positive (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (v : TangentSpace I x) (hv : v ≠ 0) : 0 < b.g t x (einsteinOp (b.g t) x v) v := by
  obtain ⟨e,_,ho,hp,he⟩ := positive_einstein_frame hd hf ht x
  exact positive_of_eigen (b.g t x).toBilinForm ((b.g t).apply_comm x) (e := e) ho he hp v hv

theorem einstein_mul_O (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (v : TangentSpace I x) :
    einsteinOp (b.g t) x (O (b.g t) x v) =
      Real.sqrt (LinearMap.det (einsteinOp (b.g t) x)) • v := by
  have hfin : Module.Finite ℝ (TangentSpace I x) := inferInstanceAs (Module.Finite ℝ E)
  have hu : IsUnit (einsteinOp (b.g t) x) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (einstein_det_pos hd hf ht x).ne')
  rw [O, LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu,
    one_apply_eq_self]

theorem O_positive (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (v : TangentSpace I x) (hv : v ≠ 0) : 0 < b.g t x (O (b.g t) x v) v := by
  have hp := Real.sqrt_pos.mpr (einstein_det_pos hd hf ht x)
  have hn : O (b.g t) x v ≠ 0 := by
    intro he
    have hh := einstein_mul_O hd hf ht v
    rw [he, map_zero] at hh
    exact smul_ne_zero hp.ne' hv hh.symm
  have he := einstein_positive hd hf ht _ hn
  rw [einstein_mul_O hd hf ht, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    (b.g t).apply_comm x v] at he
  exact pos_of_mul_pos_right he hp.le

theorem O_adjoint (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (v w : TangentSpace I x) : b.g t x (O (b.g t) x v) w = b.g t x v (O (b.g t) x w) := by
  obtain ⟨e,ho⟩ := Metric.orthonormal hd ht x
  have hp := Real.sqrt_pos.mpr (einstein_det_pos hd hf ht x)
  have he := einstein_adjoint ho (O (b.g t) x v) (O (b.g t) x w)
  rw [einstein_mul_O hd hf ht, einstein_mul_O hd hf ht, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, map_smul, smul_eq_mul] at he
  exact mul_left_cancel₀ hp.ne' he.symm

theorem O_det (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T) (x : M) :
    LinearMap.det (O (b.g t) x) = Real.sqrt (LinearMap.det (einsteinOp (b.g t) x)) := by
  obtain ⟨e,ho⟩ := Metric.orthonormal hd ht x
  have hp := einstein_det_pos hd hf ht x
  rw [← LinearMap.det_toMatrix e, matrix_O ho, Matrix.det_smul, Matrix.det_nonsing_inv,
    ← matrix_einstein ho, LinearMap.det_toMatrix, Fintype.card_fin, Ring.inverse_eq_inv,
    show (3:ℕ) = 2+1 from rfl, pow_succ, Real.sq_sqrt hp.le]
  field_simp [hp.ne']

lemma adjugate_of_det_ne_zero (B : Mat3 ℝ) (h : B.det ≠ 0) :
    B.adjugate = B.det • B⁻¹ := by
  rw [← Matrix.one_mul B.adjugate, ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

theorem O_det_pos (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T) (x : M) :
    0 < LinearMap.det (O (b.g t) x) := by
  rw [O_det hd hf ht]
  exact Real.sqrt_pos.mpr (einstein_det_pos hd hf ht x)

theorem einstein_O (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (ho : IsOrthonormal (b.g t) e) :
    einstein (b.g t) e = (LinearMap.toMatrix e e (O (b.g t) x)).adjugate := by
  have hp := O_det_pos hd hf ht x
  have hdet : 0 < (einstein (b.g t) e).det := by
    rw [← matrix_einstein ho, LinearMap.det_toMatrix]
    exact einstein_det_pos hd hf ht x
  have hu : (LinearMap.toMatrix e e (O (b.g t) x)).det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact hp.ne'
  rw [adjugate_of_det_ne_zero _ hu, LinearMap.det_toMatrix, O_det hd hf ht,
    ← LinearMap.det_toMatrix e (einsteinOp (b.g t) x), matrix_einstein ho, matrix_O ho,
    Matrix.nonsing_inv_smul, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.ne'),
    smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hdet).ne', one_smul]

end HarnackFlows.CrossCurvature
