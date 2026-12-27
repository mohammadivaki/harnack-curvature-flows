import HarnackFlows.Intrinsic.Orientation

/-!
# Determination of the positive shape operator by the metric variation

The Gauss equation gives `E = adj A` in any orthonormal frame. The cross
curvature flow equation then gives `∂ₜg(v,w) = 2 det A g(v, A w)`. The
determinant of the endomorphism `det A • A` fixes the positive value of
`det A`, so overlapping patches give the same operator.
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

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

variable [T2Space M] {b : Metric I M} {t : ℝ} {y : M}

section Linear

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

lemma deriv_of_basis (e : Module.Basis (Fin 3) ℝ F) (G : ℝ → F →ₗ[ℝ] ℝ)
    (D : F →ₗ[ℝ] ℝ) (h : ∀ i, HasDerivAt (fun r => G r (e i)) (D (e i)) t)
    (v : F) : HasDerivAt (fun r => G r v) (D v) t := by
  rw [← e.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (h i).const_mul _

lemma deriv_of_bilinear_basis (e : Module.Basis (Fin 3) ℝ F)
    (G : ℝ → LinearMap.BilinForm ℝ F) (D : LinearMap.BilinForm ℝ F)
    (h : ∀ i j, HasDerivAt (fun r => G r (e i) (e j)) (D (e i) (e j)) t)
    (v w : F) : HasDerivAt (fun r => G r v w) (D v w) t := by
  refine deriv_of_basis e (fun r => G r v) (D v) (fun j => ?_) w
  exact deriv_of_basis e (fun r => (G r).flip (e j)) (D.flip (e j)) (fun i => h i j) v

end Linear

lemma Metric.time_diff (b : Metric I M) (ht : t ∈ Ioo 0 b.T) (v w : TangentSpace I y) :
    DifferentiableAt ℝ (fun r => b.g r y v w) t := by
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y,hY,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((b.smooth X Y hX hY y t ht).comp t
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))

omit [T2Space M] [FiniteDimensional ℝ E] in
lemma matrix_entry {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I y)} (ho : IsOrthonormal g e)
    (A : TangentSpace I y →ₗ[ℝ] TangentSpace I y) (i j : Fin 3) :
    LinearMap.toMatrix e e A i j = g y (A (e j)) (e i) := by
  rw [LinearMap.toMatrix_apply]
  exact repr_orthonormal (g y).toBilinForm e ho (A (e j)) i

lemma einstein_adjugate {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I y)} (ho : IsOrthonormal g e)
    (A : TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (ha : ∀ v w, g y (A v) w = g y v (A w))
    (hg : ∀ v w z, letI := nondegLCContMDiff g
      g.leviCivitaConnection.curvatureTensor y v w z =
        g y (A v) z • A w - g y (A w) z • A v) :
    einstein g e = (LinearMap.toMatrix e e A).adjugate := by
  have hh (i j : Fin 3) : LinearMap.toMatrix e e A i j = g y (A (e i)) (e j) := by
    rw [matrix_entry ho, ha, g.apply_comm]
  apply einstein_of_gauss e ho
  · intro i j
    rw [hh, matrix_entry ho]
  intro i a j
  unfold nondegRm
  rw [hg]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hh]
  ring

/-- The first variation in fixed spatial coordinates. -/
def Metric.VariesBy (b : Metric I M) (t : ℝ) (y : M)
    (A : TangentSpace I y →ₗ[ℝ] TangentSpace I y) : Prop :=
  ∀ v w, deriv (fun r => b.g r y v w) t = 2 * LinearMap.det A * b.g t y v (A w)

theorem variation_of_adjugate (ht : t ∈ Ioo 0 b.T)
    (hf : IsCrossCurvatureFlow b.g b.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I y)} (ho : IsOrthonormal (b.g t) e)
    (A : Module.End ℝ (TangentSpace I y))
    (he : einstein (b.g t) e = (LinearMap.toMatrix e e A).adjugate)
    (hp : 0 < LinearMap.det A) : b.VariesBy t y A := by
  let D : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    (2 * LinearMap.det A) • (LinearMap.comp (b.g t y).toBilinForm A).flip
  have hdet : (LinearMap.toMatrix e e A).det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact hp.ne'
  have h (i j) : HasDerivAt (fun r => b.g r y (e i) (e j)) (D (e i) (e j)) t := by
    have hh := hf.equation t ht y e ho i j
    rw [he, cross_adjugate _ hdet, Matrix.smul_apply, LinearMap.det_toMatrix, smul_eq_mul,
      matrix_entry ho, ← mul_assoc] at hh
    change HasDerivAt _ (2 * LinearMap.det A * b.g t y (A (e j)) (e i)) t
    rw [← hh]
    exact (b.time_diff ht _ _).hasDerivAt
  intro v w
  have hh := (deriv_of_bilinear_basis e (fun r => (b.g r y).toBilinForm) D h v w).deriv
  rw [(b.g t).apply_comm _ v (A _)]
  exact hh

theorem Immersion.Normal.variation {η : Minkowski L} {d : Immersion b t η} (n : d.Normal)
    (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T) (hy : y ∈ d.U)
    (hf : IsCrossCurvatureFlow b.g b.T) (hp : n.Positive y) :
    b.VariesBy t y (n.A y) := by
  obtain ⟨e,_,ho,_⟩ := n.principal hd ht hy
  let A := n.A y
  exact variation_of_adjugate ht hf ho A
    (einstein_adjugate ho A (n.adjoint hy) (n.gauss hd hy)) (n.det_pos hd ht hy hp)

omit [T2Space M] in
theorem Metric.unique_operator {A B : TangentSpace I y →ₗ[ℝ] TangentSpace I y}
    (hd : Module.finrank ℝ E = 3) (ha : b.VariesBy t y A) (hb : b.VariesBy t y B)
    (hA : 0 < LinearMap.det A) (hB : 0 < LinearMap.det B) : A = B := by
  have he : LinearMap.det A • A = LinearMap.det B • B := by
    ext w
    apply sub_eq_zero.mp
    apply ((b.g t).nondegenerate y).2
    intro v
    change b.g t y v (_ - _) = 0
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    linarith [ha v w, hb v w]
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_smul, LinearMap.det_smul, show Module.finrank ℝ (TangentSpace I y) = 3 from hd,
    ← pow_succ, ← pow_succ] at h
  have hdet := (pow_left_inj₀ hA.le hB.le (by decide : (3:ℕ) + 1 ≠ 0)).mp h
  rw [← hdet] at he
  exact smul_right_injective _ hA.ne' he

end HarnackFlows.CrossCurvature
