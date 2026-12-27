import HarnackFlows.Intrinsic.Gluing
import HarnackFlows.Intrinsic.Ricci

/-!
# The scalar and the correction term in (6.1)

Both the determinant and the contraction are evaluated in an arbitrary
orthonormal frame. No frame is differentiated.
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


variable [T2Space M] {b : Metric I M} {x : M} {t : ℝ}

/-- The square root of the determinant of the Einstein endomorphism.
The value agrees with the formula in every orthonormal frame, as proved
below on the interior of the flow. -/
def rootDet (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : ℝ :=
  Real.sqrt (LinearMap.det (einsteinOp g x))

theorem rootDet_frame {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} (ho : IsOrthonormal g e) :
    rootDet g x = Real.sqrt (einstein g e).det := by
  rw [rootDet, ← LinearMap.det_toMatrix e, matrix_einstein ho]

lemma contract_eq (D : Mat3 ℝ) (α : Vec3 ℝ) :
    contract D α = ∑ i, (D *ᵥ α) i * α i := by
  simp only [contract, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace Shape

variable (s : Shape b)

include s in
lemma exists_basis (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T) (x : M) :
    ∃ e : Module.Basis (Fin 3) ℝ (TangentSpace I x), IsOrthonormal (b.g t) e := by
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨e,_,ho,_⟩ := @principal_basis (TangentSpace I x) _ _ hfin 3 hd
    (b.g t x).toBilinForm ((b.g t).apply_comm x) (b.pos t ht x) (s.A t x) (s.adjoint t ht x)
  exact ⟨e,ho⟩

lemma einstein_eq (ht : t ∈ Ioo 0 b.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} (ho : IsOrthonormal (b.g t) e) :
    einstein (b.g t) e = (LinearMap.toMatrix e e (s.A t x)).adjugate :=
  einstein_adjugate ho _ (s.adjoint t ht x) (s.gauss t ht x)

lemma sqrt_det (ht : t ∈ Ioo 0 b.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} (ho : IsOrthonormal (b.g t) e) :
    s.speed x t = Real.sqrt (einstein (b.g t) e).det := by
  rw [s.einstein_eq ht ho, Matrix.det_adjugate, LinearMap.det_toMatrix, Fintype.card_fin,
    show 3 - 1 = (2 : ℕ) from rfl, Real.sqrt_sq (s.det_pos t ht x).le]
  rfl

lemma rootDet_eq (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T) (x : M) :
    rootDet (b.g t) x = s.speed x t := by
  obtain ⟨e,ho⟩ := s.exists_basis hd ht x
  exact (rootDet_frame ho).trans (s.sqrt_det ht ho).symm

/-- In a pointwise orthonormal frame, `E df = K V` for `h(·,V) = df`. -/
lemma einstein_gradient (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} (ho : IsOrthonormal (b.g t) e) :
    einstein (b.g t) e *ᵥ (fun i => mvfderiv I (fun y => s.speed y t) x (e i)) =
      s.speed x t • (⇑(e.repr (s.tangential x t)) : Vec3 ℝ) := by
  let V := s.tangential x t
  have he : (fun i => mvfderiv I (fun y => s.speed y t) x (e i)) =
      LinearMap.toMatrix e e (s.A t x) *ᵥ ⇑(e.repr V) := by
    rw [LinearMap.toMatrix_mulVec_repr]
    funext i
    rw [repr_orthonormal (b.g t x).toBilinForm e ho]
    change _ = b.g t x (s.A t x V) (e i)
    rw [← s.tangential_grad hd ht, s.adjoint t ht, (b.g t).apply_comm]
  rw [he, s.einstein_eq ht ho, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    LinearMap.det_toMatrix, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

lemma einstein_correction (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} (ho : IsOrthonormal (b.g t) e) :
    1 / s.speed x t * contract (einstein (b.g t) e)
      (fun i => mvfderiv I (fun y => s.speed y t) x (e i)) = s.correction x t := by
  rw [contract_eq, s.einstein_gradient hd ht ho]
  have hp : s.speed x t ≠ 0 := (s.det_pos t ht x).ne'
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hp, one_mul, correction]
  conv_rhs => rw [← e.sum_repr (s.tangential x t)]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Equation (6.1), in any orthonormal frame at the point of evaluation. -/
theorem harnack_einstein [CompactSpace M] [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} (ho : IsOrthonormal (b.g t) e)
    (s : Shape b) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * contract (einstein (b.g t) e)
        (fun i => mvfderiv I (rootDet (b.g t)) x (e i)) +
      3 / (4 * t) * rootDet (b.g t) x := by
  have he : (fun r => rootDet (b.g r) x) =ᶠ[𝓝 t] s.speed x :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hr => s.rootDet_eq hd hr x
  have hx : rootDet (b.g t) = fun y => s.speed y t := funext (s.rootDet_eq hd ht)
  rw [he.deriv_eq, hx, s.einstein_correction hd ht ho]
  exact s.harnack hd x t ht

end Shape

end HarnackFlows.CrossCurvature
