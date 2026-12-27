import Mathlib.Algebra.Order.Star.Real
import HarnackFlows.Curvature.OperatorFunctions

/-!
# Curvature functions of two forms

We prove joint smoothness in Proposition 2.4, both conclusions of Proposition 2.7
and the covariant chain rule in Remark 2.14. The matrices P and Q convert between
a principal basis and an arbitrary basis.
-/

open Filter Set Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.OperatorCurvatureFn

variable {n : ℕ} {Γ : Set (Fin n → ℝ)}


theorem matSym_smooth : ContDiff ℝ ∞ (matSym (n := n)) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact (contDiff_const (c := (1/2 : ℝ))).smul (contDiff_id.add L.contDiff)

/-- Proposition 2.4 on the larger domain where g is invertible. -/
theorem contDiffAt_bilinVal (F : OperatorCurvatureFn n Γ) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : IsUnit g) (hh : g⁻¹ * matSym h ∈ F.Ω) :
    ContDiffAt ℝ ∞ (fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => F.bilinVal z.1 z.2) (g,h) := by
  have hi : ContDiffAt ℝ ∞ (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹) g := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    simpa only [IsUnit.unit_spec] using (contDiffAt_ringInverse (n := ∞) ℝ hg.unit)
  have hc : ContDiffAt ℝ ∞ (fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => z.1⁻¹ * matSym z.2) (g,h) :=
    (hi.comp (g,h) contDiffAt_fst).mul (matSym_smooth.contDiffAt.comp (g,h) contDiffAt_snd)
  exact (F.contDiffAt_val hh).comp (g,h) hc

variable (F : OperatorCurvatureFn n Γ) {g h P Q : Matrix (Fin n) (Fin n) ℝ} {κ : Fin n → ℝ}

/-- The diagonal entries of the gradient in any eigenbasis are the partial derivatives. -/
theorem prop_2_7_spectrum (hκ : κ ∈ Γ) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hm : ∀ i, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      F.gradOp (P * diagonal κ * Q) = P * diagonal d * Q := by
  refine ⟨_, hm, ?_⟩
  rw [F.gradOp_conj _ _ _ hQP hPQ, F.gradOp_diagonal hκ]

/-- The derivative with respect to the second form is positive definite. -/
theorem prop_2_7_posDef (hκ : κ ∈ Γ) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (ho : Pᵀ * g * P = 1) (hw : g⁻¹ * matSym h = P * diagonal κ * Q)
    (hm : ∀ i, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)) :
    (F.gradOp (g⁻¹ * matSym h) * g⁻¹).PosDef := by
  obtain ⟨d,hd,hgrad⟩ := F.prop_2_7_spectrum hκ hQP hPQ hm
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by
           simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
         _ = 1 := by rw [ho, Matrix.mul_one, hPQ]
  have hu : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q,hPQ⟩
  have hd' := (Matrix.posDef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit hu)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hd'
  rw [hw, hgrad, hgi, ← Matrix.mul_assoc, Matrix.mul_assoc (P * diagonal d), hQP, Matrix.mul_one]
  exact hd'

theorem prop_2_7_derivative (hκ : κ ∈ Γ) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (ho : Pᵀ * g * P = 1) (hw : g⁻¹ * matSym h = P * diagonal κ * Q)
    (hm : ∀ i, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ (F.bilinVal g) h (vecMulVec v v) := by
  have hΩ : g⁻¹ * matSym h ∈ F.Ω := by rw [hw]; exact F.conj_mem_Ω (F.diag_mem_Ω hκ) hQP hPQ
  have he : matSym (vecMulVec v v) = vecMulVec v v := by
    ext i j
    simp [matSym, vecMulVec, Matrix.smul_apply]
    ring
  have hp := (F.prop_2_7_posDef hκ hQP hPQ ho hw hm).dotProduct_mulVec_pos hv
  rw [F.fderiv_bilinVal_apply hΩ, he, ← Matrix.mul_assoc, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm]
  simpa using hp

/-- Proposition 2.7(ii). Positive dilations preserve the diagonalizable domain
of the curvature function over a cone. -/
theorem prop_2_7_homogeneous (hκ : κ ∈ Γ) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hc : ∀ x ∈ Γ, ∀ r : ℝ, 0 < r → r • x ∈ Γ)
    {p : ℝ} (hh : ∀ x ∈ Γ, ∀ r : ℝ, 0 < r → F.Φ (r • x) = r ^ p * F.Φ x)
    {r : ℝ} (hr : 0 < r) :
    let W := P * diagonal κ * Q
    r • W ∈ F.Ω ∧ F.val (r • W) = r ^ p * F.val W := by
  intro W
  have he : r • W = P * diagonal (r • κ) * Q := by
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [he]
  refine ⟨F.conj_mem_Ω (F.diag_mem_Ω (hc _ hκ r hr)) hQP hPQ, ?_⟩
  unfold W
  rw [F.val_conj _ _ _ hQP hPQ, F.val_conj _ _ _ hQP hPQ, F.val_diagonal, F.val_diagonal,
    hh _ hκ r hr]

/-- Covariant differentiation in a moving frame, Remark 2.14(ii). -/
theorem covariant_fderiv {W : Matrix (Fin n) (Fin n) ℝ} (hw : W ∈ F.Ω)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ F.val W (B + A * W - W * A) = fderiv ℝ F.val W B := by
  have hc : (F.gradOp W * (A * W)).trace = (F.gradOp W * (W * A)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← F.gradOp_comm, Matrix.mul_assoc]
  rw [map_sub, map_add, F.fderiv_val_apply hw (A * W), F.fderiv_val_apply hw (W * A),
    hc, add_sub_cancel_right]

/-- Along a curve of matrices, the connection term does not affect the trace. -/
theorem deriv_along {W : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hw : W t ∈ F.Ω)
    (hd : DifferentiableAt ℝ W t) (A : Matrix (Fin n) (Fin n) ℝ) :
    deriv (fun s => F.val (W s)) t =
      (F.gradOp (W t) * (deriv W t + A * W t - W t * A)).trace := by
  rw [← F.fderiv_val_apply hw, F.covariant_fderiv hw]
  exact ((F.contDiffAt_val hw).differentiableAt (by simp) |>.hasFDerivAt
    |>.comp_hasDerivAt t hd.hasDerivAt).deriv

end HarnackFlows.OperatorCurvatureFn
