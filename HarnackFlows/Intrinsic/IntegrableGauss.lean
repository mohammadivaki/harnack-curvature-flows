import HarnackFlows.Intrinsic.Negative

/-!
# The Gauss equation for the intrinsic operator O

In dimension three contraction with the two volume forms determines
the whole curvature tensor. In particular (3.7) implies the Gauss
equation (3.5) without a prior immersion.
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

namespace Curvature3

lemma eq_of_dual {a b : Curvature3} (h : a.dual = b.dual) (i j p q : Fin 3) :
    a.R i j p q = b.R i j p q := by
  have he (k : Fin 3) : a.R i j (k+1) (k+2) = b.R i j (k+1) (k+2) := by
    rw [a.r_dual, b.r_dual, h]
  have hr (k : Fin 3) : a.R i j (k+2) (k+1) = b.R i j (k+2) (k+1) := by
    rw [a.skew_last, b.skew_last, he]
  fin_cases p <;> fin_cases q
  · rw [a.self_last, b.self_last]
  · exact he 2
  · exact hr 1
  · exact hr 2
  · rw [a.self_last, b.self_last]
  · exact he 0
  · exact he 1
  · exact hr 0
  · rw [a.self_last, b.self_last]

def gauss (A : Mat3 ℝ) (ha : ∀ i j, A i j = A j i) : Curvature3 where
  R i j p q := A i p * A j q - A j p * A i q
  skew i j p q := by ring
  symm i j p q := by rw [ha p i, ha q j, ha q i, ha p j]; ring

lemma dual_gauss (A : Mat3 ℝ) (ha : ∀ i j, A i j = A j i) :
    (gauss A ha).dual = A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dual, gauss, Matrix.adjugate_fin_three, ha 1 0, ha 2 0, ha 2 1] <;> ring

end Curvature3

theorem gauss_of_adjugate (ho : IsOrthonormal g e)
    (A : Module.End ℝ (TangentSpace I x))
    (ha : ∀ v w, g x (A v) w = g x v (A w))
    (hc : einstein g e = (LinearMap.toMatrix e e A).adjugate) (i j k : Fin 3) :
    letI := nondegLCContMDiff g
    g.leviCivitaConnection.curvatureTensor x (e i) (e j) (e k) =
      g x (A (e i)) (e k) • A (e j) - g x (A (e j)) (e k) • A (e i) := by
  have := nondegLCContMDiff g
  let B := LinearMap.toMatrix e e A
  have hm (r s : Fin 3) : B r s = g x (A (e r)) (e s) := by
    unfold B
    rw [matrix_entry ho, ha, g.apply_comm]
  have hb (r s) : B r s = B s r := (hm r s).trans (matrix_entry ho A s r).symm
  have hd : (curvatureComponents g e).dual = (Curvature3.gauss B hb).dual := by
    rw [← einstein_dual ho, Curvature3.dual_gauss, hc]
  apply e.repr.injective
  ext l
  have he := Curvature3.eq_of_dual hd i j k l
  change nondegRm g x (e i) (e j) (e k) (e l) = B i k * B j l - B j k * B i l at he
  rw [repr_orthonormal (g x).toBilinForm e ho, repr_orthonormal (g x).toBilinForm e ho]
  simp only [hm] at he
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact he

theorem O_gauss (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (ht : t ∈ Ioo 0 b.T)
    (v w z : TangentSpace I x) :
    letI := nondegLCContMDiff (b.g t)
    let A := O (b.g t) x
    (b.g t).leviCivitaConnection.curvatureTensor x v w z =
      b.g t x (A v) z • A w - b.g t x (A w) z • A v := by
  have := nondegLCContMDiff (b.g t)
  let A := O (b.g t) x
  let R := (b.g t).leviCivitaConnection.curvatureTensor x
  obtain ⟨e,ho⟩ := Metric.orthonormal hd ht x
  have hr (i j k : Fin 3) : R (e i) (e j) (e k) =
      b.g t x (A (e i)) (e k) • A (e j) - b.g t x (A (e j)) (e k) • A (e i) :=
    gauss_of_adjugate ho A (O_adjoint hd hf ht) (einstein_O hd hf ht ho) i j k
  have hz (i j : Fin 3) : R (e i) (e j) z =
      b.g t x (A (e i)) z • A (e j) - b.g t x (A (e j)) z • A (e i) := by
    rw [← e.sum_repr z]
    simp only [map_sum, map_smul, hr, Finset.sum_smul, smul_sub, smul_eq_mul, mul_smul,
      Finset.sum_sub_distrib]
  have hw (i : Fin 3) : R (e i) w z =
      b.g t x (A (e i)) z • A w - b.g t x (A w) z • A (e i) := by
    rw [← e.sum_repr w]
    simp only [map_sum, map_smul, hz, LinearMap.sum_apply, LinearMap.smul_apply,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul,
      smul_sub, smul_eq_mul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    simp_rw [smul_comm (b.g t x (A (e i)) z) (e.repr w _)]
  change R v w z = b.g t x (A v) z • A w - b.g t x (A w) z • A v
  rw [← e.sum_repr v]
  simp only [map_sum, map_smul, hw, LinearMap.sum_apply, LinearMap.smul_apply,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul,
    smul_sub, smul_eq_mul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  simp_rw [smul_comm (b.g t x (A w) z) (e.repr v _)]

end HarnackFlows.CrossCurvature
