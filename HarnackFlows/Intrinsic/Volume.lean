import HarnackFlows.Intrinsic.Andrews

/-!
# The volume-form expressions in Section 6

Evaluate in an oriented orthonormal frame. Both expressions are
unchanged when the orientation is reversed. The curvature tensor enters
only through its skew symmetries and the interchange of its two pairs.
-/

open Matrix TauCeti TauCeti.Manifold
open scoped Matrix ContDiff Manifold

noncomputable section

namespace HarnackFlows.CrossCurvature

/-- Components of the oriented volume form. Addition of the indices is
taken modulo three. -/
def ε (k p q : Fin 3) : ℝ :=
  if p = k+1 ∧ q = k+2 then 1 else if p = k+2 ∧ q = k+1 then -1 else 0

lemma ε_cyclic (i j k : Fin 3) : ε i j k = ε k i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [ε]

lemma volume_pair (k : Fin 3) (f : Fin 3 → Fin 3 → ℝ) :
    ∑ p, ∑ q, ε k p q * f p q =
      f (k+1) (k+2) - f (k+2) (k+1) := by
  fin_cases k <;> norm_num [Fin.sum_univ_three, ε] <;> ring

/-- The first volume contraction in the definition of cross curvature. -/
def volumeEinstein (D : Mat3 ℝ) : Mat3 ℝ := fun i j =>
  1/2 * ∑ p, ∑ q, ∑ r, ∑ s, ε i p q * ε j r s * D p r * D q s

lemma volumeEinstein_eq (D : Mat3 ℝ) (hs : ∀ i j, D i j = D j i) :
    volumeEinstein D = D.adjugate := by
  ext i j
  have hh (p q : Fin 3) :
      ∑ r, ∑ s, ε i p q * ε j r s * D p r * D q s =
        ε i p q * (D p (j+1) * D q (j+2) - D p (j+2) * D q (j+1)) := by
    rw [← volume_pair j (fun r s => D p r * D q s), Finset.mul_sum]
    simp only [Finset.mul_sum, mul_assoc]
  unfold volumeEinstein
  simp only [hh]
  rw [volume_pair i (fun p q => D p (j+1) * D q (j+2) - D p (j+2) * D q (j+1))]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_three, hs 1 0, hs 2 0, hs 2 1] <;> ring

/-- The components of curvature with the sign convention used by `nondegRm`. -/
structure Curvature3 where
  R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  skew : ∀ i j p q, R i j p q = - R j i p q
  symm : ∀ i j p q, R i j p q = R p q i j

namespace Curvature3

variable (c : Curvature3)

lemma skew_last (i j p q : Fin 3) : c.R i j p q = -c.R i j q p := by
  rw [c.symm, c.skew, c.symm q p]

lemma self (i p q : Fin 3) : c.R i i p q = 0 := by linarith [c.skew i i p q]

lemma self_last (i j p : Fin 3) : c.R i j p p = 0 := by rw [c.symm, c.self]

def dual : Mat3 ℝ := fun i j => c.R (i+1) (i+2) (j+1) (j+2)

lemma dual_symm (i j : Fin 3) : c.dual i j = c.dual j i := c.symm _ _ _ _

def ric : Mat3 ℝ := fun i j => ∑ a, c.R i a a j

lemma ric_symm (i j : Fin 3) : c.ric i j = c.ric j i := by
  apply Finset.sum_congr rfl
  intro a _
  rw [c.symm, c.skew a j, c.skew_last j a, neg_neg]

lemma einstein_dual (i j : Fin 3) :
    c.ric i j - c.ric.trace / 2 * (if i = j then 1 else 0) = c.dual i j := by
  simp only [ric, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  unfold dual
  fin_cases i <;> fin_cases j <;>
    norm_num [c.self, c.self_last, c.skew 1 0, c.skew 2 1, c.skew 2 0,
      c.skew_last _ _ 1 0, c.skew_last _ _ 2 0, c.skew_last _ _ 2 1,
      c.symm 1 2 0 2, c.symm 1 2 0 1, c.symm 0 2 0 1] <;> ring

/-- Contraction in the last two indices. -/
lemma contract_last (i j k : Fin 3) :
    ∑ p, ∑ q, ε p q k * c.R i j p q = 2 * c.R i j (k+1) (k+2) := by
  simp_rw [show ∀ p q, ε p q k = ε k p q from fun p q => ε_cyclic p q k]
  rw [volume_pair k (fun p q => c.R i j p q), c.skew_last i j (k+2)]
  ring

lemma r_dual (i l k : Fin 3) :
    c.R i l (k+1) (k+2) =
      if l = i+1 then c.dual (i+2) k else if l = i+2 then -c.dual (i+1) k else 0 := by
  unfold dual
  fin_cases i <;> fin_cases l <;>
    norm_num [c.self, c.skew 1 0, c.skew 2 1, c.skew 2 0]

/-- The second volume contraction in the definition of cross curvature. -/
def volumeRm : Mat3 ℝ := fun i j =>
  1/8 * ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s, ε p q k * ε r s l * c.R i l p q * c.R k j r s

lemma volumeRm_eq : c.volumeRm = c.dual.adjugate := by
  ext i j
  have hh (k l : Fin 3) :
      ∑ p, ∑ q, ∑ r, ∑ s, ε p q k * ε r s l * c.R i l p q * c.R k j r s =
        (2 * c.R i l (k+1) (k+2)) * (2 * c.R k j (l+1) (l+2)) := by
    rw [← c.contract_last, ← c.contract_last, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  unfold volumeRm
  simp only [hh, c.r_dual]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, Matrix.adjugate_fin_three,
    c.dual_symm 1 0, c.dual_symm 2 0, c.dual_symm 2 1] <;> ring

end Curvature3



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


variable [T2Space M] {x : M}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

def curvatureComponents (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) : Curvature3 where
  R i j p q := nondegRm g x (e i) (e j) (e p) (e q)
  skew _ _ _ _ := nondegRm_skew_first g _ _ _ _ _
  symm _ _ _ _ := nondegRm_pair_symm g _ _ _ _ _

theorem einstein_dual (ho : IsOrthonormal g e) : einstein g e = (curvatureComponents g e).dual := by
  ext i j
  unfold einstein
  rw [ho i j]
  exact (curvatureComponents g e).einstein_dual i j

/-- All three formulas for `c` agree. In the application the Einstein
matrix is positive definite by the observation of Andrews. -/
theorem cross_volume (ho : IsOrthonormal g e) (hne : (einstein g e).det ≠ 0) :
    cross (einstein g e) = volumeEinstein (einstein g e) ∧
    cross (einstein g e) = (curvatureComponents g e).volumeRm := by
  have he : cross (einstein g e) = (einstein g e).adjugate := by
    rw [cross, ← Matrix.one_mul (einstein g e).adjugate,
      ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
      Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [he, einstein_dual ho, Curvature3.volumeRm_eq,
    volumeEinstein_eq _ (curvatureComponents g e).dual_symm]
  exact ⟨rfl,rfl⟩

/-- The identities on p. 37 in an arbitrary orthonormal frame. -/
theorem Shape.cross_identities {b : Metric I M} (s : Shape b)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 b.T) (ho : IsOrthonormal (b.g t) e) :
    let D := einstein (b.g t) e
    D.PosDef ∧ cross D = volumeEinstein D ∧
    cross D = (curvatureComponents (b.g t) e).volumeRm ∧
    ∀ i j, cross D i j = s.speed x t * b.g t x (s.A t x (e i)) (e j) := by
  have hp := s.einstein_pos ht ho
  obtain ⟨h₁,h₂⟩ := cross_volume ho hp.det_pos.ne'
  refine ⟨hp,h₁,h₂,fun i j => ?_⟩
  rw [s.cross_eq ht ho, Matrix.smul_apply, smul_eq_mul, matrix_entry ho,
    s.adjoint t ht, (b.g t).apply_comm]

end HarnackFlows.CrossCurvature
