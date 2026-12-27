import HarnackFlows.Curvature.InvariantInterpolation

/-!
# A quadratic bound at every spectrum

Fix a tuple $x$. The monic polynomial with simple roots at the distinct
entries of $x$ controls the displacement of each root near $x$.
The sum of its squared values is a symmetric polynomial, hence a smooth
function of the first $n$ power sums.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


open MvPolynomial Finset Asymptotics

def nodes (x : Tuple n) := Finset.univ.image x

def aux (x : Tuple n) (t : ℝ) : ℝ := ∏ r ∈ nodes x, (t-r)

def tail (x : Tuple n) (i : Fin n) (t : ℝ) : ℝ :=
  ∏ r ∈ (nodes x).erase (x i), (t-r)

theorem tail_pos (x : Tuple n) (i : Fin n) : 0 < tail x i (x i)^2 := by
  refine sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1)

theorem aux_eq (x : Tuple n) (i : Fin n) (t : ℝ) :
    aux x t = (t-x i) * tail x i t :=
  (Finset.mul_prod_erase _ (fun r => t-r) (Finset.mem_image_of_mem x (Finset.mem_univ i))).symm

def test (x : Tuple n) : Poly n :=
  ∑ i : Fin n, (∏ r ∈ nodes x, (X i - C r))^2

theorem test_symmetric (x : Tuple n) : (test x).IsSymmetric := by
  intro σ
  simp only [test, map_sum, map_pow, map_prod, map_sub, rename_X, rename_C]
  exact Equiv.sum_comp σ (fun i : Fin n => (∏ r ∈ nodes x, (X i - C r))^2)

theorem test_eval (x y : Tuple n) : MvPolynomial.eval y (test x) = ∑ i, aux x (y i)^2 := by
  simp [test, aux, map_prod]

theorem test_lipschitz (x : Tuple n) :
    (fun y : Tuple n => ∑ i, aux x (y i)^2) =O[𝓝 x]
      (fun y => powerSumMap n y - powerSumMap n x) := by
  obtain ⟨p,hp⟩ := symmetric_polynomial (test_symmetric x)
  have he (y : Tuple n) := (hp y).trans (test_eval x y)
  have hz : MvPolynomial.eval (powerSumMap n x) p = 0 := by
    rw [he]
    exact Finset.sum_eq_zero fun i _ => by rw [aux_eq x i, sub_self, zero_mul]; norm_num
  have hb := ((eval_smooth p).differentiable (by simp) (powerSumMap n x)).isBigO_sub.comp_tendsto
    ((contDiff_powerSumMap n).continuous.continuousAt (x := x)).tendsto
  simpa only [comp_def,hz,sub_zero,he] using hb

theorem local_square (x : Tuple n) (i : Fin n) :
    (fun y : Tuple n => (y i-x i)^2) =O[𝓝 x] (fun y => powerSumMap n y - powerSumMap n x) := by
  refine IsBigO.trans ?_ (test_lipschitz x)
  have hc : Continuous (fun y : Tuple n => tail x i (y i)^2) := by
    unfold tail
    fun_prop
  have hh := half_lt_self (tail_pos x i)
  refine isBigO_iff.mpr ⟨(tail x i (x i)^2/2)⁻¹,?_⟩
  filter_upwards [hc.continuousAt (x := x) (Ioi_mem_nhds hh)] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ (half_pos (tail_pos x i))]
  have hl : tail x i (x i)^2/2 ≤ tail x i (y i)^2 := le_of_lt hy
  refine (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans ?_
  rw [mul_comm,← mul_pow,← aux_eq]
  exact (Finset.single_le_sum (f := fun j => aux x (y j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (Real.le_norm_self _)

theorem displacement (x : Tuple n) :
    (fun y => ‖y-x‖^2) =O[𝓝 x] (fun y => powerSumMap n y - powerSumMap n x) := by
  have hs : (fun y : Tuple n => ∑ i, (y i-x i)^2) =O[𝓝 x]
      (fun y => powerSumMap n y - powerSumMap n x) :=
    IsBigO.fun_sum fun i _ => local_square x i
  refine IsBigO.trans ?_ hs
  refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun y => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
  have h : ‖y-x‖ ≤ Real.sqrt (∑ i, (y i-x i)^2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hi := Finset.single_le_sum (f := fun j => (y j-x j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
  exact ((Real.le_sqrt (norm_nonneg _) (by positivity)).mp h).trans (Real.le_norm_self _)

end HarnackFlows.Invariant

