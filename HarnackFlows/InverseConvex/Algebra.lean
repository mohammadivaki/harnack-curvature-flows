import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Series with continuous coefficients

The coefficient of $(y / 8)^k$ is a continuous function of time. We
use the sum of the uniform norms so the Cauchy product has norm at
most the product of the norms. The gap between the radius 8 and
the geometric interval $[0,1]$ will allow all spatial derivatives.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def T : ℝ := 1 / 100000000
def ε : ℝ := 1 / 10000000

theorem T_pos : 0 < T := by norm_num [T]
theorem ε_pos : 0 < ε := by norm_num [ε]

abbrev Time := Set.Icc (0 : ℝ) T
abbrev Coeff := C(Time,ℝ)
abbrev Series := lp (fun _ : ℕ => Coeff) 1

namespace Series

theorem summable_norm (q : Series) : Summable (fun n => ‖q n‖) := by
  simpa using (lp.memℓp q).summable

theorem norm_eq (q : Series) : ‖q‖ = ∑' n, ‖q n‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) q

theorem coeff_le (q : Series) (n : ℕ) (t : Time) : |q n t| ≤ ‖q n‖ :=
  (q n).norm_coe_le_norm t

theorem component_le (q : Series) (n : ℕ) : ‖q n‖ ≤ ‖q‖ :=
  lp.norm_apply_le_norm one_ne_zero q n

def mk (a : ℕ → Coeff) (ha : Summable fun n => ‖a n‖) : Series :=
  ⟨a, memℓp_gen (by simpa using ha)⟩

def conv (a b : Series) : Series :=
  mk (fun n => ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2)
    (summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_norm a) (summable_norm b))

theorem conv_apply (a b : Series) (n : ℕ) :
    conv a b n = ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2 := rfl

theorem norm_conv (a b : Series) : ‖conv a b‖ ≤ ‖a‖ * ‖b‖ := by
  have ha : Summable (fun n => ‖‖a n‖‖) := by simpa using summable_norm a
  have hb : Summable (fun n => ‖‖b n‖‖) := by simpa using summable_norm b
  rw [norm_eq, norm_eq a, norm_eq b,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  apply (summable_norm _).tsum_le_tsum _
    (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm
  intro n
  rw [conv_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)

theorem conv_sub_right (a b c : Series) : conv a (b-c) = conv a b - conv a c := by
  ext n
  simp only [conv_apply, FunLike.coe_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem conv_sub_left (a b c : Series) : conv (a-b) c = conv a c - conv b c := by
  ext n
  simp only [conv_apply, FunLike.coe_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem norm_conv_sub (a b c d : Series) :
    ‖conv a b - conv c d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [show conv a b - conv c d = conv (a-c) b + conv c (b-d) by
    rw [conv_sub_right, conv_sub_left, sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans (add_le_add (norm_conv _ _) (norm_conv _ _))

def ev (q : Series) (t : Time) (y : ℝ) : ℝ := ∑' n, q n t * (y / 8)^n

theorem summable_ev (q : Series) (t : Time) {y : ℝ} (hy : |y| < 2) :
    Summable fun n => ‖q n t * (y / 8)^n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_norm q)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]; linarith))).trans
      (coeff_le q n t)

theorem ev_add (a b : Series) (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev (a+b) t y = ev a t y + ev b t y := by
  unfold ev
  simp only [add_apply, add_mul]
  exact (summable_ev a t hy).of_norm.tsum_add (summable_ev b t hy).of_norm

theorem ev_sub (a b : Series) (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev (a-b) t y = ev a t y - ev b t y := by
  unfold ev
  simp only [sub_apply, sub_mul]
  exact (summable_ev a t hy).of_norm.tsum_sub (summable_ev b t hy).of_norm

theorem ev_smul (c : ℝ) (a : Series) (t : Time) (y : ℝ) :
    ev (c • a) t y = c * ev a t y := by
  simp [ev, mul_assoc, tsum_mul_left]

theorem ev_conv (a b : Series) (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev (conv a b) t y = ev a t y * ev b t y := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_ev a t hy) (summable_ev b t hy)]
  apply tsum_congr
  intro n
  rw [conv_apply, sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [mul_apply, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

def mon (k : ℕ) (f : Coeff) : Series := lp.single 1 k f

theorem norm_mon (k : ℕ) (f : Coeff) : ‖mon k f‖ = ‖f‖ :=
  by rw [mon, lp.norm_single one_pos]

theorem ev_mon (k : ℕ) (f : Coeff) (t : Time) (y : ℝ) :
    ev (mon k f) t y = f t * (y / 8)^k := by
  unfold ev mon
  rw [tsum_eq_single k (fun j hj => by rw [lp.single_apply_ne _ _ _ hj]; simp)]
  rw [lp.single_apply_self]


end Series

end HarnackFlows.InverseConvex
