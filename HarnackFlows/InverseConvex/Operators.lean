import HarnackFlows.InverseConvex.SeriesDerivatives

/-!
# The two principal radii and their differential operators

For a support function depending on $y=z^2$, put
$r=s-2ys_y$ and $D=(1-y)(2s_y+4ys_{yy})/3$.
The radii are $r,r,r+3D$. The mean radius is $L=r+D$.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def parallelR (y a b : ℝ) := a - 2*y*b

def deviation (y b c : ℝ) := (1-y) * (2*b+4*y*c) / 3

def meanR (y a b c : ℝ) := parallelR y a b + deviation y b c

def meridianR (y a b c : ℝ) := parallelR y a b + 3 * deviation y b c

namespace Series

variable (q : Series) (t : Time) {y : ℝ}

theorem dtJet_value (y : ℝ) : dtJet q 0 (t.val,y) = ev q t y := by
  simp [dtJet, dtTerm, extend, basis_zero, ev]

theorem term_value (j n : ℕ) (y : ℝ) :
    term (Z q) j n (t.val,y) = K q n t * basis n j y := by
  simp [term, primitive_Z]

theorem jet_value (y : ℝ) : jet (Z q) 0 (t.val,y) = ev (K q) t y := by
  simp [jet, term_value, basis_zero, ev]

def aux (y : ℝ) (n : ℕ) :=
  (2 * term (Z q) 1 n (t.val,y) + 4*y * term (Z q) 2 n (t.val,y)) / 3

theorem aux_eq (y : ℝ) (n : ℕ) :
    aux q t y n = K q n t * ((4*(n:ℝ)-2) * basis n 1 y) / 3 := by
  simp only [aux, term_value]
  linear_combination (4/3 * K q n t) * basis_second n y

theorem aux_shift (y : ℝ) (n : ℕ) :
    aux q t y (n+1) = shift q n t * (y / 8)^n := by
  rw [aux_eq, shift_apply, basis_next, basis_zero, off]
  push_cast
  ring

theorem aux_lower (y : ℝ) (n : ℕ) :
    y * aux q t y n = lower q n t * (y / 8)^n := by
  rw [aux_eq, lower_apply, smul_apply, smul_eq_mul, off, ← basis_zero]
  linear_combination (K q n t * (4*(n:ℝ)-2) / 3) * basis_first n y

theorem aux_diag (y : ℝ) (n : ℕ) :
    diag q n t * (y / 8)^n =
      2*y*term (Z q) 1 n (t.val,y) + lower q n t * (y / 8)^n := by
  rw [diag_apply, lower_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    rate, off, ← basis_zero, term_value]
  linear_combination (-2 * K q n t) * basis_first n y

theorem ev_shift (hy : |y| < 2) :
    ev (shift q) t y =
      (2 * jet (Z q) 1 (t.val,y) + 4*y * jet (Z q) 2 (t.val,y)) / 3 := by
  have h₁ := (term_sum (Z q) 1 (box_mem t hy)).of_norm.mul_left (2:ℝ)
  have h₂ := (term_sum (Z q) 2 (box_mem t hy)).of_norm.mul_left (4*y)
  have ha : Summable (aux q t y) := (h₁.add h₂).div_const _
  have hz : aux q t y 0 = 0 := by simp [aux_eq, basis]
  calc
    _ = ∑' n, aux q t y (n+1) := tsum_congr fun n => (aux_shift q t y n).symm
    _ = ∑' n, aux q t y n := by rw [ha.tsum_eq_zero_add, hz, zero_add]
    _ = _ := by
      unfold aux jet
      rw [tsum_div_const, h₁.tsum_add h₂, tsum_mul_left, tsum_mul_left]

theorem ev_lower (hy : |y| < 2) : ev (lower q) t y = y * ev (shift q) t y := by
  have ha : Summable (aux q t y) := (summable_nat_add_iff 1).mp
    (by simpa only [aux_shift] using (summable_ev (shift q) t hy).of_norm)
  have hz : aux q t y 0 = 0 := by simp [aux_eq, basis]
  calc
    _ = ∑' n, y * aux q t y n := tsum_congr fun n => (aux_lower q t y n).symm
    _ = _ := by rw [tsum_mul_left, ha.tsum_eq_zero_add, hz, zero_add]; simp [aux_shift, ev]

theorem ev_diag (hy : |y| < 2) :
    ev (diag q) t y = 2*y*jet (Z q) 1 (t.val,y) + ev (lower q) t y := by
  unfold ev jet
  simp_rw [aux_diag]
  rw [((term_sum (Z q) 1 (box_mem t hy)).of_norm.mul_left (2*y)).tsum_add
    (summable_ev (lower q) t hy).of_norm, tsum_mul_left]

theorem ev_D (hy : |y| < 2) :
    ev (D q) t y = deviation y (jet (Z q) 1 (t.val,y)) (jet (Z q) 2 (t.val,y)) := by
  rw [D, ev_sub _ _ _ hy, ev_lower q t hy, ev_shift q t hy]
  unfold deviation
  ring

theorem ev_L (hy : |y| < 2) :
    ev (L q) t y = meanR y (jet (Z q) 0 (t.val,y))
      (jet (Z q) 1 (t.val,y)) (jet (Z q) 2 (t.val,y)) := by
  rw [L, base, ev_sub _ _ _ hy, ev_add _ _ _ hy, ev_diag q t hy,
    ev_lower q t hy, ev_shift q t hy, jet_value]
  unfold meanR parallelR deviation
  ring

end Series

end HarnackFlows.InverseConvex
