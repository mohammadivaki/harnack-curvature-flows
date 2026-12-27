import HarnackFlows.InverseConvex.Damping

/-!
# The diagonal solution operator and the shift

On $y^n$ the mean radius operator has diagonal entry $1-λ_n$ and
coefficient $d_n$ at degree $n-1$. We solve for the part with diagonal
$-λ_n$ first. The remaining shift has norm at most $1/8$ in the scaled basis.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def rate (n : ℕ) : ℝ := 4 * (n:ℝ) * (n+1) / 3

def off (n : ℕ) : ℝ := 2 * (n:ℝ) * (2*n-1) / 3

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n := by unfold rate; positivity

theorem off_nonneg (n : ℕ) : 0 ≤ off n := by
  cases n with
  | zero => simp [off]
  | succ n =>
    unfold off
    push_cast
    have h : 0 ≤ 2*((n:ℝ)+1)-1 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    positivity

theorem off_le (n : ℕ) : off n ≤ rate n := by
  unfold off rate
  linarith [Nat.cast_nonneg (α := ℝ) n]

namespace Series

def lift (q : Series) (a : ℕ → Coeff) (C : ℝ) (h : ∀ n, ‖a n‖ ≤ C * ‖q n‖) : Series :=
  mk a (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h ((summable_norm q).mul_left C))

theorem lift_le (q : Series) (a : ℕ → Coeff) (C : ℝ) (h : ∀ n, ‖a n‖ ≤ C * ‖q n‖) :
    ‖lift q a C h‖ ≤ C * ‖q‖ := by
  rw [norm_eq, norm_eq q, ← tsum_mul_left]
  exact (summable_norm _).tsum_le_tsum h ((summable_norm q).mul_left C)

def tail (q : Series) : Series :=
  mk (fun n => q (n+1)) ((summable_nat_add_iff 1).mpr (summable_norm q))

theorem tail_sub (q p : Series) : tail (q-p) = tail q - tail p := by
  ext n
  rfl

theorem tail_le (q : Series) : ‖tail q‖ ≤ ‖q‖ := by
  rw [norm_eq q, (summable_norm q).tsum_eq_zero_add, norm_eq]
  exact le_add_of_nonneg_left (norm_nonneg _)

def K (q : Series) : Series :=
  lift q (fun n => damp (rate n) (q n)) T (fun n => damp_norm (rate_nonneg n) _)

theorem K_apply (q : Series) (n : ℕ) : K q n = damp (rate n) (q n) := rfl

theorem K_le (q : Series) : ‖K q‖ ≤ T * ‖q‖ := lift_le q _ _ _

theorem K_sub (q p : Series) : K (q-p) = K q - K p := by
  apply lp.ext
  funext n
  exact damp_sub (rate n) (q n) (p n)

theorem scaled_le (q : Series) (b : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (he : ∀ n, b n ≤ rate n) (n : ℕ) :
    ‖b n • K q n‖ ≤ 1 * ‖q n‖ := by
  rw [norm_smul, Real.norm_of_nonneg (hb n), one_mul]
  exact (mul_le_mul_of_nonneg_right (he n) (norm_nonneg _)).trans (damp_scaled (rate_nonneg n) _)

def diag (q : Series) : Series :=
  lift q (fun n => rate n • K q n) 1 (scaled_le q rate rate_nonneg fun _ => le_rfl)

def lower (q : Series) : Series :=
  lift q (fun n => off n • K q n) 1 (scaled_le q off off_nonneg off_le)

theorem diag_apply (q : Series) (n : ℕ) : diag q n = rate n • K q n := rfl
theorem lower_apply (q : Series) (n : ℕ) : lower q n = off n • K q n := rfl

theorem diag_le (q : Series) : ‖diag q‖ ≤ ‖q‖ :=
  (lift_le q _ _ (scaled_le q rate rate_nonneg fun _ => le_rfl)).trans (one_mul _).le

theorem lower_le (q : Series) : ‖lower q‖ ≤ ‖q‖ :=
  (lift_le q _ _ (scaled_le q off off_nonneg off_le)).trans (one_mul _).le

theorem diag_sub (q p : Series) : diag (q-p) = diag q - diag p := by
  ext n
  simp only [diag_apply, K_sub, sub_apply, smul_sub]

theorem lower_sub (q p : Series) : lower (q-p) = lower q - lower p := by
  ext n
  simp only [lower_apply, K_sub, sub_apply, smul_sub]

def shift (q : Series) := (1/8 : ℝ) • tail (lower q)
def base (q : Series) := K q + shift q
def L (q : Series) := base q - diag q
def D (q : Series) := shift q - lower q
def Z (q : Series) := q - diag q

theorem primitive_Z (q : Series) (n : ℕ) (t : Time) :
    primitive (Z q n) t = K q n t := primitive_damped (rate n) (q n) t

theorem shift_apply (q : Series) (n : ℕ) (t : Time) :
    shift q n t = 1/8 * (off (n+1) * K q (n+1) t) := rfl

theorem shift_sub (q p : Series) : shift (q-p) = shift q - shift p := by
  rw [shift, lower_sub, tail_sub, smul_sub]
  rfl

theorem base_sub (q p : Series) : base (q-p) = base q - base p := by
  simp only [base, K_sub, shift_sub]
  abel

theorem L_sub (q p : Series) : L (q-p) = L q - L p := by
  simp only [L, base_sub, diag_sub]
  abel

theorem D_sub (q p : Series) : D (q-p) = D q - D p := by
  simp only [D, shift_sub, lower_sub]
  abel

theorem Z_sub (q p : Series) : Z (q-p) = Z q - Z p := by
  simp only [Z, diag_sub]
  abel

theorem shift_le (q : Series) : ‖shift q‖ ≤ 1/8 * ‖q‖ := by
  rw [shift, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)]
  exact mul_le_mul_of_nonneg_left ((tail_le _).trans (lower_le _)) (by norm_num)

theorem base_le (q : Series) : ‖base q‖ ≤ 1/5 * ‖q‖ := by
  refine (norm_add_le _ _).trans ((add_le_add (K_le q) (shift_le q)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [T]) (norm_nonneg _)

theorem L_le (q : Series) : ‖L q‖ ≤ 2 * ‖q‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (base_le q) (diag_le q)).trans ?_)
  linarith [norm_nonneg q]

theorem D_le (q : Series) : ‖D q‖ ≤ 2 * ‖q‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (shift_le q) (lower_le q)).trans ?_)
  linarith [norm_nonneg q]

theorem Z_le (q : Series) : ‖Z q‖ ≤ 2 * ‖q‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (diag_le q)).trans ?_)
  rw [two_mul]

end Series

end HarnackFlows.InverseConvex
