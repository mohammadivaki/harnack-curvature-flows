import HarnackFlows.InverseConvex.Polynomial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A solution in the space of absolutely summable coefficients

Write $s=1+tψ+Kq$, $L s=1+U$, $D s=V$, and $s_t=ψ+Z$.
Multiplication by $L s$ in the speed equation gives
$(ψ+Z)(1+U)=ψ((1+U)^2+V^2/4)$.
After moving the diagonal to the left this is the fixed point
equation below. All estimates use the same coefficient norm.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


namespace Series

def U (q : Series) := startL + L q
def V (q : Series) := startD + D q
def A (q : Series) := corr + (conv psi (U q) - Z q)
def B (q : Series) := (1/4 : ℝ) • conv psi (V q)
def step (q : Series) :=
  base q + startL + (conv (A q) (U q) + conv (B q) (V q))

def Small (q : Series) : Prop := ‖q‖ ≤ 1 / 1000

variable {q p : Series}

theorem U_small (hq : Small q) : ‖U q‖ ≤ 3 / 1000 := by
  refine (norm_add_le _ _).trans ((add_le_add startL_le (L_le q)).trans ?_)
  unfold Small at hq
  linarith

theorem V_small (hq : Small q) : ‖V q‖ ≤ 3 / 1000 := by
  refine (norm_add_le _ _).trans ((add_le_add startD_le (D_le q)).trans ?_)
  unfold Small at hq
  linarith

theorem A_small (hq : Small q) : ‖A q‖ ≤ 9 / 1000 := by
  have hh : ‖conv psi (U q)‖ ≤ 2 * (3/1000) :=
    (norm_conv _ _).trans (mul_le_mul psi_le (U_small hq) (norm_nonneg _) (by norm_num))
  refine (norm_add_le _ _).trans ((add_le_add corr_le
    ((norm_sub_le _ _).trans (add_le_add hh (Z_le q)))).trans ?_)
  unfold Small at hq
  linarith

theorem B_small (hq : Small q) : ‖B q‖ ≤ 2 / 1000 := by
  rw [B, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  have hh : ‖conv psi (V q)‖ ≤ 2 * (3/1000) :=
    (norm_conv _ _).trans (mul_le_mul psi_le (V_small hq) (norm_nonneg _) (by norm_num))
  linarith

theorem step_small (hq : Small q) : Small (step q) := by
  have h₁ := (norm_conv _ _).trans
    (mul_le_mul (A_small hq) (U_small hq) (norm_nonneg _) (by norm_num))
  have h₂ := (norm_conv _ _).trans
    (mul_le_mul (B_small hq) (V_small hq) (norm_nonneg _) (by norm_num))
  unfold Small at *
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (base_le q) startL_le))
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans ?_)
  linarith

theorem U_lip (q p : Series) : ‖U q - U p‖ ≤ 2 * ‖q-p‖ := by
  rw [U, U, add_sub_add_left_eq_sub, ← L_sub]
  exact L_le _

theorem V_lip (q p : Series) : ‖V q - V p‖ ≤ 2 * ‖q-p‖ := by
  rw [V, V, add_sub_add_left_eq_sub, ← D_sub]
  exact D_le _

theorem psi_lip (a b : Series) : ‖conv psi a - conv psi b‖ ≤ 2 * ‖a-b‖ := by
  rw [← conv_sub_right]
  exact (norm_conv _ _).trans (mul_le_mul_of_nonneg_right psi_le (norm_nonneg _))

theorem A_lip (q p : Series) : ‖A q - A p‖ ≤ 6 * ‖q-p‖ := by
  rw [A, A, add_sub_add_left_eq_sub, sub_sub_sub_comm, ← Z_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (psi_lip _ _) (Z_le _)).trans ?_)
  linarith [U_lip q p]

theorem B_lip (q p : Series) : ‖B q - B p‖ ≤ ‖q-p‖ := by
  rw [B, B, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  linarith [psi_lip (V q) (V p), V_lip q p]

theorem step_lip (hq : Small q) (hp : Small p) :
    ‖step q - step p‖ ≤ 1/2 * ‖q-p‖ := by
  have h₁ := (norm_conv_sub (A q) (U q) (A p) (U p)).trans (add_le_add
    (mul_le_mul (A_lip q p) (U_small hq) (norm_nonneg _) (by positivity))
    (mul_le_mul (A_small hp) (U_lip q p) (norm_nonneg _) (by norm_num)))
  have h₂ := (norm_conv_sub (B q) (V q) (B p) (V p)).trans (add_le_add
    (mul_le_mul (B_lip q p) (V_small hq) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (B_small hp) (V_lip q p) (norm_nonneg _) (by norm_num)))
  rw [step, step, add_sub_add_comm, add_sub_add_right_eq_sub, ← base_sub,
    add_sub_add_comm (conv _ _)]
  refine (norm_add_le _ _).trans ((add_le_add (base_le _)
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans ?_)
  linarith [norm_nonneg (q-p)]

open scoped NNReal in
theorem exists_solution : ∃ q, Small q ∧ step q = q := by
  let s := {q : Series | Small q}
  have hc : IsClosed s := isClosed_le continuous_norm continuous_const
  have hm : MapsTo step s s := fun _ h => step_small h
  have h : ContractingWith (1/2 : ℝ≥0) (hm.restrict step s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (step x.val) (step y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    norm_num
    exact step_lip x.property y.property
  have h0 : (0 : Series) ∈ s := by simp [s, Small]
  obtain ⟨q,hq,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    hc.isComplete hm h h0 (edist_ne_top _ _)
  exact ⟨q,hq,hfix⟩

def sol : Series := exists_solution.choose

theorem sol_small : Small sol := exists_solution.choose_spec.1
theorem sol_eq : step sol = sol := exists_solution.choose_spec.2

theorem equation {q : Series} (hq : step q = q) (t : Time) {y : ℝ} (hy : |y| < 2) :
    (ψ y + ev (Z q) t y) * (1 + ev (U q) t y) =
      ψ y * ((1 + ev (U q) t y)^2 + (ev (V q) t y)^2 / 4) := by
  have h := congrArg (fun r => ev r t y) hq
  change ev (step q) t y = ev q t y at h
  have h₁ : ev (U q) t y = ev startL t y + (ev (base q) t y - ev (diag q) t y) := by
    rw [U, L, ev_add _ _ _ hy, ev_sub _ _ _ hy]
  have h₂ : ev (Z q) t y = ev q t y - ev (diag q) t y := ev_sub _ _ _ hy
  simp only [step, A, B, ev_add _ _ _ hy, ev_sub _ _ _ hy, ev_conv _ _ _ hy, ev_smul,
    ev_psi t hy, ev_corr t hy] at h
  linear_combination -h - h₁ + h₂

end Series

end HarnackFlows.InverseConvex
