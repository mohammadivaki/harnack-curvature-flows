import HarnackFlows.InverseConvex.Linear

/-!
# The anisotropy and the first variation at the sphere
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def ψ (y : ℝ) : ℝ := 1 + ε * (12*y + 5*y^2)
def firstL (y : ℝ) : ℝ := 1 + 8*ε - 35*ε*y^2
def firstD (y : ℝ) : ℝ := (1-y) * (8*ε + 20*ε*y)

theorem ψ_pos {y : ℝ} (hy : 0 ≤ y) : 0 < ψ y := by
  have := ε_pos
  unfold ψ
  positivity

namespace Series

instance time_nonempty : Nonempty Time := ⟨clip 0⟩

def clock : Coeff := ⟨fun t => t.val, continuous_subtypeVal⟩

theorem clock_le : ‖clock‖ ≤ T := by
  refine (clock.norm_le T_pos.le).mpr fun t => ?_
  exact (Real.norm_of_nonneg t.property.1).le.trans t.property.2

def corr := (ε * 96) • mon 1 1 + (ε * 320) • mon 2 1

def psi := mon 0 1 + corr

def startL := (1 + 8*ε) • mon 0 clock - (2240*ε) • mon 2 clock

def startD := (8*ε) • mon 0 clock + (96*ε) • mon 1 clock - (1280*ε) • mon 2 clock

theorem ev_corr (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev corr t y = ψ y - 1 := by
  rw [corr, ev_add _ _ _ hy, ev_smul, ev_smul, ev_mon, ev_mon, one_apply]
  unfold ψ
  ring

theorem ev_psi (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev psi t y = ψ y := by
  rw [psi, ev_add _ _ _ hy, ev_corr t hy, ev_mon, one_apply]
  ring

theorem ev_startL (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev startL t y = t.val * firstL y := by
  rw [startL, ev_sub _ _ _ hy, ev_smul, ev_smul, ev_mon, ev_mon]
  change _ * (t.val * _) - _ * (t.val * _) = _
  unfold firstL
  ring

theorem ev_startD (t : Time) {y : ℝ} (hy : |y| < 2) :
    ev startD t y = t.val * firstD y := by
  rw [startD, ev_sub _ _ _ hy, ev_add _ _ _ hy, ev_smul, ev_smul, ev_smul,
    ev_mon, ev_mon, ev_mon]
  change _ * (t.val * _) + _ * (t.val * _) - _ * (t.val * _) = _
  unfold firstD
  ring

theorem corr_le : ‖corr‖ ≤ 1 / 1000 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mon, norm_mon, norm_one]
  norm_num [ε]

theorem psi_le : ‖psi‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ((add_le_add le_rfl corr_le).trans ?_)
  rw [norm_mon, norm_one]
  norm_num

theorem term_le (c : ℝ) (k : ℕ) :
    ‖c • mon k clock‖ ≤ |c| * T := by
  rw [norm_smul, norm_mon, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left clock_le (abs_nonneg _)

theorem startL_le : ‖startL‖ ≤ 1 / 1000000 := by
  refine (norm_sub_le _ _).trans ((add_le_add (term_le _ _) (term_le _ _)).trans ?_)
  norm_num [T,ε]

theorem startD_le : ‖startD‖ ≤ 1 / 1000000 := by
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (term_le _ _) (term_le _ _))) (term_le _ _)).trans ?_)
  norm_num [T,ε]

end Series

end HarnackFlows.InverseConvex
