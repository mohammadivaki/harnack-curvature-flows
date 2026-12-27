import HarnackFlows.InverseConvex.Interior
import HarnackFlows.InverseConvex.Geometry

/-!
# A closed subinterval containing the two comparison times
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex.Axial


def window : Window where
  b := comparison.b
  hb := comparison.hb
  valid := comparison.regular
  start := comparison.first / 2
  stop := (comparison.second + comparison.b) / 2
  start_pos := half_pos comparison.pos
  start_stop := by linarith [comparison.pos,comparison.lt,comparison.last]
  stop_lt := by linarith [comparison.last]

def time₁ := comparison.first - window.start
def time₂ := comparison.second - window.start

theorem time₁_pos : 0 < time₁ := sub_pos.mpr (half_lt_self comparison.pos)
theorem time_lt : time₁ < time₂ := sub_lt_sub_right comparison.lt _
theorem time₂_lt : time₂ < window.stop - window.start := by
  refine sub_lt_sub_right ?_ _
  change comparison.second < (comparison.second + comparison.b) / 2
  linarith [comparison.last]

theorem first_eq : window.start + time₁ = comparison.first := add_sub_cancel _ _
theorem second_eq : window.start + time₂ = comparison.second := add_sub_cancel _ _

open Critical.Ellipsoid

theorem rise :
    (⨆ v : Sphere3, u (window.start + time₁, y v)) <
    ⨆ v : Sphere3, u (window.start + time₂, y v) := by
  rw [first_eq, second_eq]
  exact comparison.increase y bounds equator y_equator

end HarnackFlows.InverseConvex.Axial
