import HarnackFlows.Critical.Profiles
import HarnackFlows.Geometry.AffineMetric
import HarnackFlows.Geometry.Hypersurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Normal coordinates on the unit three-sphere

The axial vector `axis` determines the meridian direction `A v`. The two
poles, where this direction vanishes, are included.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Critical

namespace Ellipsoid

open Profile

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev S := Metric.sphere (0 : V) 1
abbrev E := EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

local instance rank : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩

theorem connected : ConnectedSpace S := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  norm_num [V]

def axis : V := EuclideanSpace.single 0 1

theorem single_unit (i : Fin 4) : ‖(EuclideanSpace.single i (1 : ℝ) : V)‖ = 1 := by
  have he : ‖(EuclideanSpace.single i (1 : ℝ) : V)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : V)]

theorem axis_norm : ‖axis‖ = 1 := single_unit _

theorem normal_norm (v : S) : ‖(v : V)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using v.property

theorem unit (v : S) : ⟪(v : V), (v : V)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, normal_norm, one_pow]

def z (v : S) : ℝ := ⟪axis, (v : V)⟫

def y (v : S) : ℝ := z v ^ 2

theorem bounds (v : S) : y v ∈ Icc (0:ℝ) 1 := by
  have h := abs_real_inner_le_norm axis (v : V)
  rw [axis_norm,normal_norm,one_mul] at h
  refine ⟨sq_nonneg _,?_⟩
  unfold y z
  nlinarith [abs_nonneg ⟪axis,(v : V)⟫,sq_abs ⟪axis,(v : V)⟫]

def equator : S := ⟨EuclideanSpace.single 1 1, by
  rw [Metric.mem_sphere, dist_zero_right, single_unit]⟩

theorem y_equator : y equator = 0 := by
  simp [y,z,equator,axis,EuclideanSpace.inner_single_left]

def A (v : S) : V := axis - z v • (v : V)

theorem normal_A (v : S) : ⟪(v : V), A v⟫ = 0 := by
  rw [A, inner_sub_right, real_inner_smul_right, unit, real_inner_comm]
  unfold z
  ring

theorem axis_A (v : S) : ⟪axis, A v⟫ = 1 - y v := by
  rw [A, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, axis_norm]
  unfold y z
  ring

def incl (v : S) : TangentSpace I v →L[ℝ] V := mvfderiv I ((↑) : S → V) v

theorem coe_smooth : ContMDiff I 𝓘(ℝ,V) ∞ ((↑) : S → V) := contMDiff_coe_sphere

theorem incl_injective (v : S) : Injective (incl v) := injective_mvfderiv_subtypeVal_sphere v

theorem incl_range (v : S) : (incl v).range = (ℝ ∙ (v : V))ᗮ := range_mvfderiv_subtypeVal v

theorem incl_orth (v : S) (w : TangentSpace I v) : ⟪(v : V), incl v w⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← incl_range]
  exact ⟨w,rfl⟩

theorem incl_ne (v : S) {w : TangentSpace I v} (hw : w ≠ 0) : incl v w ≠ 0 :=
  (map_ne_zero_iff _ (incl_injective v)).mpr hw

theorem incl_A (v : S) (w : TangentSpace I v) : ⟪A v,incl v w⟫ = ⟪axis,incl v w⟫ := by
  rw [A, inner_sub_left, real_inner_smul_left, incl_orth, mul_zero, sub_zero]

theorem A_mem (v : S) : ∃ w, incl v w = A v := by
  change A v ∈ (incl v).range
  rw [incl_range, Submodule.mem_orthogonal_singleton_iff_inner_right, normal_A]

/-- The spatial differential, viewed as a map on the ambient tangent plane. -/
def radii (t : ℝ) (v : S) (u : V) : V :=
  r t (y v) • (u + (β t / q t (y v) * ⟪axis,u⟫) • A v)

theorem radii_orth (t : ℝ) (v : S) (w : TangentSpace I v) :
    ⟪(v : V), radii t v (incl v w)⟫ = 0 := by
  simp [radii, real_inner_smul_right, inner_add_right, normal_A, incl_orth]

theorem radii_pos (t : ℝ) (v : S) {w : TangentSpace I v} (hw : w ≠ 0) :
    0 < ⟪incl v w, radii t v (incl v w)⟫ := by
  have hin : 0 < ⟪incl v w,incl v w⟫ := real_inner_self_pos.mpr (incl_ne v hw)
  have he : ⟪incl v w,A v⟫ = ⟪axis,incl v w⟫ := (real_inner_comm _ _).trans (incl_A v w)
  rw [radii, real_inner_smul_right, inner_add_right, real_inner_smul_right, he, mul_assoc]
  apply mul_pos (r_pos t (bounds v).1)
  exact add_pos_of_pos_of_nonneg hin (mul_nonneg (div_pos (β_pos t)
    (q_pos t (bounds v).1)).le (mul_self_nonneg _))

theorem radii_ne (t : ℝ) (v : S) {w : TangentSpace I v} (hw : w ≠ 0) :
    radii t v (incl v w) ≠ 0 := by
  intro he
  have h := radii_pos t v hw
  rw [he, inner_zero_right] at h
  exact lt_irrefl _ h

theorem radii_axis (t : ℝ) (v : S) (u : V) :
    ⟪axis,radii t v u⟫ = (r t (y v) * ratio t (y v)) * ⟪axis,u⟫ := by
  rw [radii, real_inner_smul_right, inner_add_right, real_inner_smul_right, axis_A, ratio]
  have hq := q_pos t (bounds v).1
  field_simp
  unfold q
  ring

theorem radii_horizontal (t : ℝ) (v : S) {u : V} (hu : ⟪axis,u⟫ = 0) :
    radii t v u = r t (y v) • u := by simp [radii,hu]

end Ellipsoid

end HarnackFlows.Critical
