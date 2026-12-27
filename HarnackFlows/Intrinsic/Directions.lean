import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Spatial and material derivatives for the cross curvature flow

Work in a time-independent coordinate frame of a three-dimensional manifold.
The algebra `R` consists of smooth scalar functions on a space-time patch.
Separating the identities of derivations from the choice of chart lets us
perform the change from (1.2) to (1.1) locally, without a global immersion.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

abbrev Vec3 (R : Type*) := Fin 3 → R
abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R
abbrev DiffOp (R : Type*) [CommRing R] [Algebra ℝ R] := Derivation ℝ R R

namespace DiffOp

/-- Apply a derivative to the components of a field. -/
def vec (D : DiffOp R) (X : Vec3 R) : Vec3 R := fun i => D (X i)

/-- Apply a derivative to the entries of a matrix. -/
def mat (D : DiffOp R) (A : Mat3 R) : Mat3 R := A.map D

variable (D : DiffOp R)

lemma vec_add (X Y : Vec3 R) : vec D (X+Y) = vec D X + vec D Y := by
  ext i
  exact map_add D _ _

lemma vec_sub (X Y : Vec3 R) : vec D (X-Y) = vec D X - vec D Y := by
  ext i
  exact map_sub D _ _

lemma vec_smul (a : R) (X : Vec3 R) :
    vec D (a • X) = D a • X + a • vec D X := by
  ext i
  simpa only [smul_eq_mul, add_comm, mul_comm, Pi.smul_apply, Pi.add_apply, vec]
    using D.leibniz a (X i)

lemma vec_mulVec (A : Mat3 R) (X : Vec3 R) :
    vec D (A *ᵥ X) = mat D A *ᵥ X + A *ᵥ vec D X := by
  ext i
  simp only [vec, mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    Pi.add_apply, mat, Matrix.map_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma trace_deriv (A : Mat3 R) : D A.trace = (mat D A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, mat, Matrix.map_apply]

end DiffOp

/-- The three spatial derivatives and the time derivative in fixed labels. -/
structure Directions (R : Type*) [CommRing R] [Algebra ℝ R] where
  dx : Fin 3 → DiffOp R
  time : DiffOp R
  commute : ∀ i j a, dx i (dx j a) = dx j (dx i a)
  mixed : ∀ i a, time (dx i a) = dx i (time a)

namespace Directions
variable (d : Directions R) (X Y Z V : Vec3 R) (a : R)

/-- Directional differentiation of a scalar. -/
def along (X : Vec3 R) : DiffOp R := ∑ i, X i • d.dx i

lemma along_apply : d.along X a = ∑ i, X i * d.dx i a := by
  simp [along]

/-- Ordinary derivative in the fixed frame. -/
def diff (X Y : Vec3 R) : Vec3 R := DiffOp.vec (d.along X) Y

/-- The spatial derivative of a vector field. -/
def jac (X : Vec3 R) : Mat3 R := fun i j => d.dx j (X i)

lemma jac_apply : d.jac Y *ᵥ X = d.diff X Y := by
  ext i
  simp only [mulVec, dotProduct, diff, DiffOp.vec, along_apply, jac, mul_comm]

lemma along_sub : d.along (X-Y) a = d.along X a - d.along Y a := by
  simp only [along_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma diff_sub_left : d.diff (X-Y) Z = d.diff X Z - d.diff Y Z := by
  simp only [← jac_apply, Matrix.mulVec_sub]

lemma diff_sub_right : d.diff X (Y-Z) = d.diff X Y - d.diff X Z :=
  DiffOp.vec_sub _ _ _

lemma diff_smul_right : d.diff X (a • Y) = d.along X a • Y + a • d.diff X Y :=
  DiffOp.vec_smul _ _ _

def bracket (X Y : Vec3 R) : Vec3 R := d.diff X Y - d.diff Y X

lemma commute_along :
    d.along X (d.along Y a) = d.along (d.diff X Y) a +
      ∑ i, ∑ j, X i * Y j * d.dx i (d.dx j a) := by
  simp only [along_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.mul_sum, Finset.sum_add_distrib, diff, DiffOp.vec, Finset.sum_mul]
  rw [add_comm, Finset.sum_comm (f := fun i j => Y i * (X j * d.dx j (d.dx i a)))]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

lemma bracket_apply :
    d.along (d.bracket X Y) a = d.along X (d.along Y a) - d.along Y (d.along X a) := by
  rw [bracket, along_sub, commute_along, commute_along d Y X, add_sub_add_comm]
  have h : (∑ i, ∑ j, X i * Y j * d.dx i (d.dx j a)) =
      ∑ i, ∑ j, Y i * X j * d.dx i (d.dx j a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (X j), d.commute]
  rw [h, sub_self, add_zero]

lemma time_along :
    d.time (d.along X a) =
      d.along (DiffOp.vec d.time X) a + d.along X (d.time a) := by
  simp only [along_apply, map_sum, Derivation.leibniz, smul_eq_mul, mixed, DiffOp.vec,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The derivative in the parametrization (1.1). -/
def material (V : Vec3 R) : DiffOp R := d.time - d.along V

lemma material_apply : d.material V a = d.time a - d.along V a := rfl

/-- Transport of spatial vector fields by the change of labels. -/
def transport (V X : Vec3 R) : Vec3 R := DiffOp.vec (d.material V) X + d.diff X V

lemma transport_time :
    d.transport V X = DiffOp.vec d.time X - d.bracket V X := by
  rw [transport, bracket]
  change DiffOp.vec d.time X - d.diff V X + d.diff X V = _
  abel

lemma material_along :
    d.material V (d.along X a) =
      d.along (d.transport V X) a + d.along X (d.material V a) := by
  rw [material_apply, time_along, transport_time, along_sub, bracket_apply,
    material_apply, map_sub]
  abel

lemma material_diff :
    DiffOp.vec (d.material V) (d.diff X Y) =
      d.diff (d.transport V X) Y + d.diff X (DiffOp.vec (d.material V) Y) := by
  ext i
  exact d.material_along X V (Y i)

lemma bracket_diff :
    d.diff (d.bracket X Y) Z = d.diff X (d.diff Y Z) - d.diff Y (d.diff X Z) := by
  ext i
  exact d.bracket_apply X Y (Z i)

lemma diff_add_right : d.diff X (Y+Z) = d.diff X Y + d.diff X Z :=
  DiffOp.vec_add _ _ _

lemma transport_bracket :
    d.transport V (d.bracket X Y) =
      d.bracket (d.transport V X) Y + d.bracket X (d.transport V Y) := by
  rw [transport, bracket_diff]
  simp only [bracket, DiffOp.vec_sub, material_diff]
  simp only [transport, diff_add_right]
  abel

lemma transport_sub : d.transport V (X-Y) = d.transport V X - d.transport V Y := by
  simp only [transport, DiffOp.vec_sub, diff_sub_left]
  abel

end Directions

end HarnackFlows.CrossCurvature
