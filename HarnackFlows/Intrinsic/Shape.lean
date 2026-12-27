import HarnackFlows.Intrinsic.Connection

/-!
# Recovering the smooth shape operator

At a fixed time, a local isometric embedding gives the shape operator up
to sign. Negative sectional curvature determines the positive choice.
In §6 the matrix of the cross curvature tensor in an orthonormal frame
is `K h`. Thus the metric variation determines the endomorphism `K A`.
Its determinant is `K^4`. Taking the positive fourth root recovers a
smooth speed and a smooth shape operator as functions of space and time.
This argument uses no time derivative of an embedding.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix

/-- Slice identities satisfied by the positive shape operator. The
embeddings used to produce them may be unrelated at distinct times. -/
structure Shape [T2Space M] (b : Metric I M) where
  A : ∀ _t : ℝ, ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x
  positive : ∀ t ∈ Ioo 0 b.T, ∀ x v, v ≠ 0 → 0 < b.g t x (A t x v) v
  det_pos : ∀ t ∈ Ioo 0 b.T, ∀ x, 0 < LinearMap.det (A t x)
  adjoint : ∀ t ∈ Ioo 0 b.T, ∀ x v w, b.g t x (A t x v) w = b.g t x v (A t x w)
  variation : ∀ t ∈ Ioo 0 b.T, ∀ x v w,
    deriv (fun r => b.g r x v w) t = 2 * LinearMap.det (A t x) * b.g t x v (A t x w)
  gauss : ∀ t ∈ Ioo 0 b.T, ∀ x v w z,
    letI := nondegLCContMDiff (b.g t)
    (b.g t).leviCivitaConnection.curvatureTensor x v w z =
      b.g t x (A t x v) z • A t x w - b.g t x (A t x w) z • A t x v
  codazzi : ∀ t ∈ Ioo 0 b.T, ∀ x, ∀ X Y : ∀ y : M, TangentSpace I y,
    MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (X y)) x →
    MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y y)) x →
    (b.g t).leviCivitaConnection (fun y => A t y (Y y)) x (X x) -
      (b.g t).leviCivitaConnection (fun y => A t y (X y)) x (Y x) = A t x (mlieBracket I X Y x)

namespace Metric
variable (b : Metric I M) (c : Patch I M)

/-- Half the variation of the metric, with one index raised. -/
def rate : Mat3 (c.Ring b.T) :=
  (b.G c)⁻¹ * (algebraMap ℝ (c.Ring b.T) (1/2) • DiffOp.mat (c.directions b.T).time (b.G c))

lemma rate_equation : b.G c * b.rate c =
    algebraMap ℝ (c.Ring b.T) (1/2) • DiffOp.mat (c.directions b.T).time (b.G c) := by
  rw [rate, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (b.G_unit c), Matrix.one_mul]

lemma G_time {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) (i j : Fin 3) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ ((c.directions b.T).time (b.G c i j)) =
      deriv (fun r => b.g r x (c.e i x) (c.e j x)) t := by
  rw [c.time_eval]
  exact (c.temporal_eq _ hx (fun r hr => b.G_apply c i j hx hr) ht).deriv_eq

end Metric

namespace Shape

variable [T2Space M] {b : Metric I M} (s : Shape b) (c : Patch I M) {x : M} {t : ℝ}

/-- Gauss curvature of a slice. -/
def speed (x : M) (t : ℝ) : ℝ := LinearMap.det (s.A t x)

/-- Shape operator at a point in the coordinate frame. -/
def atFrame (hx : x ∈ c.U) (t : ℝ) : Mat3 ℝ :=
  LinearMap.toMatrix (c.basis x hx) (c.basis x hx) (s.A t x)

lemma atFrame_det (hx : x ∈ c.U) :
    (s.atFrame c hx t).det = s.speed x t := LinearMap.det_toMatrix _ _

lemma G_atFrame (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (i j : Fin 3) :
    (mat (c.atPoint b.T ⟨(x,t),hx,ht⟩) (b.G c) * s.atFrame c hx t) i j =
      b.g t x (c.e i x) (s.A t x (c.e j x)) := by
  let e := c.basis x hx
  let w := s.A t x (c.e j x)
  have he : w = ∑ k, e.repr w k • c.e k x := by
    simpa only [e, c.basis_eq] using (e.sum_repr w).symm
  change _ = b.g t x (c.e i x) w
  rw [he, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, atFrame, LinearMap.toMatrix_apply, c.basis_eq]
  rfl

lemma rate_eval (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    mat (c.atPoint b.T ⟨(x,t),hx,ht⟩) (b.rate c) =
      s.speed x t • s.atFrame c hx t := by
  let q := c.atPoint b.T ⟨(x,t),hx,ht⟩
  have he : mat q (b.G c) * mat q (b.rate c) =
      mat q (b.G c) * (s.speed x t • s.atFrame c hx t) := by
    rw [← mat_mul, b.rate_equation, mat_smul, AlgHom.commutes, Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      s.G_atFrame c hx ht]
    change (1/2 : ℝ) * (q ((c.directions b.T).time (b.G c i j))) = _
    rw [b.G_time c hx ht, s.variation t ht]
    unfold speed
    ring
  have hh := congrArg (fun N => (mat q (b.G c))⁻¹ * N) he
  have hunit : IsUnit (mat q (b.G c)).det := isUnit_iff_ne_zero.mpr (b.G_pos c hx ht).det_pos.ne'
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul] using hh

lemma rate_det (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (b.rate c).det = s.speed x t ^ 4 := by
  rw [mat_det, s.rate_eval c hx ht, Matrix.det_smul, Fintype.card_fin, atFrame_det]
  ring

include s in
lemma rate_pos (p : c.domain b.T) : 0 < c.atPoint b.T p (b.rate c).det := by
  rcases p with ⟨⟨x,t⟩,hx,ht⟩
  rw [s.rate_det c hx ht]
  exact pow_pos (s.det_pos t ht x) _

/-- Smooth scalar speed obtained from the time derivative of the metric. -/
def K : c.Ring b.T := c.fourthRoot b.T (b.rate c).det (s.rate_pos c)

lemma K_eval (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (s.K c) = s.speed x t :=
  c.fourthRoot_value _ _ _ _ (s.det_pos t ht x) (s.rate_det c hx ht)

lemma K_unit : IsUnit (s.K c) := by
  apply c.unit_of_ne_zero
  rintro ⟨⟨x,t⟩,hx,ht⟩
  rw [s.K_eval c hx ht]
  exact (s.det_pos t ht x).ne'

/-- The factor left after dividing the metric rate by the speed. -/
def shapeMatrix : Mat3 (c.Ring b.T) := (s.K_unit c).unit.inv • b.rate c

lemma rate_shape : b.rate c = s.K c • s.shapeMatrix c := by
  rw [shapeMatrix, smul_smul, show s.K c * (s.K_unit c).unit.inv = 1 from
    (s.K_unit c).unit.val_inv, one_smul]

lemma shape_eval (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    mat (c.atPoint b.T ⟨(x,t),hx,ht⟩) (s.shapeMatrix c) = s.atFrame c hx t := by
  have he := s.rate_eval c hx ht
  rw [s.rate_shape, mat_smul, s.K_eval c hx ht] at he
  ext i j
  apply mul_left_cancel₀ (s.det_pos t ht x).ne'
  exact congrArg (fun N => N i j) he

lemma shape_det : (s.shapeMatrix c).det = s.K c := by
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  rw [mat_det, s.shape_eval c hx ht, s.K_eval c hx ht, atFrame_det]

lemma shape_apply (X : Vec3 (c.Ring b.T)) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.field b.T (s.shapeMatrix c *ᵥ X) t x = s.A t x (c.field b.T X t x) := by
  rw [c.field_eval _ _ hx ht, c.field_eval _ X hx ht, vec_mulVec, s.shape_eval _ hx ht,
    atFrame, c.frame_mul]

/-- Matrix of the positive second fundamental form. -/
def Hmat : Mat3 (c.Ring b.T) := b.G c * s.shapeMatrix c

def second : LinearMap.BilinForm (c.Ring b.T) (Vec3 (c.Ring b.T)) :=
  Matrix.toBilin' (s.Hmat c)

lemma H_unit : IsUnit (s.Hmat c).det := by
  rw [Hmat, Matrix.det_mul, shape_det]
  exact (b.G_unit c).mul (s.K_unit c)

lemma second_right (X Y : Vec3 (c.Ring b.T)) :
    s.second c X Y = b.pairing c X (s.shapeMatrix c *ᵥ Y) := by
  rw [second, Hmat, Metric.pairing, Matrix.toBilin'_apply', Matrix.toBilin'_apply',
    Matrix.mulVec_mulVec]

lemma second_eval (X Y : Vec3 (c.Ring b.T)) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (s.second c X Y) =
      b.g t x (s.A t x (c.field b.T X t x)) (c.field b.T Y t x) := by
  rw [second_right, b.G_eval _ _ _ hx ht, s.shape_apply _ _ hx ht, s.adjoint t ht]

lemma second_left (X Y : Vec3 (c.Ring b.T)) :
    b.pairing c (s.shapeMatrix c *ᵥ X) Y = s.second c X Y := by
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  rw [b.G_eval _ _ _ hx ht, s.second_eval _ _ _ hx ht, s.shape_apply _ _ hx ht]

lemma second_symm (X Y : Vec3 (c.Ring b.T)) : s.second c X Y = s.second c Y X := by
  rw [second_right, b.G_symm, s.second_left]

lemma second_positive (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) (v : Vec3 ℝ) (hv : v ≠ 0) :
    0 < form (c.atPoint b.T ⟨(x,t),hx,ht⟩) (s.second c) v v := by
  rw [← form_constant, s.second_eval _ _ _ hx ht, c.field_constant _ _ hx ht]
  exact s.positive t ht x _ ((map_ne_zero_iff _ (c.frame x hx).injective).mpr hv)

lemma second_inverse (X Y : Vec3 (c.Ring b.T)) :
    s.second c X ((s.Hmat c)⁻¹ *ᵥ Y) = X ⬝ᵥ Y := by
  rw [second, Matrix.toBilin'_apply', Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (s.H_unit c), Matrix.one_mulVec]

lemma second_dual (i : Fin 3) : ∃ Z, ∀ X, s.second c X Z = X i :=
  ⟨(s.Hmat c)⁻¹ *ᵥ Pi.single i 1,fun X => by rw [second_inverse, dotProduct_single_one]⟩

/-- Tangential field in the change of parametrization. -/
def V : Vec3 (c.Ring b.T) := (s.Hmat c)⁻¹ *ᵥ fun i => (c.directions b.T).dx i (s.K c)

lemma grad (X : Vec3 (c.Ring b.T)) :
    s.second c X (s.V c) = (c.directions b.T).along X (s.shapeMatrix c).det := by
  rw [V, second_inverse, shape_det, Directions.along_apply]
  rfl

end Shape

end HarnackFlows.CrossCurvature
