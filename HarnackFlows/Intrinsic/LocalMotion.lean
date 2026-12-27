import HarnackFlows.Intrinsic.Shape

/-!
# Local evolution from the slice equations

We combine the intrinsic connection and the shape operator recovered from
the metric variation. All quantities needed for the evolution and the
change of parametrization are now smooth on the cylinder.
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

lemma DiffOp.bilin_deriv {R : Type*} [CommRing R] [Algebra ℝ R] (D : DiffOp R)
    (G : Mat3 R) (X Y : Vec3 R) :
    D (Matrix.toBilin' G X Y) =
      Matrix.toBilin' G (DiffOp.vec D X) Y + Matrix.toBilin' G X (DiffOp.vec D Y) +
      Matrix.toBilin' (DiffOp.mat D G) X Y := by
  simp only [Matrix.toBilin'_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.leibniz, smul_eq_mul, DiffOp.vec, DiffOp.mat, Matrix.map_apply]
  ring

namespace Shape

variable [T2Space M] {b : Metric I M} (s : Shape b) (c : Patch I M) {x : M} {t : ℝ}

lemma G_variation :
    DiffOp.mat (c.directions b.T).time (b.G c) = (2 * s.K c) • s.Hmat c := by
  have hh := b.rate_equation c
  rw [s.rate_shape, Matrix.mul_smul, ← Hmat] at hh
  have ht : (2 : c.Ring b.T) * algebraMap ℝ (c.Ring b.T) (1/2) = 1 := by
    rw [← map_ofNat (algebraMap ℝ (c.Ring b.T)) 2, ← map_mul]
    norm_num
  rw [mul_smul, hh, smul_smul, ht, one_smul]

lemma variation_pairing (X Y : Vec3 (c.Ring b.T)) :
    (c.directions b.T).time (b.pairing c X Y) =
      b.pairing c (DiffOp.vec (c.directions b.T).time X) Y +
      b.pairing c X (DiffOp.vec (c.directions b.T).time Y) +
      2 * (s.shapeMatrix c).det * s.second c X Y := by
  rw [Metric.pairing, DiffOp.bilin_deriv, s.G_variation, shape_det, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

lemma gauss_patch (X Y Z : Vec3 (c.Ring b.T)) :
    b.cov c X (b.cov c Y Z) - b.cov c Y (b.cov c X Z) -
      b.cov c ((c.directions b.T).bracket X Y) Z =
    s.second c X Z • (s.shapeMatrix c *ᵥ Y) -
      s.second c Y Z • (s.shapeMatrix c *ᵥ X) := by
  apply c.field_ext
  intro x hx t ht
  rw [b.cov_curvature _ _ _ _ hx ht, s.gauss t ht, c.field_sub _ _ _ hx ht,
    c.field_smul _ _ _ hx ht, c.field_smul _ (s.second c Y Z) _ hx ht,
    s.second_eval _ X _ hx ht, s.second_eval _ Y _ hx ht,
    s.shape_apply _ X hx ht, s.shape_apply _ Y hx ht]

lemma cov_shape (X Y : Vec3 (c.Ring b.T)) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.field b.T (b.cov c X (s.shapeMatrix c *ᵥ Y)) t x =
      (b.g t).leviCivitaConnection (fun y => s.A t y (c.field b.T Y t y)) x (c.field b.T X t x) := by
  rw [b.cov_eval _ _ _ hx ht]
  have hw := c.field_md _ (s.shapeMatrix c *ᵥ Y) hx ht
  have he : c.field b.T (s.shapeMatrix c *ᵥ Y) t =ᶠ[𝓝 x]
      (fun y => s.A t y (c.field b.T Y t y)) := by
    filter_upwards [c.open_U.mem_nhds hx] with y hy
    exact s.shape_apply c Y hy ht
  have hh := (b.g t).leviCivitaConnection.isCovariantDerivativeOn.congr_of_eventuallyEq hw
    (hw.congr_of_eventuallyEq (he.symm.mono fun y hy =>
      congrArg (fun v : TangentSpace I y => TotalSpace.mk' E y v) hy)) Filter.univ_mem he
  rw [hh]

lemma codazzi_patch (X Y : Vec3 (c.Ring b.T)) :
    b.cov c X (s.shapeMatrix c *ᵥ Y) - b.cov c Y (s.shapeMatrix c *ᵥ X) =
      s.shapeMatrix c *ᵥ (c.directions b.T).bracket X Y := by
  apply c.field_ext
  intro x hx t ht
  rw [c.field_sub _ _ _ hx ht, s.cov_shape _ X Y hx ht, s.cov_shape _ Y X hx ht,
    s.shape_apply _ _ hx ht, c.field_bracket _ _ _ hx ht]
  exact s.codazzi t ht x _ _ (c.field_md _ X hx ht) (c.field_md _ Y hx ht)

/-- All inputs to the computation in the moving frame come from the slice
geometry and the cross curvature flow equation. -/
def motion : ChartFlow (c.Ring b.T) where
  d := c.directions b.T
  g := b.pairing c
  h := s.second c
  A := s.shapeMatrix c
  V := s.V c
  cov := b.cov c
  g_symm := b.G_symm c
  g_sep := b.G_sep c
  h_symm := s.second_symm c
  h_dual := s.second_dual c
  shape := s.second_left c
  grad := s.grad c
  cov_sub := fun X Y Z => b.cov_sub c X Y Z
  cov_smul := fun a X Y => b.cov_smul c X Y a
  cov_sub_right := fun X Y Z => b.cov_sub_right c X Y Z
  leibniz := fun X a Y => b.cov_leibniz c X Y a
  torsion := fun X Y => b.cov_torsion c X Y
  metric := fun X Y Z => b.cov_metric c X Y Z
  gauss := s.gauss_patch c
  codazzi := s.codazzi_patch c
  xcf := s.variation_pairing c

lemma motion_speed (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (s.motion c).f = s.speed x t := by
  change c.atPoint b.T ⟨(x,t),hx,ht⟩ (s.shapeMatrix c).det = _
  rw [s.shape_det, s.K_eval c hx ht]

end Shape

end HarnackFlows.CrossCurvature
