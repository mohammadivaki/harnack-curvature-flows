import HarnackFlows.Intrinsic.Metric

/-!
# The spatial Levi-Civita connection in a moving metric

The Koszul formula on the patch gives a smooth column of connection
coefficients. At every fixed time the column represents the intrinsic
Levi-Civita derivative of the slice metric.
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

namespace Metric

variable (b : Metric I M) (c : Patch I M) (X Y Z : Vec3 (c.Ring b.T))

/-- The right hand side of the Koszul formula. -/
def koszul : c.Ring b.T :=
  let d := c.directions b.T
  let g := b.pairing c
  d.along X (g Y Z) + d.along Y (g Z X) - d.along Z (g X Y) +
    g (d.bracket X Y) Z - g (d.bracket X Z) Y - g (d.bracket Y Z) X

/-- Spatial connection in the fixed frame. -/
def cov : Vec3 (c.Ring b.T) :=
  (b.G c)⁻¹ *ᵥ fun i => algebraMap ℝ (c.Ring b.T) (1/2) * b.koszul c X Y (Pi.single i 1)

lemma cov_component (i : Fin 3) :
    b.pairing c (Pi.single i 1) (b.cov c X Y) =
      algebraMap ℝ (c.Ring b.T) (1/2) * b.koszul c X Y (Pi.single i 1) := by
  rw [pairing, Matrix.toBilin'_apply', single_one_dotProduct, cov, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (b.G_unit c), Matrix.one_mulVec]

lemma deriv_pairing {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ ((c.directions b.T).along X (b.pairing c Y Z)) =
      mvfderiv I (fun y => b.g t y (c.field b.T Y t y) (c.field b.T Z t y))
        x (c.field b.T X t x) :=
  c.along_eq _ X hx ht (fun _ hy => b.G_eval c Y Z hy ht)

variable [T2Space M]

lemma koszul_eval {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ (b.koszul c X Y Z) =
      (b.g t).koszul (c.field b.T X t) (c.field b.T Y t) (c.field b.T Z t) x := by
  simp only [koszul, map_add, map_sub, b.deriv_pairing c _ _ _ hx ht,
    b.G_eval c _ _ hx ht, c.field_bracket _ _ _ hx ht, ContMDiffNondegenerateMetric.koszul_apply]

/-- Equality of the spatial connection constructed in the ring and the
intrinsic connection at time `t`. -/
theorem cov_eval {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    c.field b.T (b.cov c X Y) t x =
      (b.g t).leviCivitaConnection (c.field b.T Y t) x (c.field b.T X t x) := by
  apply sub_eq_zero.mp
  apply ((b.g t).nondegenerate x).2
  change ∀ v, b.g t x v (_ - _) = 0
  have he (i : Fin 3) :
      b.g t x (c.e i x) (c.field b.T (b.cov c X Y) t x) =
        b.g t x (c.e i x) ((b.g t).leviCivitaConnection (c.field b.T Y t) x
          (c.field b.T X t x)) := by
    have h := congrArg (c.atPoint b.T ⟨(x,t),hx,ht⟩) (b.cov_component c X Y i)
    rw [b.G_eval _ _ _ hx ht, map_mul, AlgHom.commutes, b.koszul_eval _ _ _ _ hx ht,
      ← (b.g t).isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
        (c.field_md _ X hx ht) (c.field_md _ Y hx ht) (c.field_md _ _ hx ht),
      c.field_unit _ i hx ht, (b.g t).apply_comm _ _ (c.e i x)] at h
    change _ = (1/2 : ℝ) * (2 * _) at h
    linarith
  intro v
  rw [map_sub]
  apply sub_eq_zero.mpr
  rw [← (c.basis x hx).sum_repr v]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, c.basis_eq, he]

lemma cov_eventually {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    c.field b.T (b.cov c X Y) t =ᶠ[𝓝 x]
      (fun y => (b.g t).leviCivitaConnection (c.field b.T Y t) y (c.field b.T X t y)) := by
  filter_upwards [c.open_U.mem_nhds hx] with y hy
  exact b.cov_eval _ _ _ hy ht

lemma cov_metric :
    (c.directions b.T).along X (b.pairing c Y Z) =
      b.pairing c (b.cov c X Y) Z + b.pairing c Y (b.cov c X Z) := by
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  rw [b.deriv_pairing c _ _ _ hx ht, map_add, b.G_eval _ _ _ hx ht, b.G_eval _ _ _ hx ht,
    b.cov_eval _ _ _ hx ht, b.cov_eval _ _ _ hx ht]
  exact (b.g t).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (c.field_md _ Y hx ht) (c.field_md _ Z hx ht) _

lemma cov_torsion : b.cov c X Y - b.cov c Y X = (c.directions b.T).bracket X Y := by
  apply c.field_ext
  intro x hx t ht
  rw [c.field_sub _ _ _ hx ht, c.field_bracket _ _ _ hx ht, b.cov_eval _ _ _ hx ht,
    b.cov_eval _ _ _ hx ht]
  exact (b.g t).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
    (c.field_md _ _ hx ht) (c.field_md _ _ hx ht)

lemma cov_sub : b.cov c (X-Y) Z = b.cov c X Z - b.cov c Y Z := by
  apply c.field_ext
  intro x hx t ht
  rw [b.cov_eval _ _ _ hx ht, c.field_sub _ X Y hx ht, c.field_sub _ _ _ hx ht,
    b.cov_eval _ X _ hx ht, b.cov_eval _ Y _ hx ht, map_sub]

lemma cov_smul (a : c.Ring b.T) : b.cov c (a • X) Y = a • b.cov c X Y := by
  apply c.field_ext
  intro x hx t ht
  rw [b.cov_eval _ _ _ hx ht, c.field_smul _ a X hx ht, c.field_smul _ _ _ hx ht,
    b.cov_eval _ X _ hx ht, map_smul]

lemma cov_sub_right : b.cov c X (Y-Z) = b.cov c X Y - b.cov c X Z := by
  apply sub_eq_zero.mp
  apply b.G_sep c
  intro W
  have h := b.cov_metric c X (Y-Z) W
  simp only [map_sub, LinearMap.sub_apply] at h ⊢
  linear_combination -h + b.cov_metric c X Y W - b.cov_metric c X Z W

lemma cov_leibniz (a : c.Ring b.T) :
    b.cov c X (a • Y) = (c.directions b.T).along X a • Y + a • b.cov c X Y := by
  apply sub_eq_zero.mp
  apply b.G_sep c
  intro W
  have h := b.cov_metric c X (a • Y) W
  simp only [map_sub, map_smul, map_add, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Derivation.leibniz] at h ⊢
  linear_combination -h + a * b.cov_metric c X Y W

/-- Curvature of the spatial connection on the original manifold. -/
theorem cov_curvature {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 b.T) :
    letI := nondegLCContMDiff (b.g t)
    c.field b.T (b.cov c X (b.cov c Y Z) - b.cov c Y (b.cov c X Z) -
      b.cov c ((c.directions b.T).bracket X Y) Z) t x =
    (b.g t).leviCivitaConnection.curvatureTensor x (c.field b.T X t x)
      (c.field b.T Y t x) (c.field b.T Z t x) := by
  have := nondegLCContMDiff (b.g t)
  let lc := (b.g t).leviCivitaConnection
  have hh (W : Vec3 (c.Ring b.T)) :
      lc (c.field b.T (b.cov c W Z) t) x =
      lc (fun y => lc (c.field b.T Z t) y (c.field b.T W t y)) x := by
    have hw := c.field_md _ (b.cov c W Z) hx ht
    have he := b.cov_eventually c W Z hx ht
    exact lc.isCovariantDerivativeOn.congr_of_eventuallyEq hw
      (hw.congr_of_eventuallyEq (he.symm.mono fun y hy =>
        congrArg (fun v : TangentSpace I y => TotalSpace.mk' E y v) hy)) Filter.univ_mem he
  rw [c.field_sub _ _ _ hx ht, c.field_sub _ _ _ hx ht, b.cov_eval _ _ _ hx ht,
    b.cov_eval _ Y _ hx ht, b.cov_eval _ ((c.directions b.T).bracket X Y) _ hx ht,
    c.field_bracket _ _ _ hx ht, lc.curvatureTensor_apply_of_contMDiffOn x c.open_U hx
      (c.field_on _ X ht) (c.field_on _ Y ht) (c.field_on _ Z ht),
    curvatureOperator_apply, hh, hh]

end Metric

end HarnackFlows.CrossCurvature
