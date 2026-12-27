import HarnackFlows.Intrinsic.Patch

/-!
# Differentiating smooth functions on a coordinate patch

Spatial and time derivatives on the cylinder are the derivatives along the
lifted coordinate frame and the time field. The vanishing brackets of these
fields give the commutation identities used in the evolution.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Patch

variable (c : Patch I M) (T : ℝ)


section Derivative

variable (X Y : ∀ p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p)
  (hX : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞ (fun p => TotalSpace.mk' (E × ℝ) p (X p)))
  (hY : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞ (fun p => TotalSpace.mk' (E × ℝ) p (Y p)))

/-- The derivative of a representative restricted to the patch. -/
def dirAux (hX : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞ (fun p => TotalSpace.mk' (E × ℝ) p (X p)))
    (a : c.Ring T) : c.Ring T :=
  c.ofFun T (fun q => mvfderiv (I.prod 𝓘(ℝ)) (c.raw T a) q (X q)) fun p hp =>
    ((c.raw_smooth T a hp).contMDiffAt_mvfderiv_apply (m := ∞)
      (p := TotalSpace.mk' (E × ℝ) p (X p)) (by simp)).comp p (hX p)

lemma dirAux_eval (a : c.Ring T) (p : c.domain T) :
    c.atPoint T p (c.dirAux T X hX a) = mvfderiv (I.prod 𝓘(ℝ)) (c.raw T a) p.val (X p.val) := rfl

/-- Differentiation along a smooth field defines a derivation of the ring
of smooth scalar functions on the cylinder. -/
def dir (hX : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞ (fun p => TotalSpace.mk' (E × ℝ) p (X p))) :
    DiffOp (c.Ring T) := by
  let L : c.Ring T →ₗ[ℝ] c.Ring T :=
    { toFun := c.dirAux T X hX
      map_add' := by
        intro a b
        apply c.ring_ext T
        rintro ⟨p,hp⟩
        have h : c.raw T (a+b) =ᶠ[𝓝 p] c.raw T a + c.raw T b := by
          filter_upwards [(c.open_domain T).mem_nhds hp] with z hz
          rw [Pi.add_apply, raw_eq _ _ _ hz, raw_eq _ _ _ hz, raw_eq _ _ _ hz]
          rfl
        rw [map_add (c.atPoint T ⟨p,hp⟩), dirAux_eval, dirAux_eval, dirAux_eval, h.mvfderiv_eq,
          mvfderiv_add ((c.raw_smooth T a hp).mdifferentiableAt (by simp))
            ((c.raw_smooth T b hp).mdifferentiableAt (by simp)), FunLike.coe_add, Pi.add_apply]
      map_smul' := by
        intro r a
        apply c.ring_ext T
        rintro ⟨p,hp⟩
        have h : c.raw T (r • a) =ᶠ[𝓝 p] r • c.raw T a := by
          filter_upwards [(c.open_domain T).mem_nhds hp] with z hz
          rw [Pi.smul_apply, raw_eq _ _ _ hz, raw_eq _ _ _ hz]
          rfl
        rw [RingHom.id_apply, map_smul (c.atPoint T ⟨p,hp⟩), dirAux_eval, dirAux_eval, h.mvfderiv_eq,
          mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply] }
  refine Derivation.mk' L ?_
  intro a b
  apply c.ring_ext T
  rintro ⟨p,hp⟩
  have h : c.raw T (a*b) =ᶠ[𝓝 p] c.raw T a * c.raw T b := by
    filter_upwards [(c.open_domain T).mem_nhds hp] with z hz
    rw [Pi.mul_apply, raw_eq _ _ _ hz, raw_eq _ _ _ hz, raw_eq _ _ _ hz]
    rfl
  change c.atPoint T ⟨p,hp⟩ (c.dirAux T X hX (a*b)) =
    c.atPoint T ⟨p,hp⟩ (a * c.dirAux T X hX b + b * c.dirAux T X hX a)
  rw [map_add (c.atPoint T ⟨p,hp⟩), map_mul (c.atPoint T ⟨p,hp⟩), map_mul (c.atPoint T ⟨p,hp⟩), dirAux_eval, dirAux_eval, dirAux_eval, h.mvfderiv_eq,
    mvfderiv_mul ((c.raw_smooth T a hp).mdifferentiableAt (by simp))
      ((c.raw_smooth T b hp).mdifferentiableAt (by simp)), FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    raw_eq _ _ a hp, raw_eq _ _ b hp, smul_eq_mul, smul_eq_mul]

lemma dir_eval (a : c.Ring T) (p : c.domain T) :
    c.atPoint T p (c.dir T X hX a) = mvfderiv (I.prod 𝓘(ℝ)) (c.raw T a) p.val (X p.val) := rfl

lemma raw_dir (a : c.Ring T) {p : M × ℝ} (hp : p ∈ c.domain T) :
    c.raw T (c.dir T X hX a) =ᶠ[𝓝 p] fun z => mvfderiv (I.prod 𝓘(ℝ)) (c.raw T a) z (X z) :=
  c.raw_congr T (fun _ => rfl) hp

lemma dir_comm [FiniteDimensional ℝ E] (h : ∀ p ∈ c.domain T, mlieBracket (I.prod 𝓘(ℝ)) X Y p = 0) (a : c.Ring T) :
    c.dir T X hX (c.dir T Y hY a) = c.dir T Y hY (c.dir T X hX a) := by
  have : IsManifold (I.prod 𝓘(ℝ)) (minSmoothness ℝ 2) (M × ℝ) := .of_le (n := ∞) (by simp)
  apply c.ring_ext T
  rintro ⟨p,hp⟩
  have hd := mvfderiv_mlieBracket (c.raw_smooth T a hp) (by simp)
    (hX.mdifferentiable (by simp) p) (hY.mdifferentiable (by simp) p)
  rw [h p hp, map_zero] at hd
  rw [dir_eval, dir_eval, (c.raw_dir T Y hY a hp).mvfderiv_eq,
    (c.raw_dir T X hX a hp).mvfderiv_eq]
  exact sub_eq_zero.mp hd.symm

end Derivative

variable [FiniteDimensional ℝ E]

/-- The spatial and time derivatives in a time-independent frame. -/
def directions : Directions (c.Ring T) where
  dx := fun i => c.dir T (liftField I (c.e i)) (contMDiff_liftField I (c.smooth i))
  time := c.dir T (dtField I) (contMDiff_dtField I)
  commute := by
    intro i j
    apply c.dir_comm
    intro p hp
    rw [mlieBracket_liftField_liftField I (c.smooth i) (c.smooth j)]
    change (mlieBracket I (c.e i) (c.e j) p.1,(0 : ℝ)) = _
    rw [c.commute _ hp.1]
    rfl
  mixed := by
    intro i
    exact c.dir_comm T _ _ _ _ (fun p _ => mlieBracket_dtField_liftField I (c.smooth i) p)

lemma dx_eval (i : Fin 3) (a : c.Ring T) (p : c.domain T) :
    c.atPoint T p ((c.directions T).dx i a) =
      mvfderiv I (fun y => c.raw T a (y,p.val.2)) p.val.1 (c.e i p.val.1) :=
  mvfderiv_prod_liftField I ((c.raw_smooth T a p.2).mdifferentiableAt (by simp)) _

lemma time_eval (a : c.Ring T) (p : c.domain T) :
    c.atPoint T p ((c.directions T).time a) =
      deriv (fun s => c.raw T a (p.val.1,s)) p.val.2 :=
  mvfderiv_prod_dtField I ((c.raw_smooth T a p.2).mdifferentiableAt (by simp))

end Patch

end HarnackFlows.CrossCurvature
