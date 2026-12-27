import HarnackFlows.Intrinsic.PatchField
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# The spatial bracket in a time-independent frame

The bracket of the coordinate columns represents the Lie bracket. We test
the identity against smooth functions and use the commutation formula for
directional derivatives.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Patch

variable (c : Patch I M) (T : ℝ)

/-- Replace a coordinate function by its representative on a time slice. -/
lemma along_eq (X : Vec3 (c.Ring T)) {a : c.Ring T}
    {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T) {f : M → ℝ}
    (h : ∀ y (hy : y ∈ c.U), c.atPoint T ⟨(y,t),hy,ht⟩ a = f y) :
    c.atPoint T ⟨(x,t),hx,ht⟩ ((c.directions T).along X a) =
      mvfderiv I f x (c.field T X t x) := by
  rw [c.along_eval T _ _ hx ht, (c.spatial_eq T ht h hx).mvfderiv_eq]

/-- The spatial bracket is the usual Lie bracket after evaluation. -/
theorem field_bracket [T2Space M] (X Y : Vec3 (c.Ring T)) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T ((c.directions T).bracket X Y) t x =
      mlieBracket I (c.field T X t) (c.field T Y t) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨f,hf,he⟩ := exists_contMDiff_mvfderiv_apply_ne_zero (I := I) x hn
  let a := c.ofFun T (fun q => f q.1) (fun p _ => (hf p.1).comp p contMDiffAt_fst)
  have heval (y : M) (hy : y ∈ c.U) : c.atPoint T ⟨(y,t),hy,ht⟩ a = f y := rfl
  have hd (V W : Vec3 (c.Ring T)) :
      c.atPoint T ⟨(x,t),hx,ht⟩ ((c.directions T).along V ((c.directions T).along W a)) =
        mvfderiv I (fun y => mvfderiv I f y (c.field T W t y)) x (c.field T V t x) :=
    c.along_eq T V hx ht (fun y hy => c.along_eq T W hy ht heval)
  apply he
  rw [map_sub, ← c.along_eq T _ hx ht heval, Directions.bracket_apply, map_sub, hd, hd,
    mvfderiv_mlieBracket (hf x) (by simp)
      ((c.field_smooth T X hx ht).mdifferentiableAt (by simp))
      ((c.field_smooth T Y hx ht).mdifferentiableAt (by simp)), sub_self]

omit [FiniteDimensional ℝ E] in
lemma field_md (X : Vec3 (c.Ring T)) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (c.field T X t y)) x :=
  (c.field_smooth T X hx ht).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
lemma field_on (X : Vec3 (c.Ring T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (c.field T X t y)) c.U :=
  fun _ hy => (c.field_smooth T X hy ht).contMDiffWithinAt

omit [FiniteDimensional ℝ E] in
lemma field_unit (i : Fin 3) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T (Pi.single i 1) t x = c.e i x := by
  rw [field_eval _ _ _ hx ht, frame_apply]
  classical
  simp [Evaluation.vec, Pi.single_apply, apply_ite (c.atPoint T _), ite_smul]

omit [FiniteDimensional ℝ E] in
lemma field_constant (v : Vec3 ℝ) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T (Evaluation.constant (c.Ring T) v) t x = c.frame x hx v := by
  rw [field_eval _ _ _ hx ht, Evaluation.vec_constant]

end Patch

end HarnackFlows.CrossCurvature
