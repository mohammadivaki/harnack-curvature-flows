import HarnackFlows.Intrinsic.PatchDerivatives

/-!
# Interpreting coordinate derivatives on the manifold

Each column of three smooth functions determines a spatial vector field.
We identify its action on scalar functions and apply the intrinsic critical
point Hessian test to the estimate on a coordinate patch.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation

namespace Patch

variable (c : Patch I M) (T : ℝ)

/-- The field represented by the given components in the fixed frame. -/
def field (X : Vec3 (c.Ring T)) (t : ℝ) (x : M) : TangentSpace I x :=
  ∑ i, c.raw T (X i) (x,t) • c.e i x

/-- Identify the model coordinates with the tangent space at a point. -/
def frame (x : M) (hx : x ∈ c.U) : Vec3 ℝ ≃ₗ[ℝ] TangentSpace I x :=
  (c.basis x hx).equivFun.symm

lemma frame_apply {x : M} (hx : x ∈ c.U) (v : Vec3 ℝ) :
    c.frame x hx v = ∑ i, v i • c.e i x := by
  simp only [frame, Module.Basis.equivFun_symm_apply, basis_eq]

lemma field_eval (X : Vec3 (c.Ring T)) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T X t x = c.frame x hx (vec (c.atPoint T ⟨(x,t), hx, ht⟩) X) := by
  rw [frame_apply, field]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun r : ℝ => r • c.e i x) (c.raw_eq T (X i) (p := (x,t)) ⟨hx,ht⟩)

lemma field_ext {X Y : Vec3 (c.Ring T)}
    (h : ∀ x ∈ c.U, ∀ t ∈ Ioo 0 T, c.field T X t x = c.field T Y t x) : X = Y := by
  ext i
  apply c.ring_ext T
  rintro ⟨⟨x,t⟩,hx,ht⟩
  have he := h x hx t ht
  rw [field_eval _ _ X hx ht, field_eval _ _ Y hx ht] at he
  exact congrFun ((c.frame x hx).injective he) i

lemma field_add (X Y : Vec3 (c.Ring T)) {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T (X+Y) t x = c.field T X t x + c.field T Y t x := by
  rw [field_eval _ _ _ hx ht, field_eval _ _ X hx ht, field_eval _ _ Y hx ht, ← map_add]
  rfl

lemma field_sub (X Y : Vec3 (c.Ring T)) {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T (X-Y) t x = c.field T X t x - c.field T Y t x := by
  rw [field_eval _ _ _ hx ht, field_eval _ _ X hx ht, field_eval _ _ Y hx ht, ← map_sub]
  rfl

lemma field_smul (a : c.Ring T) (X : Vec3 (c.Ring T))
    {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.field T (a • X) t x = c.atPoint T ⟨(x,t),hx,ht⟩ a • c.field T X t x := by
  rw [field_eval _ _ _ hx ht, field_eval _ _ X hx ht, ← map_smul]
  rfl

lemma raw_spatial (a : c.Ring T) {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => c.raw T a (y,t)) x :=
  (c.raw_smooth T a (p := (x,t)) ⟨hx,ht⟩).comp x (contMDiffAt_id.prodMk contMDiffAt_const)

lemma raw_temporal (a : c.Ring T) {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (fun s => c.raw T a (x,s)) t :=
  contMDiffAt_iff_contDiffAt.mp
    ((c.raw_smooth T a (p := (x,t)) ⟨hx,ht⟩).comp t (contMDiffAt_const.prodMk contMDiffAt_id))

lemma field_smooth (X : Vec3 (c.Ring T)) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (c.field T X t y)) x := by
  refine ContMDiffAt.sum_section (t := fun i y => c.raw T (X i) (y,t) • c.e i y) ?_
  exact fun i _ => (c.raw_spatial T (X i) hx ht).smul_section (c.smooth i x)

variable [FiniteDimensional ℝ E]

lemma along_eval (X : Vec3 (c.Ring T)) (a : c.Ring T) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.atPoint T ⟨(x,t),hx,ht⟩ ((c.directions T).along X a) =
      mvfderiv I (fun y => c.raw T a (y,t)) x (c.field T X t x) := by
  rw [Directions.along_apply, field, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, dx_eval, map_smul, smul_eq_mul, raw_eq _ _ _ (p := (x,t)) ⟨hx,ht⟩]

omit [FiniteDimensional ℝ E] in
lemma spatial_eq {a : c.Ring T} {t : ℝ} (ht : t ∈ Ioo 0 T) {f : M → ℝ}
    (h : ∀ y (hy : y ∈ c.U), c.atPoint T ⟨(y,t),hy,ht⟩ a = f y)
    {x : M} (hx : x ∈ c.U) :
    (fun y => c.raw T a (y,t)) =ᶠ[𝓝 x] f := by
  filter_upwards [c.open_U.mem_nhds hx] with y hy
  exact (c.raw_eq T a (p := (y,t)) ⟨hy,ht⟩).trans (h y hy)

omit [FiniteDimensional ℝ E] in
lemma temporal_eq {a : c.Ring T} {x : M} (hx : x ∈ c.U) {f : ℝ → ℝ}
    (h : ∀ s (hs : s ∈ Ioo 0 T), c.atPoint T ⟨(x,s),hx,hs⟩ a = f s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (fun s => c.raw T a (x,s)) =ᶠ[𝓝 t] f := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (c.raw_eq T a (p := (x,s)) ⟨hx,hs⟩).trans (h s hs)

/-- First and second spatial derivatives in any moving frame at a local
minimum. The derivatives of the frame multiply the first differential,
which is zero here. -/
lemma min_test [BoundarylessManifold I M] (a : c.Ring T) {x : M} (hx : x ∈ c.U)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hmin : IsLocalMin (fun y => c.raw T a (y,t)) x)
    (X : Vec3 (c.Ring T)) :
    c.atPoint T ⟨(x,t),hx,ht⟩ ((c.directions T).along X a) = 0 ∧
    0 ≤ c.atPoint T ⟨(x,t),hx,ht⟩ ((c.directions T).along X ((c.directions T).along X a)) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have ha := c.raw_spatial T a hx ht
  have h₀ := mvfderiv_eq_zero_of_isLocalMin I (ha.mdifferentiableAt (by simp)) hmin
  have h₂ := ha.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  constructor
  · rw [c.along_eval T X a hx ht, h₀]
    rfl
  · have he := c.spatial_eq T ht (fun y hy => c.along_eval T X a hy ht) hx
    rw [c.along_eval T _ _ hx ht, he.mvfderiv_eq]
    have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    let v := c.field T X t x
    have hh := mvfderiv_mlieBracket ha (by simp) ((c.field_smooth T X hx ht).mdifferentiableAt (by simp))
      (FiberBundle.mdifferentiableAt_extend I E v)
    rw [h₀, FunLike.coe_zero, Pi.zero_apply, FiberBundle.extend_apply_self,
      mvfderiv_mvfderiv_extend_eq_criticalHessian h₂ BoundarylessManifold.isInteriorPoint] at hh
    rw [← sub_eq_zero.mp hh.symm]
    exact (h₂.of_le (by norm_num)).criticalHessian_self_nonneg_of_isLocalMin
      BoundarylessManifold.isInteriorPoint hmin _

/-- The spatial minimum inequality is independent of the chosen patch. -/
theorem patch_estimate [BoundarylessManifold I M]
    (m : ChartFlow (c.Ring T)) (hd : m.d = c.directions T)
    {x : M} (hx : x ∈ c.U) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hp : ∀ v, v ≠ 0 → 0 < form (c.atPoint T ⟨(x,t),hx,ht⟩) m.h v v)
    (hf : 0 < c.atPoint T ⟨(x,t),hx,ht⟩ m.f)
    (hmin : IsLocalMin (fun y => c.raw T m.u (y,t)) x) :
    4 / 3 * c.raw T m.u (x,t) ^ 2 ≤ deriv (fun s => c.raw T m.u (x,s)) t := by
  have hu := m.time_ineq (c.atPoint T ⟨(x,t),hx,ht⟩) hp hf
    (by rw [hd]; exact fun X => (c.min_test T m.u hx ht hmin X).1)
    (by rw [hd]; exact fun X => (c.min_test T m.u hx ht hmin X).2)
  rw [hd, time_eval] at hu
  rw [raw_eq _ _ _ (p := (x,t)) ⟨hx,ht⟩]
  exact hu

end Patch

end HarnackFlows.CrossCurvature
