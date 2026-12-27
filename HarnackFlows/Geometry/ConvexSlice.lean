import HarnackFlows.Geometry.PositiveHeights
import HarnackFlows.Geometry.HeightZeros

/-!
# Strict convexity and linear height functions

On the level B(X,X) = σ a linear height at critical value zero is
a multiple of the normal covector. Differentiating orthogonality next
computes its Hessian. Thus all critical points at height zero are strict
local extrema, irrespective of the causal sign.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-- The differentiability needed for global support is two spatial
derivatives of the position and one derivative of its unit normal.
The signs distinguish the three quadrics of §4. -/
structure ConvexSlice (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (b : FlatForm A) where
  dim : Module.finrank ℝ A = Module.finrank ℝ E + 2
  σ : ℝ
  τ : ℝ
  hσ : σ ^ 2 = 1
  hτ : τ ^ 2 = 1
  X : M → A
  Z : M → A
  hX : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) 2 X
  hZ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) 1 Z
  position : ∀ x, b.B (X x) (X x) = σ
  unit : ∀ x, b.B (Z x) (Z x) = τ
  orthogonal : ∀ x, b.B (Z x) (X x) = 0
  normal : ∀ x v, b.B (Z x) (mvfderiv 𝓘(ℝ,E) X x v) = 0
  convex : ∀ x v, v ≠ 0 →
    0 < b.B (mvfderiv 𝓘(ℝ,E) Z x v) (mvfderiv 𝓘(ℝ,E) X x v)

namespace ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]

theorem dX_orthogonal (x : M) (v : TangentSpace I x) :
    b.B (mvfderiv I D.X x v) (D.X x) = 0 := by
  have he : (fun y => b.B (D.X y) (D.X y)) = fun _ => D.σ := funext D.position
  have hx := D.hX.mdifferentiable (by simp) x
  have h := b.deriv_pair hx hx v
  rw [he, mvfderiv_const, b.symm (D.X x)] at h
  simp only [FunLike.coe_zero, Pi.zero_apply] at h
  linarith

theorem dZ_orthogonal (x : M) (v : TangentSpace I x) :
    b.B (mvfderiv I D.Z x v) (D.Z x) = 0 := by
  have he : (fun y => b.B (D.Z y) (D.Z y)) = fun _ => D.τ := funext D.unit
  have hx := D.hZ.mdifferentiable (by simp) x
  have h := b.deriv_pair hx hx v
  rw [he, mvfderiv_const, b.symm (D.Z x)] at h
  simp only [FunLike.coe_zero, Pi.zero_apply] at h
  linarith

theorem dZ_normal (x : M) (v : TangentSpace I x) :
    b.B (D.X x) (mvfderiv I D.Z x v) = 0 := by
  have he : (fun y => b.B (D.Z y) (D.X y)) = fun _ => (0 : ℝ) := funext D.orthogonal
  have h := b.deriv_pair (D.hZ.mdifferentiable (by simp) x) (D.hX.mdifferentiable (by simp) x) v
  rw [he, mvfderiv_const, D.normal, add_zero, b.symm] at h
  exact h.symm

theorem dX_injective (x : M) : Injective (mvfderiv I D.X x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  by_contra hn
  have h := D.convex x v hn
  rw [hv, map_zero] at h
  exact lt_irrefl _ h

theorem dZ_injective (x : M) : Injective (mvfderiv I D.Z x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  by_contra hn
  have h := D.convex x v hn
  rw [hv, map_zero] at h
  exact lt_irrefl _ h

theorem height_smooth (u : A →L[ℝ] ℝ) : ContMDiff I 𝓘(ℝ) 2 (u ∘ D.X) :=
  u.contDiff.contMDiff.comp D.hX

theorem height_critical (x : M) : mvfderiv I (b.B (D.Z x) ∘ D.X) x = 0 := by
  ext v
  rw [(b.B (D.Z x)).mvfderiv_comp_apply (D.hX.mdifferentiable (by simp) x), D.normal]
  rfl

end

omit [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M] in
theorem tangent (x : M) (u : A) (hx : b.B u (D.X x) = 0) (hz : b.B u (D.Z x) = 0) :
    ∃ v, mvfderiv I D.X x v = u := by
  let hfd : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact @FlatForm.tangent_range A _ _ _ b (TangentSpace I x) _ _ hfd D.dim (mvfderiv I D.X x).toLinearMap
    (D.dX_injective x) (X := D.X x) (Z := D.Z x) (by rw [D.position,D.hσ])
    (by rw [D.unit,D.hτ]) (D.orthogonal x) (D.dX_orthogonal x)
    (fun v => (b.symm _ _).trans (D.normal x v)) _ hx hz

omit [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M] in
/-- A nonzero height with critical value zero is a multiple of the
normal covector at the critical point. -/
theorem critical_normal {x : M} (u : A →L[ℝ] ℝ) (hu : u ≠ 0)
    (hzero : u (D.X x) = 0) (hcrit : mvfderiv I (u ∘ D.X) x = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ u = a • b.B (D.Z x) := by
  let a := D.τ * u (D.Z x)
  suffices he : u = a • b.B (D.Z x) from ⟨a, fun ha => hu (by rw [he, ha, zero_smul]), he⟩
  ext v
  let w := v - (D.σ * b.B v (D.X x)) • D.X x - (D.τ * b.B v (D.Z x)) • D.Z x
  have hx : b.B w (D.X x) = 0 := by
    simp only [w, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, D.position, D.orthogonal, mul_zero, sub_zero]
    linear_combination -b.B v (D.X x) * D.hσ
  have hz : b.B w (D.Z x) = 0 := by
    simp only [w, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, D.unit, b.symm (D.X x) (D.Z x), D.orthogonal, mul_zero, sub_zero]
    linear_combination -b.B v (D.Z x) * D.hτ
  obtain ⟨r, hr⟩ := D.tangent x w hx hz
  have h := u.mvfderiv_comp_apply (D.hX.mdifferentiable (by simp) x) r
  rw [hcrit, hr] at h
  simp only [w, map_sub, map_smul, smul_eq_mul, hzero, mul_zero, sub_zero,
    FunLike.coe_zero, Pi.zero_apply] at h
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, a, b.symm (D.Z x) v]
  linarith

omit [FiniteDimensional ℝ A] in
/-- The Hessian of the supporting height at its contact point is −h. -/
theorem height_hessian (x : M) (v : TangentSpace I x) :
    criticalHessian I (b.B (D.Z x) ∘ D.X) x v v =
      -b.B (mvfderiv I D.Z x v) (mvfderiv I D.X x v) := by
  obtain ⟨V,hV,rfl⟩ := exists_contMDiff_section_eq I E 1 v
  let U := fun y => mvfderiv I D.X y (V y)
  have hU : MDifferentiableAt I 𝓘(ℝ,A) U x :=
    (((D.hX x).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' E x (V x))
      (m := 1) (by norm_num)).comp x (hV x)).mdifferentiableAt (by simp)
  have he : (fun y => mvfderiv I (b.B (D.Z x) ∘ D.X) y (V y)) = b.B (D.Z x) ∘ U :=
    funext fun y => (b.B (D.Z x)).mvfderiv_comp_apply (D.hX.mdifferentiable (by simp) y) _
  rw [criticalHessian_apply_eq_mvfderiv (D.height_smooth _ x) (D.height_critical x)
      (hV.mdifferentiable (by simp) x), he, (b.B (D.Z x)).mvfderiv_comp_apply hU]
  have ho : (fun y => b.B (D.Z y) (U y)) = fun _ => (0 : ℝ) := funext fun y => D.normal y _
  have hd := b.deriv_pair (D.hZ.mdifferentiable (by simp) x) hU (V x)
  rw [ho, mvfderiv_const] at hd
  exact eq_neg_of_add_eq_zero_right hd.symm

omit [FiniteDimensional ℝ A] in
theorem strict_local_support (x : M) :
    ∀ᶠ y in 𝓝[≠] x, b.B (D.Z x) (D.X y) < 0 := by
  let f := b.B (D.Z x) ∘ D.X
  have hcrit : mvfderiv I (-f) x = 0 := by rw [mvfderiv_neg, D.height_critical, neg_zero]
  have hp (v : TangentSpace I x) (hv : v ≠ 0) :
      0 < criticalHessian I (-f) x v v := by
    simp only [f, criticalHessian_neg, FunLike.coe_neg, Pi.neg_apply, D.height_hessian, neg_neg]
    exact D.convex x v hv
  have h := (D.height_smooth (b.B (D.Z x)) x).neg.eventually_lt_of_criticalHessian_pos
    BoundarylessManifold.isInteriorPoint hcrit hp
  simpa only [Pi.neg_apply, Function.comp_apply, D.orthogonal, neg_lt_neg_iff] using h

/-- All height functions on the surface have the local property
needed for continuation of their positive sets. -/
theorem heights (hd : 1 < Module.rank ℝ E) (u : A →L[ℝ] ℝ) (hu : u ≠ 0) :
    Height.RegularSide (u ∘ D.X) := by
  refine Height.regularSide hd (D.height_smooth u) ?_
  intro x hx hc
  obtain ⟨a, ha, rfl⟩ := D.critical_normal u hu hx hc
  rcases ha.lt_or_gt with h | h
  · exact Or.inl ((D.strict_local_support x).mono fun _ hy => mul_pos_of_neg_of_neg h hy)
  · exact Or.inr ((D.strict_local_support x).mono fun _ hy => mul_neg_of_pos_of_neg h hy)

end ConvexSlice
end HarnackFlows

