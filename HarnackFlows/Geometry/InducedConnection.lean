import HarnackFlows.Geometry.Achronal

/-!
# The induced connection on a hypersurface of a quadric

The orthogonal projection of the flat derivative is a connection even
for a C² immersion. We verify its metric compatibility and zero torsion
directly at this regularity, and derive the Gauss formula in the two
normal directions.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)


abbrev dx (x : M) := mvfderiv I D.X x
abbrev dz (x : M) := mvfderiv I D.Z x

def push (U : ∀ x : M, TangentSpace I x) (x : M) := D.dx x (U x)

def g (x : M) (v w : TangentSpace I x) : ℝ := b.B (D.dx x v) (D.dx x w)
def h (x : M) (v w : TangentSpace I x) : ℝ := b.B (D.dz x v) (D.dx x w)

section
omit [T2Space M] [IsManifold I 2 M] [FiniteDimensional ℝ E]

/-- Remove the two components along position and unit normal. -/
def tangential (x : M) : A →L[ℝ] A :=
  ContinuousLinearMap.id ℝ A -
    (D.σ • b.B (D.X x)).smulRight (D.X x) -
    (D.τ • b.B (D.Z x)).smulRight (D.Z x)

omit [FiniteDimensional ℝ A] in
theorem tangential_apply (x : M) (u : A) :
    D.tangential x u = u - (D.σ * b.B (D.X x) u) • D.X x - (D.τ * b.B (D.Z x) u) • D.Z x :=
  rfl

omit [FiniteDimensional ℝ A] in
theorem tangential_dx (x : M) (v : TangentSpace I x) :
    D.tangential x (D.dx x v) = D.dx x v := by
  rw [D.tangential_apply, b.symm (D.X x), D.dX_orthogonal, D.normal]
  simp

omit [FiniteDimensional ℝ A] in
theorem tangential_orthogonal (x : M) (u : A) :
    b.B (D.tangential x u) (D.X x) = 0 ∧ b.B (D.tangential x u) (D.Z x) = 0 := by
  simp only [D.tangential_apply, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.symm u (D.X x), b.symm u (D.Z x),
    D.position, D.unit, b.symm (D.X x) (D.Z x), D.orthogonal, mul_zero, sub_zero]
  constructor
  · linear_combination -b.B (D.X x) u * D.hσ
  · linear_combination -b.B (D.Z x) u * D.hτ

theorem exists_back (x : M) :
    ∃ L : A →L[ℝ] TangentSpace I x, ∀ v, L (D.dx x v) = v := by
  obtain ⟨L,hL⟩ := (D.dx x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (D.dX_injective x))
  exact ⟨LinearMap.toContinuousLinearMap L, fun v => DFunLike.congr_fun hL v⟩

def projection (x : M) : A →L[ℝ] TangentSpace I x :=
  (D.exists_back x).choose.comp (D.tangential x)

theorem projection_dx (x : M) (v : TangentSpace I x) :
    D.projection x (D.dx x v) = v := by
  rw [projection, ContinuousLinearMap.comp_apply, D.tangential_dx]
  exact (D.exists_back x).choose_spec v

end

omit [T2Space M] [IsManifold I 2 M] in
theorem dx_projection (x : M) (u : A) :
    D.dx x (D.projection x u) = D.tangential x u := by
  obtain ⟨h1,h2⟩ := D.tangential_orthogonal x u
  obtain ⟨v,hv⟩ := D.tangent x _ h1 h2
  rw [projection, ContinuousLinearMap.comp_apply, ← hv, (D.exists_back x).choose_spec]

variable {U V : ∀ x : M, TangentSpace 𝓘(ℝ,E) x} {x : M}

section
omit [T2Space M] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ A] in
theorem push_md (hU : MDiffAt (T% U) x) :
    MDifferentiableAt I 𝓘(ℝ,A) (D.push U) x :=
  mdifferentiableAt_mvfderiv_apply (D.hX x) le_rfl hU

/-- The covariant derivative induced from the flat ambient connection. -/
def connection : CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun := fun Y z => (D.projection z).comp (mvfderiv I (D.push Y) z)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro U V z hU hV _
      have he : D.push (U+V) = D.push U + D.push V := by ext; simp [push]
      ext v
      rw [he, mvfderiv_add (D.push_md hU) (D.push_md hV)]
      simp only [
        ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply, map_add]
    · intro U a z hU ha _
      have he : D.push (a • U) = a • D.push U := by ext; simp [push]
      ext v
      rw [he, mvfderiv_smul ha (D.push_md hU)]
      simp only [ContinuousLinearMap.comp_apply,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, push, D.projection_dx]

end

omit [T2Space M] in
theorem torsion : D.connection.torsion = 0 := by
  rw [torsion_eq_zero_iff]
  intro U V y hU hV
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  have he := mvfderiv_mlieBracket (D.hX y) (by simp) hU hV
  have hs := D.projection_dx y (mlieBracket I U V y)
  rw [he,map_sub] at hs
  exact hs


section
omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

theorem d2_position (hU : MDiffAt (T% U) x) (v : TangentSpace I x) :
    b.B (D.X x) (mvfderiv I (D.push U) x v) = -D.g x v (U x) := by
  have he : (fun y => b.B (D.X y) (D.push U y)) = fun _ => (0 : ℝ) :=
    funext fun y => (b.symm _ _).trans (D.dX_orthogonal y (U y))
  have hd := b.deriv_pair (D.hX.mdifferentiable (by simp) x) (D.push_md hU) v
  rw [he, mvfderiv_const] at hd
  exact eq_neg_of_add_eq_zero_right hd.symm

theorem d2_normal (hU : MDiffAt (T% U) x) (v : TangentSpace I x) :
    b.B (D.Z x) (mvfderiv I (D.push U) x v) = -D.h x v (U x) := by
  have he : (fun y => b.B (D.Z y) (D.push U y)) = fun _ => (0 : ℝ) :=
    funext fun y => D.normal y (U y)
  have hd := b.deriv_pair (D.hZ.mdifferentiable (by simp) x) (D.push_md hU) v
  rw [he, mvfderiv_const] at hd
  exact eq_neg_of_add_eq_zero_right hd.symm

end

omit [FiniteDimensional ℝ A] in
theorem h_symm (x : M) (v w : TangentSpace I x) :
    D.h x v w = D.h x w v := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E 1 w
  have hu := hU.mdifferentiable (by simp) x
  have hv := hV.mdifferentiable (by simp) x
  have he := D.normal x (mlieBracket I U V x)
  rw [mvfderiv_mlieBracket (D.hX x) (by simp) hu hv, map_sub] at he
  change b.B (D.Z x) (mvfderiv I (D.push V) x (U x)) -
    b.B (D.Z x) (mvfderiv I (D.push U) x (V x)) = 0 at he
  rw [D.d2_normal hv, D.d2_normal hu] at he
  exact neg_injective (sub_eq_zero.mp he)

section
omit [T2Space M]

/-- Gauss formula in the flat ambient vector space. -/
theorem gauss (hU : MDiffAt (T% U) x) (v : TangentSpace I x) :
    mvfderiv I (D.push U) x v =
      D.dx x (D.connection U x v) - (D.σ * D.g x v (U x)) • D.X x -
        (D.τ * D.h x v (U x)) • D.Z x := by
  have hh : D.dx x (D.connection U x v) = D.tangential x (mvfderiv I (D.push U) x v) :=
    D.dx_projection _ _
  rw [hh, D.tangential_apply, D.d2_position hU, D.d2_normal hU]
  simp only [mul_neg, neg_smul]
  abel

omit [IsManifold I 2 M] in
theorem projection_pair (x : M) (u : A) (v : TangentSpace I x) :
    b.B (D.dx x (D.projection x u)) (D.dx x v) = b.B u (D.dx x v) := by
  rw [D.dx_projection, D.tangential_apply]
  simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, b.symm (D.X x) (D.dx x v), D.dX_orthogonal,
    D.normal, mul_zero, sub_zero]

/-- Compatibility with the induced metric at finite regularity. -/
theorem metric_compatible (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => D.g y (U y) (V y)) x v =
      D.g x (D.connection U x v) (V x) + D.g x (U x) (D.connection V x v) := by
  have h := b.deriv_pair (D.push_md hU) (D.push_md hV) v
  refine h.trans (congrArg₂ (· + ·) (D.projection_pair _ _ _).symm ?_)
  exact (b.symm _ _).trans ((D.projection_pair _ _ _).symm.trans (b.symm _ _))

end

end ConvexSlice
end HarnackFlows
