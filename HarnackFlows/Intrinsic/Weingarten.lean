import HarnackFlows.Intrinsic.Immersion

/-!
# The Weingarten operator of a spacelike slice

In codimension one the tangent image is the orthogonal complement of
the unit normal. Its differential is tangent, and the tangential projection
defines the Weingarten operator. All identities are local in space.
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

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

namespace Immersion.Normal

variable {b : Metric I M} {t : ℝ} {η : Minkowski L} {d : Immersion b t η}
  (n : d.Normal) {y : M}

/-- Every vector is the sum of a tangent vector and a multiple of the
timelike unit normal. -/
theorem decompose (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U) (a : L) :
    ∃ (v : TangentSpace I y) (r : ℝ), mvfderiv I d.x y v + r • n.ν y = a := by
  let F : TangentSpace I y × ℝ →ₗ[ℝ] L :=
    (mvfderiv I d.x y).toLinearMap.coprod (LinearMap.id.smulRight (n.ν y))
  have hi : Injective F := by
    rintro ⟨v,r⟩ ⟨w,s⟩ he
    change mvfderiv I d.x y v + r • n.ν y = mvfderiv I d.x y w + s • n.ν y at he
    have hh := congrArg (η.B (n.ν y)) he
    simp only [map_add, map_smul, n.ortho y hy, n.unit y hy, smul_eq_mul] at hh
    have hr : r = s := by linarith
    subst s
    have hw := congrArg (d.pull y) (add_right_cancel he)
    rw [d.pull_push hy, d.pull_push hy] at hw
    rw [hw]
  have he : Module.finrank ℝ (TangentSpace I y × ℝ) = Module.finrank ℝ L := by
    rw [Module.finrank_prod, Module.finrank_self, η.dimension,
      show Module.finrank ℝ (TangentSpace I y) = 3 from hd]
  obtain ⟨⟨v,r⟩,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi a
  exact ⟨v,r,h⟩

/-- Two ambient vectors are equal if they have the same normal and tangent
components. -/
theorem ambient_ext (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U) {a z : L}
    (hn : η.B a (n.ν y) = η.B z (n.ν y))
    (hv : ∀ v, η.B a (mvfderiv I d.x y v) = η.B z (mvfderiv I d.x y v)) : a = z := by
  apply sub_eq_zero.mp
  apply η.nondeg
  intro w
  obtain ⟨v,r,rfl⟩ := n.decompose hd hy w
  simp only [map_add, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, hn, hv, sub_self, smul_zero, zero_add]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
lemma dν_orthogonal (hy : y ∈ d.U) (v : TangentSpace I y) :
    η.B (mvfderiv I n.ν y v) (n.ν y) = 0 := by
  have hn := (n.smooth y hy).mdifferentiableAt (by simp)
  have he := η.toFlatForm.deriv_pair hn hn v
  have hh : (fun z => η.B (n.ν z) (n.ν z)) =ᶠ[𝓝 y] fun _ => -1 :=
    (d.open_U.eventually_mem hy).mono fun _ hz => n.unit _ hz
  rw [hh.mvfderiv_eq, mvfderiv_const, η.symm (n.ν y)] at he
  change 0 = _ at he
  linarith

/-- Shape operator for the selected orientation. -/
def A (y : M) : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
  (d.pull y).comp (mvfderiv I n.ν y).toLinearMap

omit [FiniteDimensional ℝ L] in
lemma second (v w : TangentSpace I y) :
    b.g t y (n.A y v) w = η.B (mvfderiv I n.ν y v) (mvfderiv I d.x y w) :=
  d.pull_pair _ _

theorem weingarten (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U) (v : TangentSpace I y) :
    mvfderiv I n.ν y v = mvfderiv I d.x y (n.A y v) := by
  apply n.ambient_ext hd hy
  · rw [n.dν_orthogonal hy, η.symm, n.ortho _ hy]
  · intro w
    rw [d.isometry _ hy, n.second]

lemma A_md (hy : y ∈ d.U) {X : ∀ z : M, TangentSpace I z}
    (hX : MDifferentiableAt I I.tangent (fun z => TotalSpace.mk' E z (X z)) y) :
    MDifferentiableAt I I.tangent (fun z => TotalSpace.mk' E z (n.A z (X z))) y := by
  have h := (n.smooth y hy).contMDiffAt_mvfderiv_apply (m := ∞)
    (p := TotalSpace.mk' E y (X y)) (by simp)
  exact d.pull_md hy ((h.mdifferentiableAt (by simp)).comp y hX)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
lemma normal_part (hy : y ∈ d.U) {Y : ∀ z : M, TangentSpace I z}
    (hY : MDifferentiableAt I I.tangent (fun z => TotalSpace.mk' E z (Y z)) y)
    (v : TangentSpace I y) :
    η.B (mvfderiv I (d.push Y) y v) (n.ν y) =
      -η.B (mvfderiv I n.ν y v) (d.push Y y) := by
  have he := η.toFlatForm.deriv_pair (d.push_md hy hY)
    ((n.smooth y hy).mdifferentiableAt (by simp)) v
  have hh : (fun z => η.B (d.push Y z) (n.ν z)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [d.open_U.mem_nhds hy] with z hz
    rw [η.symm]
    exact n.ortho z hz _
  rw [hh.mvfderiv_eq, mvfderiv_const, η.symm (d.push Y y)] at he
  exact eq_neg_of_add_eq_zero_left he.symm

omit [FiniteDimensional ℝ L] in
lemma adjoint [T2Space M] (hy : y ∈ d.U) (v w : TangentSpace I y) :
    b.g t y (n.A y v) w = b.g t y v (n.A y w) := by
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y,hY,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have hx := hX.mdifferentiable (by simp) y
  have hw := hY.mdifferentiable (by simp) y
  have hb : mvfderiv I d.x y (mlieBracket I X Y y) =
      mvfderiv I (d.push Y) y (X y) - mvfderiv I (d.push X) y (Y y) :=
    mvfderiv_mlieBracket (d.smooth y hy) (by simp) hx hw
  have he := n.ortho y hy (mlieBracket I X Y y)
  rw [hb, map_sub, η.symm (n.ν y), η.symm (n.ν y), n.normal_part hy hw,
    n.normal_part hy hx] at he
  rw [(b.g t).apply_comm _ _ (n.A y _), n.second, n.second]
  unfold Immersion.push at he
  linarith

end Immersion.Normal

end HarnackFlows.CrossCurvature
