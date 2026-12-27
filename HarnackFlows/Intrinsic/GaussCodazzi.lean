import HarnackFlows.Intrinsic.Weingarten

/-!
# Gauss and Codazzi on each slice

The tangential projection of the flat derivative is the Levi-Civita
connection. Commuting derivatives of the immersion and of its unit normal
gives the two slice identities needed in the evolution.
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

namespace Immersion

variable {b : Metric I M} {t : ℝ} {η : Minkowski L} (d : Immersion b t η) {y : M}
  {X Y Z : ∀ z : M, TangentSpace I z}

private def error (y : M) (X Y Z : ∀ z : M, TangentSpace I z) :=
  η.B (mvfderiv I (d.push Y) y (X y)) (d.push Z y) -
    b.g t y ((b.g t).leviCivitaConnection Y y (X y)) (Z y)

omit [FiniteDimensional ℝ L] in
private lemma skew (hy : y ∈ d.U) (hY : MDiffAt (T% Y) y) (hZ : MDiffAt (T% Z) y) :
    d.error y X Y Z + d.error y X Z Y = 0 := by
  have he : (fun z => η.B (d.push Y z) (d.push Z z)) =ᶠ[𝓝 y]
      fun z => b.g t z (Y z) (Z z) :=
    (d.open_U.eventually_mem hy).mono fun _ hz => d.isometry _ hz _ _
  have hd := η.toFlatForm.deriv_pair (d.push_md hy hY) (d.push_md hy hZ) (X y)
  rw [he.mvfderiv_eq, (b.g t).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hY hZ, (b.g t).apply_comm y (Y y), η.symm (d.push Y y)] at hd
  unfold error
  linarith

omit [FiniteDimensional ℝ L] in
private lemma symm (hy : y ∈ d.U) (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) :
    d.error y X Y Z = d.error y Y X Z := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have he := mvfderiv_mlieBracket (d.smooth y hy) (by simp) hX hY
  have ht := (b.g t).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree hX hY
  have h := d.isometry y hy (mlieBracket I X Y y) (Z y)
  rw [he, ← ht] at h
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply] at h
  unfold error push
  linarith

omit [FiniteDimensional ℝ L] in
lemma tangential (hy : y ∈ d.U)
    (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) (hZ : MDiffAt (T% Z) y) :
    η.B (mvfderiv I (d.push Y) y (X y)) (d.push Z y) =
      b.g t y ((b.g t).leviCivitaConnection Y y (X y)) (Z y) := by
  apply sub_eq_zero.mp
  change d.error y X Y Z = 0
  linarith [d.symm (Z := Z) hy hX hY, d.symm (Z := X) hy hY hZ,
    d.symm (Z := Y) hy hZ hX, d.skew (X := X) hy hY hZ,
    d.skew (X := Y) hy hZ hX, d.skew (X := Z) hy hX hY]

variable [T2Space M]

omit [FiniteDimensional ℝ L] in
lemma pull_deriv (hy : y ∈ d.U) (hY : MDiffAt (T% Y) y) (v : TangentSpace I y) :
    d.pull y (mvfderiv I (d.push Y) y v) = (b.g t).leviCivitaConnection Y y v := by
  apply sub_eq_zero.mp
  apply ((b.g t).nondegenerate y).1
  intro w
  change b.g t y (_ - _) w = 0
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, pull_pair]
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z,hZ,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  exact sub_eq_zero.mpr
    (d.tangential hy (hX.mdifferentiable (by simp) y) hY (hZ.mdifferentiable (by simp) y))

end Immersion

namespace Immersion.Normal

variable {b : Metric I M} {t : ℝ} {η : Minkowski L} {d : Immersion b t η}
  (n : d.Normal) {y : M}

variable [T2Space M] {X Y Z : ∀ z : M, TangentSpace I z}

omit [FiniteDimensional ℝ L] [T2Space M] in
lemma pull_normal (hy : y ∈ d.U) : d.pull y (n.ν y) = 0 := by
  apply ((b.g t).nondegenerate y).1
  intro w
  exact (d.pull_pair _ w).trans (n.ortho _ hy _)

/-- The Gauss formula for a spacelike hypersurface. -/
theorem gauss_formula (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U)
    (hY : MDiffAt (T% Y) y) (v : TangentSpace I y) :
    mvfderiv I (d.push Y) y v =
      mvfderiv I d.x y ((b.g t).leviCivitaConnection Y y v) +
      b.g t y (n.A y v) (Y y) • n.ν y := by
  apply n.ambient_ext hd hy
  · rw [n.normal_part hy hY, map_add, FunLike.coe_add, Pi.add_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, n.unit _ hy,
      η.symm (mvfderiv I d.x y _), n.ortho _ hy, n.second]
    unfold Immersion.push
    ring
  · intro w
    rw [← d.pull_pair, d.pull_deriv hy hY, map_add, FunLike.coe_add, Pi.add_apply,
      d.isometry _ hy, map_smul, FunLike.coe_smul, Pi.smul_apply, n.ortho _ hy, smul_zero, add_zero]

/-- Commutation on the normal gives the Codazzi equation. -/
theorem codazzi (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U)
    (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) :
    (b.g t).leviCivitaConnection (fun z => n.A z (Y z)) y (X y) -
      (b.g t).leviCivitaConnection (fun z => n.A z (X z)) y (Y y) =
    n.A y (mlieBracket I X Y y) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have he (W : ∀ z : M, TangentSpace I z) : (fun z => mvfderiv I n.ν z (W z)) =ᶠ[𝓝 y]
      d.push (fun z => n.A z (W z)) :=
    (d.open_U.eventually_mem hy).mono fun _ hz => n.weingarten hd hz _
  have h := congrArg (d.pull y) (mvfderiv_mlieBracket (n.smooth y hy) (by simp) hX hY)
  rw [(he Y).mvfderiv_eq, (he X).mvfderiv_eq, map_sub, d.pull_deriv hy (n.A_md hy hY),
    d.pull_deriv hy (n.A_md hy hX)] at h
  exact h.symm

private lemma second_pull (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U)
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (v : TangentSpace I y) :
    d.pull y (mvfderiv I (fun q => mvfderiv I (d.push Z) q (Y q)) y v) =
      (b.g t).leviCivitaConnection (fun q => (b.g t).leviCivitaConnection Z q (Y q)) y v +
      b.g t y (n.A y (Y y)) (Z y) • n.A y v := by
  have := nondegLCContMDiff (b.g t)
  let C := fun q => (b.g t).leviCivitaConnection Z q (Y q)
  have hc : CMDiff ∞ (T% C) :=
    (b.g t).leviCivitaConnection.contMDiff_apply (n := ∞) hY (by simpa using hZ)
  let a := fun q => b.g t q (n.A q (Y q)) (Z q)
  have ha : MDifferentiableAt I 𝓘(ℝ) a y :=
    nondeg_mdifferentiableAt_alongMap (b.g t) (f := id) mdifferentiableAt_id
      (V := fun q => n.A q (Y q)) (W := Z)
      (n.A_md hy (hY.mdifferentiable (by simp) y)) (hZ.mdifferentiable (by simp) y)
  have hn := (n.smooth y hy).mdifferentiableAt (by simp)
  have he : (fun q => mvfderiv I (d.push Z) q (Y q)) =ᶠ[𝓝 y]
      fun q => d.push C q + a q • n.ν q :=
    (d.open_U.eventually_mem hy).mono fun q hq =>
      n.gauss_formula hd hq (hZ.mdifferentiable (by simp) q) _
  have hs : MDifferentiableAt I 𝓘(ℝ,L) (fun q => a q • n.ν q) y := ha.smul hn
  have hC := hc.mdifferentiable (by simp) y
  rw [he.mvfderiv_eq, mvfderiv_fun_add (d.push_md hy hC) hs, mvfderiv_fun_smul ha hn]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, n.pull_normal hy,
    d.pull_deriv hy hC, smul_zero, add_zero]
  rfl

/-- Commutation on a pushed-forward vector field gives the Gauss equation. -/
theorem gauss (hd : Module.finrank ℝ E = 3) (hy : y ∈ d.U)
    (v w z : TangentSpace I y) :
    letI := nondegLCContMDiff (b.g t)
    (b.g t).leviCivitaConnection.curvatureTensor y v w z =
      b.g t y (n.A y v) z • n.A y w - b.g t y (n.A y w) z • n.A y v := by
  have := nondegLCContMDiff (b.g t)
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y,hY,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z,hZ,rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have h := congrArg (d.pull y) (mvfderiv_mlieBracket (d.push_smooth hy (hZ y)) (by simp)
    (hX.mdifferentiable (by simp) y) (hY.mdifferentiable (by simp) y))
  rw [map_sub, n.second_pull hd hy hY hZ, n.second_pull hd hy hX hZ,
    d.pull_deriv hy (hZ.mdifferentiable (by simp) y)] at h
  rw [(b.g t).leviCivitaConnection.curvatureTensor_apply y hX hY hZ, curvatureOperator_apply, h]
  abel

end Immersion.Normal

end HarnackFlows.CrossCurvature
