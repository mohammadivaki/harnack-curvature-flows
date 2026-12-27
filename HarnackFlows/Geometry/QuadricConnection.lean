import HarnackFlows.Geometry.Quadric
import HarnackFlows.Harnack.MainTheorems

/-!
# The Gauss formula of a unit quadric

Metric compatibility and equality of the torsions determine the tangential
component of the ordinary derivative. The normal component follows by
differentiating orthogonality to the position vector.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace Quadric

variable
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {τ : ℝ} {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric b τ g)

section
omit [T2Space N] [FiniteDimensional ℝ EN] [FiniteDimensional ℝ A]

theorem smooth : ContMDiff IN 𝓘(ℝ,A) ∞ Q.ι := Q.embedding.contMDiff

theorem orthogonal (z : N) (v : TangentSpace IN z) :
    b.B (mvfderiv IN Q.ι z v) (Q.ι z) = 0 := (Q.tangent z _).mp ⟨v, rfl⟩

theorem injective (z : N) : Injective (mvfderiv IN Q.ι z) :=
  Q.embedding.isImmersion.mfderiv_injective (by simp) z

theorem ext {z : N} {u w : A}
    (hn : b.B u (Q.ι z) = b.B w (Q.ι z))
    (ht : ∀ v, b.B u (mvfderiv IN Q.ι z v) = b.B w (mvfderiv IN Q.ι z v)) :
    u = w := by
  apply sub_eq_zero.mp
  apply b.perp_nondeg Q.sign (Q.unit z)
  · simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, hn, sub_self]
  · intro v hv
    obtain ⟨a, rfl⟩ := (Q.tangent z v).mpr hv
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, ht, sub_self]

/-- View an intrinsic field in the flat vector space. -/
def push (X : ∀ z : N, TangentSpace IN z) (z : N) : A := mvfderiv IN Q.ι z (X z)

theorem push_sm {X : ∀ z : N, TangentSpace IN z} (hX : CMDiff ∞ (T% X)) :
    ContMDiff IN 𝓘(ℝ,A) ∞ (Q.push X) :=
  fun z => ((Q.smooth z).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' EN z (X z))
    (m := ∞) (by simp)).comp z (hX z)

theorem normal_part {Y : ∀ z : N, TangentSpace IN z} (hY : CMDiff ∞ (T% Y))
    {z : N} (v : TangentSpace IN z) :
    b.B (mvfderiv IN (Q.push Y) z v) (Q.ι z) = -g z (Y z) v := by
  have he : (fun r => b.B (Q.push Y r) (Q.ι r)) = fun _ => (0 : ℝ) :=
    funext fun _ => Q.orthogonal _ _
  have h := b.deriv_pair ((Q.push_sm hY).mdifferentiable (by simp) z)
    (Q.smooth.mdifferentiable (by simp) z) v
  rw [he, mvfderiv_const] at h
  have ht : b.B (Q.push Y z) (mvfderiv IN Q.ι z v) = g z (Y z) v := Q.isometry z _ _
  rw [ht] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end

/-- Pair the difference between the two connections with a third field. -/
private def errorTerm (z : N) (X Y Z : ∀ x : N, TangentSpace IN x) :=
  b.B (mvfderiv IN (Q.push Y) z (X z)) (Q.push Z z) -
    g z (g.leviCivitaConnection Y z (X z)) (Z z)

section
omit [T2Space N] [FiniteDimensional ℝ A]

private theorem error_skew (z : N) {X Y Z : ∀ x : N, TangentSpace IN x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    Q.errorTerm z X Y Z + Q.errorTerm z X Z Y = 0 := by
  have he : (fun r => b.B (Q.push Y r) (Q.push Z r)) = fun r => g r (Y r) (Z r) :=
    funext fun _ => Q.isometry _ _ _
  have hd := b.deriv_pair ((Q.push_sm hY).mdifferentiable (by simp) z)
    ((Q.push_sm hZ).mdifferentiable (by simp) z) (X z)
  rw [he, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (hY.mdifferentiable (by simp) z) (hZ.mdifferentiable (by simp) z) (X z),
    g.apply_comm z (Y z), b.symm (Q.push Y z)] at hd
  unfold errorTerm
  linarith

private theorem error_symm (z : N) {X Y Z : ∀ x : N, TangentSpace IN x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    Q.errorTerm z X Y Z = Q.errorTerm z Y X Z := by
  have : IsManifold IN (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have he := mvfderiv_mlieBracket (Q.smooth z) (by simp)
    (hX.mdifferentiable (by simp) z) (hY.mdifferentiable (by simp) z)
  have ht := g.leviCivitaConnection.torsion_eq_zero_iff.mp
    g.isLeviCivitaConnection_leviCivitaConnection.torsion
    (hX.mdifferentiable (by simp) z) (hY.mdifferentiable (by simp) z)
  have h := Q.isometry z (mlieBracket IN X Y z) (Z z)
  rw [he, ← ht] at h
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply] at h
  unfold errorTerm push
  linarith

private theorem tangential_part (z : N) {X Y Z : ∀ x : N, TangentSpace IN x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    b.B (mvfderiv IN (Q.push Y) z (X z)) (Q.push Z z) =
      g z (g.leviCivitaConnection Y z (X z)) (Z z) := by
  suffices Q.errorTerm z X Y Z = 0 from sub_eq_zero.mp this
  linarith [Q.error_symm (Z := Z) z hX hY, Q.error_symm (Z := X) z hY hZ,
    Q.error_symm (Z := Y) z hZ hX, Q.error_skew (X := X) z hY hZ,
    Q.error_skew (X := Y) z hZ hX, Q.error_skew (X := Z) z hX hY]

end

omit [FiniteDimensional ℝ A] in
theorem gauss_field {Y : ∀ z : N, TangentSpace IN z} (hY : CMDiff ∞ (T% Y))
    {z : N} (v : TangentSpace IN z) :
    mvfderiv IN (Q.push Y) z v =
      mvfderiv IN Q.ι z (g.leviCivitaConnection Y z v) - (τ * g z (Y z) v) • Q.ι z := by
  apply Q.ext (z := z)
  · simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.normal_part hY, Q.orthogonal, Q.unit]
    linear_combination g z (Y z) v * Q.sign
  · intro w
    simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.isometry, b.symm (Q.ι z), Q.orthogonal, mul_zero, sub_zero]
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ w
    exact Q.tangential_part z hX hY hZ

section
omit [FiniteDimensional ℝ A]

private theorem d2_tangent {Y Z : ∀ z : N, TangentSpace IN z}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {z : N} (v w : TangentSpace IN z) :
    b.B (mvfderiv IN (fun q => mvfderiv IN (Q.push Z) q (Y q)) z v)
      (mvfderiv IN Q.ι z w) =
        g z (g.leviCivitaConnection (fun q => g.leviCivitaConnection Z q (Y q)) z v) w -
          τ * g z (Z z) (Y z) * g z v w := by
  have := nondegLCContMDiff g
  let C := fun q => g.leviCivitaConnection Z q (Y q)
  have hc : CMDiff ∞ (T% C) :=
    g.leviCivitaConnection.contMDiff_apply (n := ∞) hY (by simpa using hZ)
  let a := fun q => τ * g q (Z q) (Y q)
  have ha : MDifferentiableAt IN 𝓘(ℝ) a z :=
    (contMDiff_const.mul (nondeg_contMDiff_apply g hZ hY) : ContMDiff IN 𝓘(ℝ) ∞ a).mdifferentiable
      (by simp) z
  have hh := Q.smooth.mdifferentiable (by simp) z
  have he : (fun q => mvfderiv IN (Q.push Z) q (Y q)) = fun q => Q.push C q - a q • Q.ι q :=
    funext fun _ => Q.gauss_field hZ _
  have hs : MDifferentiableAt IN 𝓘(ℝ,A) (fun q => a q • Q.ι q) z := ha.smul hh
  rw [he, mvfderiv_fun_sub ((Q.push_sm hc).mdifferentiable (by simp) z) hs,
    mvfderiv_fun_smul ha hh]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, Q.gauss_field hc, map_sub, map_smul,
    map_add, smul_eq_mul, Q.isometry, b.symm (Q.ι z), Q.orthogonal, mul_zero, sub_zero, add_zero]
  rfl

include Q in
/-- The polar target has curvature one in both cases of Theorem 1.9. -/
theorem curvature : HasConstSectCurv g τ := by
  intro z u v w a
  have := nondegLCContMDiff g
  have : IsManifold IN (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ w
  have he := mvfderiv_mlieBracket (Q.push_sm hZ z) (by simp)
    (hX.mdifferentiable (by simp) z) (hY.mdifferentiable (by simp) z)
  have h := congrArg (fun r => b.B r (mvfderiv IN Q.ι z a)) he
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, Q.d2_tangent hY hZ, Q.d2_tangent hX hZ,
    Q.gauss_field hZ, map_sub, FunLike.coe_sub, Pi.sub_apply, Q.isometry, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.symm (Q.ι z), Q.orthogonal, mul_zero, sub_zero,
    g.apply_comm z (Z z) (Y z), g.apply_comm z (Z z) (X z)] at h
  unfold nondegRm
  rw [g.leviCivitaConnection.curvatureTensor_apply z hX hY hZ, curvatureOperator_apply]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The Gauss formula for an arbitrary field along a map into the quadric. -/
theorem gauss {x : M → N} {p : M} (hx : ContMDiffAt I IN ∞ x p)
    {Y : ∀ q : M, TangentSpace IN (x q)}
    (hY : ContMDiffAt I IN.tangent ∞ (fun q => TotalSpace.mk' EN (x q) (Y q)) p)
    (v : TangentSpace I p) :
    mvfderiv I (fun q => mvfderiv IN Q.ι (x q) (Y q)) p v =
      mvfderiv IN Q.ι (x p) (g.leviCivitaConnection.alongMap I x Y p v) -
        (τ * g (x p) (Y p) (mfderiv I IN x p v)) • Q.ι (x p) := by
  let F := fun q => mvfderiv IN Q.ι (x q) (Y q)
  have hF : MDifferentiableAt I 𝓘(ℝ,A) F p :=
    (((Q.smooth (x p)).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' EN (x p) (Y p))
      (m := ∞) (by simp)).comp p hY).mdifferentiableAt (by simp)
  have hdx := hx.mdifferentiableAt (by simp)
  have hi := Q.smooth.mdifferentiable (by simp) (x p)
  apply Q.ext (z := x p)
  · have he : (fun q => b.B (F q) ((Q.ι ∘ x) q)) = fun _ => (0 : ℝ) :=
      funext fun _ => Q.orthogonal _ _
    have hd := b.deriv_pair hF (hi.comp p hdx) v
    rw [he, mvfderiv_const, mvfderiv_comp_apply p hi hdx] at hd
    simp only [F, Function.comp_apply, FunLike.coe_zero, Pi.zero_apply, Q.isometry] at hd
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.unit, Q.orthogonal]
    linear_combination g (x p) (Y p) (mfderiv I IN x p v) * Q.sign - hd
  · intro w
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ w
    have he : (fun q => b.B (F q) ((Q.push W ∘ x) q)) = fun q => g (x q) (Y q) (W (x q)) :=
      funext fun _ => Q.isometry _ _ _
    have hw := (Q.push_sm hW).mdifferentiable (by simp) (x p)
    have hd := b.deriv_pair hF (hw.comp p hdx) v
    have hW' := hW.mdifferentiable (by simp) (x p)
    have hW'' : MDifferentiableAt I IN.tangent (fun q => TotalSpace.mk' EN (x q) (W (x q))) p := hW'.comp p hdx
    rw [he, nondeg_mvfderiv_alongMap g hdx (hY.mdifferentiableAt (by simp)) hW'' v,
      g.leviCivitaConnection.alongMap_pullback x hdx hW', ContinuousLinearMap.comp_apply,
      mvfderiv_comp_apply p hw hdx, Q.gauss_field hW] at hd
    simp only [F, Function.comp_apply, push, map_sub, map_smul, smul_eq_mul, Q.isometry,
      Q.orthogonal, mul_zero, sub_zero] at hd
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.isometry, b.symm (Q.ι (x p)), Q.orthogonal, mul_zero, sub_zero]
    exact (add_right_cancel hd).symm

end

end Quadric
end HarnackFlows

