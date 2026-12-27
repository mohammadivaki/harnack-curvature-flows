import HarnackFlows.Intrinsic.UniqueLift
import HarnackFlows.Intrinsic.Einstein
import HarnackFlows.Intrinsic.MotionFamily

/-!
# Deck transformations of the lifted motion

The speed of the lifted motion is the pullback of the square root
of the Einstein determinant on the base. By the first variation of
the invariant metric, the second fundamental form is invariant.
The gradient defining the change of labels is equivariant, including
at the auxiliary times used to extend the motion.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}

namespace DeckProjection

variable (p : DeckProjection Γ IB pr) (a : Metric IB B) (ha : 0 < a.T)
  (S : Shape (p.lift a ha)) (hd : Module.finrank ℝ E = 3)
  {P : M ≃ₘ^∞⟮I, I⟯ M} (hP : pr ∘ P = pr)

def transformations (I : ModelWithCorners ℝ E H) (pr : M → B) :
    Set (M ≃ₘ^∞⟮I, I⟯ M) := {Q | pr ∘ Q = pr}

include p in
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] in
theorem full : DeckProjection (transformations I pr) IB pr := by
  refine ⟨p.smooth,p.onto,fun x y h => ?_⟩
  obtain ⟨Q,_,hQ,hs⟩ := p.orbit x y h
  exact ⟨Q,hs,hQ,hs⟩

include hd in
theorem speed_eq (ht : t ∈ Ioo 0 a.T) (z : M) :
    S.speed z t = rootDet (a.g t) (pr z) := by
  obtain ⟨e,ho⟩ := S.exists_basis hd ht z
  let e' := e.map ((p.smooth z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have he (i : Fin 3) : e' i = mfderiv I IB pr z (e i) := rfl
  have ho' : IsOrthonormal (a.g t) e' := by
    intro i j
    rw [he,he,← p.lift_apply a ha ht]
    exact ho i j
  rw [S.sqrt_det ht ho,rootDet_frame ho',
    Uniqueness.einstein_projected (p.lift_isometry a ha ht) e e' he]

include hP

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem invariant (ht : t ∈ Ioo 0 a.T) (z : M) (u v : TangentSpace I z) :
    (p.lift a ha).g t (P z) (mfderiv I I P z u) (mfderiv I I P z v) =
      (p.lift a ha).g t z u v := by
  let H := fun f : M → B => a.g t (f z) (mfderiv I IB f z u) (mfderiv I IB f z v)
  have he := congrArg H hP
  simp only [H,mfderiv_comp_apply _ ((p.smooth (P z)).mdifferentiableAt (by simp))
    (P.mdifferentiable (by simp) z), Function.comp_apply] at he
  rw [p.lift_apply a ha ht,p.lift_apply a ha ht]
  exact he

include hd

theorem speed_invariant (ht : t ∈ Ioo 0 a.T) (z : M) : S.speed (P z) t = S.speed z t := by
  rw [p.speed_eq a ha S hd ht,p.speed_eq a ha S hd ht]
  exact congrArg (rootDet (a.g t)) (congrFun hP z)

theorem second_invariant (ht : t ∈ Ioo 0 a.T) (z : M) (u v : TangentSpace I z) :
    (p.lift a ha).g t (P z) (S.A t (P z) (mfderiv I I P z u)) (mfderiv I I P z v) =
      (p.lift a ha).g t z (S.A t z u) v := by
  have he : (fun r => (p.lift a ha).g r (P z) (mfderiv I I P z u) (mfderiv I I P z v)) =ᶠ[𝓝 t]
      fun r => (p.lift a ha).g r z u v :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hr => p.invariant a ha hP hr z u v
  have hh := he.deriv_eq
  rw [S.variation t ht,S.variation t ht,← S.adjoint t ht,← S.adjoint t ht] at hh
  have hv : LinearMap.det (S.A t (P z)) = LinearMap.det (S.A t z) :=
    p.speed_invariant a ha S hd hP ht z
  rw [hv] at hh
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (S.det_pos t ht z).ne') hh

theorem tangential_invariant (ht : t ∈ Ioo 0 a.T) (z : M) :
    mfderiv I I P z (S.tangential z t) = S.tangential (P z) t := by
  let f := fun y => S.speed y t
  have hf : MDifferentiableAt I 𝓘(ℝ) f (P z) :=
    ((S.speed_smooth hd (P z) ht).comp (P z)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have he : f ∘ P = f := funext (p.speed_invariant a ha S hd hP ht)
  let Y := mfderiv I I P z (S.tangential z t)
  have hY (w : TangentSpace I (P z)) :
      (p.lift a ha).g t (P z) (S.A t (P z) w) Y = mvfderiv I f (P z) w := by
    obtain ⟨u,rfl⟩ := (P.isInvertible_mfderiv (x := z) (by simp)).surjective w
    unfold Y
    rw [p.second_invariant a ha S hd hP ht,S.tangential_grad hd ht,
      ← mvfderiv_comp_apply z hf (P.mdifferentiable (by simp) z),he]
  apply sub_eq_zero.mp
  by_contra hn
  have hp := S.positive t ht (P z) _ hn
  change 0 < (p.lift a ha).g t (P z) (S.A t (P z) (Y - S.tangential (P z) t))
    (Y - S.tangential (P z) t) at hp
  rw [map_sub ((p.lift a ha).g t (P z) _),hY,S.tangential_grad hd ht] at hp
  exact lt_irrefl _ (sub_pos.mp hp)

omit hP

variable [BoundarylessManifold I M]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {η : Minkowski L} {s r : ℝ} (hs : s ∈ Ioo 0 (p.lift a ha).T)
    (τ : TimeClamp 0 s r (p.lift a ha).T) (hsr : s < r)
    {d : Immersion (p.lift a ha) s η} {n : d.Normal} (D : S.Development n univ)

omit [BoundarylessManifold I M] in
theorem family_second (ht : t ∈ Ioo 0 (D.family hd hs τ hsr).T)
    (z : M) (u v : TangentSpace I z) :
    (D.family hd hs τ hsr).h (z,t) u v =
      (p.lift a ha).g (τ.time (s+t)) z (S.A (τ.time (s+t)) z u) v := by
  rw [← Uniqueness.Slice.pair _ ht (D.family_sign hd hs τ hsr) hd,
    D.family_metric hd hs τ hsr t ht,D.family_shape]

theorem standard_cover :
    Uniqueness.StandardCover (D.family hd hs τ hsr) (transformations I pr) := by
  refine ⟨D.family_standard hd hs τ hsr,D.family_sign hd hs τ hsr,?_,?_⟩
  · intro z t _
    rw [D.family_speed,D.family_shape]
    rfl
  · intro P hP
    change pr ∘ P = pr at hP
    constructor
    · intro t _ z
      rw [D.family_speed,D.family_speed]
      exact p.speed_invariant a ha S hd hP (τ.mem _) z
    · intro t ht z v u
      rw [p.family_second a ha S hd hs τ hsr D ht,p.family_second a ha S hd hs τ hsr D ht]
      exact p.second_invariant a ha S hd hP (τ.mem _) z v u
    · intro t z
      rw [D.family_V,D.family_V]
      exact p.tangential_invariant a ha S hd hP (τ.mem _) z

omit [BoundarylessManifold I M] in
theorem projects : Uniqueness.Projects (D.family hd hs τ hsr) pr (fun u => a.g (s+u)) := by
  intro u hu z v w
  have he : τ.time (s+u) = s+u := by
    change u ∈ Ioo 0 (r-s) at hu
    exact τ.eq ⟨by linarith [hu.1],by linarith [hu.2]⟩
  rw [D.family_metric hd hs τ hsr u hu,p.lift_apply a ha (τ.mem _),he]

end DeckProjection

end HarnackFlows.CrossCurvature
