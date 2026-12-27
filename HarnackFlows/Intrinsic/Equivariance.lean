import HarnackFlows.Intrinsic.SectionSix

/-!
# Equivariance of the developed Gauss curvature flow

At the chosen time a deck transformation acts by an affine Lorentz isometry.
Pulling the moving frame back and applying the inverse affine isometry gives
the same initial frame. Uniqueness of the linear system gives equivariance at
every time in the open interval.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}

namespace DeckProjection

variable (p : DeckProjection Γ IB pr) (a : Metric IB B) (ha : 0 < a.T)
  (S : Shape (p.lift a ha)) (hd : Module.finrank ℝ E = 3)
  {P : M ≃ₘ^∞⟮I, I⟯ M} (hP : pr ∘ P = pr)

include hd hP in
theorem shape_invariant (ht : t ∈ Ioo 0 a.T) (z : M) (u : TangentSpace I z) :
    mfderiv I I P z (S.A t z u) = S.A t (P z) (mfderiv I I P z u) := by
  apply sub_eq_zero.mp
  by_contra hn
  have hp := (p.lift a ha).pos t ht (P z) _ hn
  have h (v : TangentSpace I (P z)) :
      (p.lift a ha).g t (P z)
        (mfderiv I I P z (S.A t z u) - S.A t (P z) (mfderiv I I P z u)) v = 0 := by
    obtain ⟨w,rfl⟩ := (P.isInvertible_mfderiv (x := z) (by simp)).surjective v
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    rw [p.invariant a ha hP ht,
      p.second_invariant a ha S hd hP ht,sub_self]
  exact hp.ne (h _).symm

end DeckProjection

namespace Shape.Development

variable {b : Metric I M} {s : ℝ} {a : Shape b}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L} {d : Immersion b s η} {n : d.Normal} (D : a.Development n univ)
  (P : M ≃ₘ^∞⟮I, I⟯ M) (g : Rigid η)

open Rigid
local notation "J" => I.prod 𝓘(ℝ)

def mapPos (q : M × ℝ) : L := act g (D.pos (P q.1,q.2))
def mapNormal (q : M × ℝ) : L := lin g (D.normal (P q.1,q.2))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ L] in
lemma slice_md {f : M × ℝ → L} {x : M}
    (h : ContMDiffAt J 𝓘(ℝ,L) ∞ f (x,t)) :
    MDifferentiableAt I 𝓘(ℝ,L) (fun y => f (y,t)) x :=
  (h.comp x (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)

theorem mapPos_dx (ht : t ∈ Ioo 0 b.T) (z : M) (v : TangentSpace I z) :
    mvfderiv I (fun y => D.mapPos P g (y,t)) z v =
      lin g (mvfderiv I (fun y => D.pos (y,t)) (P z) (mfderiv I I P z v)) := by
  let f := fun y => D.pos (y,t)
  have h : MDifferentiableAt I 𝓘(ℝ,L) f (P z) :=
    slice_md (D.smooth _ (mem_univ _) _ ht)
  have hP := P.mdifferentiable (by simp) z
  change mvfderiv I (fun y => act g (f (P y))) z v = _
  rw [show (fun y => act g (f (P y))) = (fun y => lin g (f (P y)) + act g 0) from
    funext fun _ => act_eq _ _]
  rw [mvfderiv_add_const]
  exact ((lin g).mvfderiv_comp_apply (h.comp z hP) v).trans
    (congrArg (lin g) (mvfderiv_comp_apply z h hP v))

theorem mapNormal_dx (ht : t ∈ Ioo 0 b.T) (z : M) (v : TangentSpace I z) :
    mvfderiv I (fun y => D.mapNormal P g (y,t)) z v =
      lin g (mvfderiv I (fun y => D.normal (y,t)) (P z) (mfderiv I I P z v)) := by
  let f := fun y => D.normal (y,t)
  have h : MDifferentiableAt I 𝓘(ℝ,L) f (P z) :=
    slice_md (D.regular _ (mem_univ _) _ ht)
  have hP := P.mdifferentiable (by simp) z
  exact ((lin g).mvfderiv_comp_apply (h.comp z hP) v).trans
    (congrArg (lin g) (mvfderiv_comp_apply z h hP v))

variable (h₀ : ∀ z, act g (d.x (P z)) = d.x z)
  (hν : ∀ z, lin g (n.ν (P z)) = n.ν z)
  (hd : Module.finrank ℝ E = 3)
  (hg : ∀ t ∈ Ioo 0 b.T, ∀ z u v,
    b.g t (P z) (mfderiv I I P z u) (mfderiv I I P z v) = b.g t z u v)
  (hA : ∀ t ∈ Ioo 0 b.T, ∀ z u,
    mfderiv I I P z (a.A t z u) = a.A t (P z) (mfderiv I I P z u))
  (hK : ∀ t ∈ Ioo 0 b.T, ∀ z, a.speed (P z) t = a.speed z t)
  (hV : ∀ t ∈ Ioo 0 b.T, ∀ z, mfderiv I I P z (a.tangential z t) = a.tangential (P z) t)

include h₀ hν hg hA hK hV in
def transport : a.Development n univ where
  open_U := isOpen_univ
  pos := D.mapPos P g
  normal := D.mapNormal P g
  smooth z _ t ht := by
    have hc : ContMDiffAt J J ∞ (fun w : M × ℝ => (P w.1,w.2)) (z,t) :=
      (P.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    have h := (D.smooth (P z) (mem_univ _) _ ht).comp (z,t) hc
    rw [show D.mapPos P g = (fun w => lin g (D.pos (P w.1,w.2)) + act g 0) from
      funext fun _ => act_eq _ _]
    exact ((lin g).contMDiff.contMDiffAt.comp _ h).add contMDiffAt_const
  regular z _ t ht := by
    have hc : ContMDiffAt J J ∞ (fun w : M × ℝ => (P w.1,w.2)) (z,t) :=
      (P.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (lin g).contMDiff.contMDiffAt.comp _
      ((D.regular (P z) (mem_univ _) _ ht).comp (z,t) hc)
  pos_start z _ := by
    change act g (D.pos (P z,s)) = _
    rw [D.pos_start _ (mem_univ _),h₀]
  normal_start z _ := by
    change lin g (D.normal (P z,s)) = _
    rw [D.normal_start _ (mem_univ _),hν]
  metric z _ t ht u v := by
    rw [mapPos_dx _ _ _ ht,mapPos_dx _ _ _ ht,form,D.metric _ (mem_univ _) _ ht,hg _ ht]
  unit z _ t ht := by
    change η.B (lin g _) (lin g _) = _
    rw [form,D.unit _ (mem_univ _) _ ht]
  ortho z _ t ht v := by
    rw [mapPos_dx _ _ _ ht]
    exact (form g _ _).trans (D.ortho _ (mem_univ _) _ ht _)
  weingarten z _ t ht v := by
    rw [mapNormal_dx _ _ _ ht,mapPos_dx _ _ _ ht,D.weingarten _ (mem_univ _) _ ht,hA _ ht]
  velocity z _ t ht := by
    have hv := ((lin g).hasFDerivAt.comp_hasDerivAt t
      (D.velocity (P z) (mem_univ _) _ ht)).add_const (act g 0)
    rw [map_smul,hK _ ht] at hv
    exact hv.congr_of_eventuallyEq (Eventually.of_forall fun _ => act_eq _ _)
  normal_dt z _ t ht := by
    rw [mapPos_dx _ _ _ ht,hA _ ht,hV _ ht]
    exact (lin g).hasFDerivAt.comp_hasDerivAt t (D.normal_dt (P z) (mem_univ _) _ ht)
  tangent_dt z _ t ht v := by
    have hv := (lin g).hasFDerivAt.comp_hasDerivAt t
      (D.tangent_dt (P z) (mem_univ _) _ ht (mfderiv I I P z v))
    rw [map_add,map_smul,map_smul,hK _ ht,← hA _ ht,← hV _ ht,← hA _ ht,hg _ ht] at hv
    rw [mapPos_dx _ _ _ ht]
    exact hv.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem ht).mono
      fun _ hu => D.mapPos_dx P g hu z v)

include h₀ hν hg hA hK hV hd in
theorem equivariant (hs : s ∈ Ioo 0 b.T) (ht : t ∈ Ioo 0 b.T) (z : M) :
    act g (D.pos (P z,t)) = D.pos (z,t) ∧ lin g (D.normal (P z,t)) = D.normal (z,t) :=
  (D.transport P g h₀ hν hg hA hK hV).agree hd D hs (mem_univ z) (mem_univ z) ht

end Shape.Development

end HarnackFlows.CrossCurvature
