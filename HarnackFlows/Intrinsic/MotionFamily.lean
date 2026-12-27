import HarnackFlows.Intrinsic.MotionGluing
import HarnackFlows.Geometry.Hypersurface
import HarnackFlows.Geometry.AffineMetric
import HarnackFlows.Harnack.Mean

/-!
# The Gauss curvature flow on an interior slab

When the initial immersion is defined on the whole manifold, the
development gives a strictly convex spacelike family. Its first form
is the given metric and its normal velocity is the determinant of
the positive shape operator. The time change is the identity on the
chosen slab up to translation.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {b : Metric I M} {s t : ℝ} {x : M}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}

open Motion

namespace Shape

namespace Development

variable {a : Shape b} {d : Immersion b s η} {n : d.Normal}
  (D : a.Development n univ)


local notation "J" => I.prod 𝓘(ℝ)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [T2Space M] in
lemma slice_derivative {f : M × ℝ → L} {q : M × ℝ}
    (hf : ContMDiffAt J 𝓘(ℝ,L) ∞ f q) (v : TangentSpace I q.1) :
    mfderiv J 𝓘(ℝ,L) f q (v,(0:ℝ)) = (mvfderiv I (fun y => f (y,q.2)) q.1 v : L) := by
  let c := fun z : M => (z,q.2)
  have hc : MDifferentiableAt I J c q.1 := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mfderiv I J c q.1 v = (v,(0:ℝ)) := by
    have h₁ : MDifferentiableAt I I id q.1 := mdifferentiableAt_id
    have h₂ : MDifferentiableAt I 𝓘(ℝ) (fun _ => q.2) q.1 := mdifferentiableAt_const
    erw [mfderiv_prodMk h₁ h₂, mfderiv_id, mfderiv_const]
    rfl
  have he := mfderiv_comp_apply q.1 (g := f) (hf.mdifferentiableAt (by simp)) hc v
  rw [hd] at he
  exact he.symm.trans ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := I)
    (fun z => f (z,q.2)) q.1 v).trans (NormedSpace.fromTangentSpace_apply _ _)).symm

omit [FiniteDimensional ℝ L] in
lemma normal_smooth {q : M × ℝ} (ht : q.2 ∈ Ioo 0 b.T) :
    ContMDiffAt J 𝓘(ℝ,L).tangent ∞
      (fun p => TotalSpace.mk' L (D.pos p) (D.normal p) : M × ℝ → TangentBundle 𝓘(ℝ,L) L) q :=
  contMDiffAt_tangentBundle_mk_modelSpace
    (D.smooth _ (mem_univ _) _ ht) (D.regular _ (mem_univ _) _ ht)

lemma normal_along {q : M × ℝ} (ht : q.2 ∈ Ioo 0 b.T) (v : TangentSpace I q.1) :
    η.toFlatForm.metric.leviCivitaConnection.alongMap J D.pos (fun p => D.normal p) q (v,(0:ℝ)) =
      (D.dx q.1 q.2 (a.A q.2 q.1 v) : L) := by
  erw [η.toFlatForm.along ((D.normal_smooth ht).mdifferentiableAt (by simp))]
  exact (slice_derivative (f := D.normal) (q := q)
    (D.regular _ (mem_univ _) _ ht) v).trans
      (D.weingarten _ (mem_univ _) _ ht v)

variable (hd : Module.finrank ℝ E = 3) (hs : s ∈ Ioo 0 b.T)

def surface : Hypersurface I M η.toFlatForm.metric where
  codim := by rw [hd,η.dimension]
  T := b.T
  hT := hs.1.trans hs.2
  σ := -1
  hσ := by norm_num
  x := D.pos
  hx_sm _ ht := D.smooth _ (mem_univ _) _ ht
  ν := fun p => D.normal p
  hν_sm _ ht := D.normal_smooth ht
  hν_unit _ ht := D.unit _ (mem_univ _) _ ht
  hν_orth q ht v := by
    rw [slice_derivative (f := D.pos) (q := q) (D.smooth _ (mem_univ _) _ ht)]
    exact D.ortho _ (mem_univ _) _ ht v
  spacelike q ht v hv := by
    rw [slice_derivative (f := D.pos) (q := q) (D.smooth _ (mem_univ _) _ ht)]
    exact (D.metric _ (mem_univ _) _ ht v v).symm ▸ b.pos _ ht _ v hv
  hh_pos q ht v hv := by
    rw [D.normal_along ht v,
      slice_derivative (f := D.pos) (q := q) (D.smooth _ (mem_univ _) _ ht)]
    exact (D.metric _ (mem_univ _) _ ht (a.A q.2 q.1 v) v).symm ▸ a.positive _ ht _ v hv

omit [FiniteDimensional ℝ L] in
lemma velocity_eq {q : M × ℝ} (ht : q.2 ∈ Ioo 0 b.T) :
    mfderiv J 𝓘(ℝ,L) D.pos q (dtField I q) =
      (a.speed q.1 q.2 • D.normal q : L) := by
  let c := fun r : ℝ => (q.1,r)
  have hc : MDifferentiableAt 𝓘(ℝ) J c q.2 := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hd : mfderiv 𝓘(ℝ) J c q.2 (1:ℝ) = dtField I q := by
    have h₁ : MDifferentiableAt 𝓘(ℝ) I (fun _ => q.1) q.2 := mdifferentiableAt_const
    have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id q.2 := mdifferentiableAt_id
    erw [mfderiv_prodMk h₁ h₂, mfderiv_id, mfderiv_const]
    rfl
  have he := mfderiv_comp_apply q.2 (g := D.pos)
    ((D.smooth _ (mem_univ _) _ ht).mdifferentiableAt (by simp)) hc (1:ℝ)
  rw [hd] at he
  have h := hasMFDerivAt_iff_hasFDerivAt.mpr (D.velocity q.1 (mem_univ _) _ ht).hasFDerivAt
  refine he.symm.trans ?_
  change mfderiv 𝓘(ℝ) 𝓘(ℝ,L) (fun u => D.pos (q.1,u)) q.2 (1:ℝ) = _
  rw [h.mfderiv]
  exact one_smul ℝ _

theorem speed_eq (x : M) (ht : t ∈ Ioo 0 b.T) :
    (D.surface hd hs).f x t = a.speed x t := by
  apply (D.surface hd hs).speed_eq (q := (x,t)) ht
  rw [show (D.surface hd hs).σ = -1 from rfl,neg_neg,one_mul]
  exact D.velocity_eq (q := (x,t)) ht

lemma regular_speed : (D.surface hd hs).RegularSpeed := by
  intro x t ht
  rw [D.speed_eq hd hs x ht]
  exact (a.det_pos _ ht _).ne'

def interior := (D.surface hd hs).toInterior (D.regular_speed hd hs)

theorem standard : (D.interior hd hs).Standard := by
  intro q hq
  change _ = ( -(-1 : ℝ) * (D.surface hd hs).f q.1 q.2) • _
  rw [D.speed_eq hd hs q.1 hq,neg_neg,one_mul]
  exact D.velocity_eq (q := q) hq

theorem interior_shape (x : M) (ht : t ∈ Ioo 0 b.T) (v : TangentSpace I x) :
    (D.interior hd hs).shape (x,t) v = a.A t x v := by
  refine Eq.trans ?_ ((D.interior hd hs).htanProj_dx (x,t) ht (a.A t x v))
  exact congrArg ((D.interior hd hs).tanProj (x,t))
    ((D.normal_along (q := (x,t)) ht v).trans
      (slice_derivative (f := D.pos) (q := (x,t)) (D.smooth x (mem_univ _) _ ht)
        (a.A t x v)).symm)

theorem interior_V (x : M) (ht : t ∈ Ioo 0 b.T) :
    (D.interior hd hs).V_field x t = a.tangential x t := by
  let V := (D.interior hd hs).V_field x t
  have he (v : TangentSpace I x) :
      b.g t x (a.A t x V) v = mvfderiv I (fun y => a.speed y t) x v := by
    have hh := (D.interior hd hs).hV_grad (x,t) ht v
    have hf : (fun y => (D.interior hd hs).f y t) = fun y => a.speed y t :=
      funext fun y => D.speed_eq hd hs y ht
    dsimp only at hh
    rw [hf] at hh
    refine Eq.trans (D.metric x (mem_univ _) t ht (a.A t x V) v).symm ?_
    refine Eq.trans ?_ hh
    exact congrArg₂ (fun u w => η.B u w)
      (D.normal_along (q := (x,t)) ht V).symm
      (slice_derivative (f := D.pos) (q := (x,t)) (D.smooth x (mem_univ _) _ ht) v).symm
  have he' (v : TangentSpace I x) :
      b.g t x (a.A t x v) V = mvfderiv I (fun y => a.speed y t) x v := by
    rw [a.adjoint t ht, (b.g t).apply_comm,he]
  apply sub_eq_zero.mp
  by_contra hn
  have hp := a.positive t ht x _ hn
  change 0 < b.g t x (a.A t x (V - a.tangential x t)) (V - a.tangential x t) at hp
  rw [map_sub (b.g t x _),he', a.tangential_grad hd ht, sub_self] at hp
  exact lt_irrefl _ hp

variable {r : ℝ} (τ : TimeClamp 0 s r b.T) (hsr : s < r)

/-- Restrict the motion to the slab `[s,r]` and translate its time origin to zero. -/
def family : SpacelikeFamily I M η.toFlatForm.metric := (D.interior hd hs).onSlab τ hsr

theorem family_T : (D.family hd hs τ hsr).T = r - s := rfl

theorem family_sign : (D.family hd hs τ hsr).σ = -1 := rfl

theorem family_standard [BoundarylessManifold I M] : (D.family hd hs τ hsr).Standard :=
  (D.interior hd hs).standard_onSlab τ hsr (D.standard hd hs)

theorem family_pos (x : M) (t : ℝ) :
    (D.family hd hs τ hsr).x (x,t) = D.pos (x,τ.time (s+t)) := rfl

theorem family_normal (x : M) (t : ℝ) :
    (D.family hd hs τ hsr).ν (x,t) = (D.normal (x,τ.time (s+t)) : L) := rfl

theorem family_initial (x : M) :
    (D.family hd hs τ hsr).x (x,0) = d.x x ∧
    (D.family hd hs τ hsr).ν (x,0) = (n.ν x : L) := by
  change D.pos (x, τ.time (s+0)) = d.x x ∧ D.normal (x, τ.time (s+0)) = n.ν x
  rw [add_zero, τ.eq ⟨le_rfl, hsr.le⟩]
  exact ⟨D.pos_start x (mem_univ _), D.normal_start x (mem_univ _)⟩

theorem family_speed (x : M) (t : ℝ) :
    (D.family hd hs τ hsr).f x t = a.speed x (τ.time (s+t)) :=
  D.speed_eq hd hs x (τ.mem _)

theorem family_V (x : M) (t : ℝ) :
    (D.family hd hs τ hsr).V_field x t = a.tangential x (τ.time (s+t)) :=
  D.interior_V hd hs x (τ.mem _)

theorem family_shape (x : M) (t : ℝ) :
    (D.family hd hs τ hsr).shapeEnd (x,t) = a.A (τ.time (s+t)) x := by
  apply LinearMap.ext
  intro v
  exact ((D.interior hd hs).onSlab_shape τ hsr (x,t) v).trans
    (D.interior_shape hd hs x (τ.mem _) v)

theorem family_metric (t : ℝ) (ht : t ∈ Ioo 0 (D.family hd hs τ hsr).T)
    (x : M) (v w : TangentSpace I x) :
    (D.family hd hs τ hsr).gMetric t ht x v w = b.g (τ.time (s+t)) x v w := by
  let u := τ.time (s+t)
  have hu : u ∈ Ioo 0 b.T := τ.mem _
  refine Eq.trans ?_ (D.metric x (mem_univ _) u hu v w)
  exact congrArg₂ (fun e f => η.B e f)
    (slice_derivative (f := D.pos) (q := (x,u)) (D.smooth x (mem_univ _) _ hu) v)
    (slice_derivative (f := D.pos) (q := (x,u)) (D.smooth x (mem_univ _) _ hu) w)

end Development

theorem develop_univ (a : Shape b) {d : Immersion b s η} (n : d.Normal)
    (hd : Module.finrank ℝ E = 3) [BoundarylessManifold I M] (hs : s ∈ Ioo 0 b.T)
    (hu : d.U = univ) (hp : ∀ x, n.Positive x) : Nonempty (a.Development n univ) := by
  rw [← hu]
  exact a.develop n hd hs (fun x _ => hp x)

end Shape

end HarnackFlows.CrossCurvature
