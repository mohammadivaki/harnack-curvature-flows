import HarnackFlows.Harnack.SpacelikeQuotient
import HarnackFlows.PDE.Applications

/-!
# The support function on a spacelike slice

For Remark 1.3, a linear Lorentz isometry preserving the image of one
complete slice induces a smooth change of labels on that slice.
Preservation of the future sheet fixes the sign of the normal.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (x : Hypersurface I M (FlatForm.minkowski V).metric) {t : ℝ} {q : M × ℝ}

open scoped InnerProductSpace


local notation "η" => FlatForm.lorentzForm V

omit [T2Space M] [I.Boundaryless] in
/-- Remark 1.4 with the future unit normal of the immersion. -/
theorem remark_1_4 (ht : t ∈ Ioo 0 x.T) (y : M)
    (hx : ‖(x.x (y,t)).2‖ < (x.x (y,t)).1)
    (hf : 0 < (x.ν (y,t) : ℝ × V).1) : 0 < x.support (y,t) := by
  let Z : ℝ × V := x.ν (y,t)
  have he : η Z Z = -1 := (x.hν_unit (y,t) ht).trans (x.minkowski_sign (q := (y,t)) ht)
  rw [FlatForm.lorentzForm_apply, real_inner_self_eq_norm_sq] at he
  have hn : ‖Z.2‖ < Z.1 := by
    change 0 < Z.1 at hf
    nlinarith
  rw [support,x.minkowski_sign (q := (y,t)) ht,neg_one_mul]
  change 0 < -(η (x.x (y,t)) Z)
  rw [FlatForm.lorentzForm_apply,add_comm,← sub_eq_add_neg]
  exact remark_1_4_support_pos hx hn

variable [PreconnectedSpace M]

private theorem label_smooth (ht : t ∈ Ioo 0 x.T) (hc : x.CompleteAt t ht)
    (L : (ℝ × V) ≃L[ℝ] (ℝ × V)) (k : M → M)
    (he : ∀ y, x.x (k y,t) = L (x.x (y,t))) : ContMDiff I I ∞ k := by
  have hL : ContMDiff I 𝓘(ℝ,V) ∞ (x.space t ∘ k) := by
    have hg : x.space t ∘ k = (ContinuousLinearMap.snd ℝ ℝ V) ∘ L ∘ fun y => x.x (y,t) :=
      funext fun y => congrArg Prod.snd (he y)
    rw [hg]
    exact (ContinuousLinearMap.snd ℝ ℝ V).contDiff.contMDiff.comp
      (L.contDiff.contMDiff.comp (x.slice_smooth ht))
  intro y
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ,V) ∞ (x.space t) (k y) :=
    isLocalDiffeomorphAt_of_injective_mfderiv (x.space_smooth ht).contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp)
      (x.space_injective_differential ht _) x.dimension
  refine (hloc.contMDiffAt_localInverse.comp y (hL y)).congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_eventuallyEq_right.comp_tendsto
    (hL y).continuousAt] with z hz
  exact x.space_injective ht hc hz.symm

/-- Remark 1.3. Equivariance of the normal and invariance of the support
function follow from the action on the image of this one slice. -/
theorem remark_1_3 (ht : t ∈ Ioo 0 x.T) (hc : x.CompleteAt t ht)
    (hf : ∀ y, 0 < (x.ν (y,t) : ℝ × V).1)
    (L : (ℝ × V) ≃L[ℝ] (ℝ × V)) (hi : ∀ u v, η (L u) (L v) = η u v)
    (hL : ∀ u, η u u = -1 → 0 < u.1 → 0 < (L u).1)
    (hs : ∀ y, ∃ z, x.x (z,t) = L (x.x (y,t))) (y z : M)
    (hz : x.x (z,t) = L (x.x (y,t))) :
    (x.ν (z,t) : ℝ × V) = L (x.ν (y,t)) ∧ x.support (z,t) = x.support (y,t) := by
  choose k he using hs
  have hez : z = k y := x.space_injective ht hc (congrArg Prod.snd (hz.trans (he y).symm))
  subst z
  have hk := (x.label_smooth ht hc L k he).mdifferentiable (by simp) y
  let X := fun w => x.x (w,t)
  have hd (v : TangentSpace I y) :
      x.dx (k y,t) (mfderiv I I k y v) = L (x.dx (y,t) v) := by
    have H : X ∘ k = L.toContinuousLinearMap ∘ X := funext he
    have hu := (x.slice_smooth ht).mdifferentiable (by simp)
    have h := L.toContinuousLinearMap.mvfderiv_comp_apply (hu y) v
    change mvfderiv I (L.toContinuousLinearMap ∘ X) y v = L _ at h
    rw [← H] at h
    erw [mvfderiv_comp_apply y (hu (k y)) hk] at h
    rw [← x.slice_derivative ht,← x.slice_derivative ht]
    exact h
  let u := L.symm (x.ν (k y,t))
  let v := x.projection (y,t) u
  let c := x.σ * η u (x.ν (y,t))
  have ho : η u (x.dx (y,t) v) = 0 := by
    erw [← hi,← hd v]
    change η (L (L.symm _)) _ = 0
    erw [L.apply_symm_apply]
    exact x.hν_orth (k y,t) ht _
  have hu : u = (x.dx (y,t) v : ℝ × V) + c • (x.ν (y,t) : ℝ × V) :=
    x.decompose (q := (y,t)) ht u
  have hv : v = 0 := by
    by_contra hn
    have hn' : η (x.ν (y,t)) (x.dx (y,t) v) = 0 := x.hν_orth (y,t) ht _
    erw [hu,map_add,map_smul,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,
      hn',smul_zero,add_zero] at ho
    exact (x.spacelike (y,t) ht v hn).ne' ho
  rw [hv,map_zero,zero_add] at hu
  have heq : (x.ν (k y,t) : ℝ × V) = c • L (x.ν (y,t)) := by
    erw [← map_smul, ← hu]
    exact (L.apply_symm_apply _).symm
  have hunit (w : M) : η (x.ν (w,t)) (x.ν (w,t)) = -1 :=
    (x.hν_unit (w,t) ht).trans (x.minkowski_sign (q := (w,t)) ht)
  have hsq := hunit (k y)
  erw [heq,map_smul,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    hi,hunit] at hsq
  have hpos : 0 < c * (L (x.ν (y,t))).1 := by
    have hh := hf (k y)
    rw [heq] at hh
    exact hh
  have hc' : c = 1 := by
    rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by nlinarith) with h | h
    · exact h
    rw [h,neg_one_mul] at hpos
    exact False.elim ((neg_neg_of_pos (hL _ (hunit y) (hf y))).not_ge hpos.le)
  rw [hc',one_smul] at heq
  refine ⟨heq,?_⟩
  change x.σ * η (x.x (k y,t)) (x.ν (k y,t)) = x.σ * η (x.x (y,t)) (x.ν (y,t))
  erw [heq,hz,hi]

/-- The descended function on the orbit space in Remark 1.3. -/
theorem support_on_quotient (ht : t ∈ Ioo 0 x.T) (hc : x.CompleteAt t ht)
    (hf : ∀ y, 0 < (x.ν (y,t) : ℝ × V).1)
    {G : Type*} [Group G] [MulAction G (ℝ × V)]
    (L : G → (ℝ × V) ≃L[ℝ] (ℝ × V)) (ha : ∀ a u, a • u = L a u)
    (hi : ∀ a u v, η (L a u) (L a v) = η u v)
    (hL : ∀ a u, η u u = -1 → 0 < u.1 → 0 < (L a u).1)
    (hs : ∀ a : G, ∀ y, ∃ z, x.x (z,t) = a • x.x (y,t)) :
    ∃ s : Quotient (x.sliceOrbit G t) → ℝ,
      ∀ y, s (Quotient.mk _ y) = x.support (y,t) := by
  let f (y : M) := x.support (y,t)
  have he (y z : M) (h : (x.sliceOrbit G t).r y z) : f y = f z := by
    obtain ⟨a,hz⟩ := (orbit_iff (G := G) (x := x) (t := t)).mp (Quotient.sound h)
    exact (x.remark_1_3 ht hc hf (L a) (hi a) (hL a)
      (fun p => (hs a p).imp (fun _ hh => hh.trans (ha a _)))
      y z (hz.symm.trans (ha a _))).2.symm
  exact ⟨Quotient.lift f he,fun _ => rfl⟩

end HarnackFlows.Hypersurface
