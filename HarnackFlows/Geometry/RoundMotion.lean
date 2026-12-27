import HarnackFlows.Geometry.Round
import HarnackFlows.Geometry.QuadricMotion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Round solutions on the smooth label sphere

The differential of the inclusion of the label sphere takes values in
the orthogonal plane. Restricting the latitude formulas to this plane
gives the Weingarten equation. The time derivative has the contracting
sign of (1.2).
-/

open Bundle Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Round

variable {n : ℕ} {c T : ℝ}

theorem dot_pos (x : ℝ × E n) (hx : x ≠ 0) : 0 < dot x x := by
  rw [dot, real_inner_self_eq_norm_sq]
  by_cases h : x.1 = 0
  · have hh : x.2 ≠ 0 := fun he => hx (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hh))
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (sq_nonneg _)

/-- The Euclidean scalar product on the space containing the ambient sphere. -/
def ambient (n : ℕ) : FlatForm (ℝ × E n) where
  B :=
    let p := ContinuousLinearMap.fst ℝ ℝ (E n)
    let q := ContinuousLinearMap.snd ℝ ℝ (E n)
    let a : E n →L[ℝ] E n →L[ℝ] ℝ := innerSL ℝ
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp p p + a.bilinearComp q q
  symm x y := by
    change dot x y = dot y x
    rw [dot,dot,mul_comm,real_inner_comm]
  nondeg x h := by
    by_contra hx
    exact (dot_pos x hx).ne' (h x)

theorem ambient_apply (n : ℕ) (x y : ℝ × E n) : (ambient n).B x y = dot x y := rfl

theorem ambient_pos (n : ℕ) (x : ℝ × E n) (hx : x ≠ 0) : 0 < (ambient n).B x x := dot_pos x hx

local instance rank : Fact (Module.finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩

local notation "I" => 𝓡 n
local notation "J" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

private theorem label_smooth : ContMDiff I 𝓘(ℝ,E n) ∞ ((↑) : Label n → E n) :=
  contMDiff_coe_sphere

/-- Identify a vector on the smooth sphere with a vector in its tangent plane. -/
def labelTangent (y : Label n) (v : TangentSpace I y) : plane y :=
  ⟨mvfderiv I ((↑) : Label n → E n) y v, by
    rw [plane,← range_mvfderiv_subtypeVal (n := n) y]
    exact ⟨v,rfl⟩⟩

theorem labelTangent_ne (y : Label n) {v : TangentSpace I y} (hv : v ≠ 0) :
    labelTangent y v ≠ 0 := by
  intro he
  apply hv
  apply injective_mvfderiv_subtypeVal_sphere (n := n) y
  rw [map_zero]
  exact congrArg Subtype.val he

private theorem restriction_sm {U : ℝ → E n → ℝ × E n} {q : Label n × ℝ}
    (hu : ContDiffAt ℝ ∞ (fun z : ℝ × E n => U z.1 z.2) (q.2,q.1.val)) :
    ContMDiffAt J 𝓘(ℝ, ℝ × E n) ∞ (fun p : Label n × ℝ => U p.2 p.1) q :=
  hu.contMDiffAt.comp q (contMDiffAt_snd.prodMk_space
    ((label_smooth q.1).comp q contMDiffAt_fst))

private theorem restriction_space {U : ℝ → E n → ℝ × E n} {q : Label n × ℝ}
    (hu : ContDiffAt ℝ ∞ (fun z : ℝ × E n => U z.1 z.2) (q.2,q.1.val))
    (v : TangentSpace I q.1) :
    mvfderiv J (fun p : Label n × ℝ => U p.2 p.1) q (v,(0:ℝ)) =
      fderiv ℝ (U q.2) q.1 (labelTangent q.1 v) := by
  have hd : DifferentiableAt ℝ (U q.2) (q.1 : E n) :=
    (hu.comp (q.1 : E n) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have he := (restriction_sm (U := U) (q := q) hu).mdifferentiableAt (by simp)
  refine (he.mvfderiv_prod_eq_apply_of_snd_eq_zero (v := (v,(0:ℝ))) rfl).trans ?_
  exact mvfderiv_comp_apply_of_differentiableAt hd
    ((label_smooth q.1).mdifferentiableAt (by simp)) v

namespace Flow

variable (R : Flow n c) (hn : 1 ≤ n) (hc : 0 < c) (hT : 0 < T) (hr : ∀ t < T, R.Regular t)

private theorem f_smooth {t : ℝ} (ht : R.Regular t) : ContDiffAt ℝ ∞ R.f t := by
  have ha : ContDiffAt ℝ ∞ R.a t := by unfold a; fun_prop
  have hb : ContDiffAt ℝ ∞ R.b t :=
    (contDiffAt_const.sub (ha.pow 2)).sqrt (R.radicand_pos ht).ne'
  exact contDiffAt_const.mul (contDiffAt_const.mul (ha.div hb (R.b_pos ht).ne'))

/-- A latitude of the unit sphere with speed $cH$. -/
def motion (hn : 1 ≤ n) (hc : 0 < c) (hT : 0 < T) (hr : ∀ t < T, R.Regular t) :
    QuadricMotion I (Label n) (ambient n) where
  T := T
  hT := hT
  dim := by simp [E, Module.finrank_prod]; omega
  σ := 1
  τ := 1
  hσ := one_pow _
  hτ := one_pow _
  X q := R.X q.2 q.1
  Z q := R.ν q.2 q.1
  f _ t := R.f t
  hX q hq := restriction_sm (U := R.X) (q := q) (R.smooth (hr _ hq.2) q.1).1
  hZ q hq := restriction_sm (U := R.ν) (q := q) (R.smooth (hr _ hq.2) q.1).2
  hf q hq := (R.f_smooth (hr _ hq.2)).contMDiffAt.comp q contMDiffAt_snd
  nonzero _ t ht := (R.f_pos hn hc (hr t ht.2)).ne'
  position q hq := (R.orthonormal (hr _ hq.2) q.1).1
  unit q hq := (R.orthonormal (hr _ hq.2) q.1).2.1
  orthogonal q hq := ((ambient n).symm _ _).trans (R.orthonormal (hr _ hq.2) q.1).2.2
  normal q hq v := by
    rw [(ambient n).symm,restriction_space (U := R.X) (q := q) (R.smooth (hr _ hq.2) q.1).1]
    exact (R.tangent q.2 q.1 (labelTangent q.1 v)).2
  spacelike q hq v hv := by
    rw [restriction_space (U := R.X) (q := q) (R.smooth (hr _ hq.2) q.1).1]
    apply ambient_pos
    exact (map_ne_zero_iff _ (R.immersion (hr _ hq.2) q.1)).mpr
      (fun he => labelTangent_ne _ hv (Subtype.ext he))
  convex q hq v hv := by
    rw [restriction_space (U := R.X) (q := q) (R.smooth (hr _ hq.2) q.1).1,
      restriction_space (U := R.ν) (q := q) (R.smooth (hr _ hq.2) q.1).2]
    exact R.strict_convexity (hr _ hq.2) q.1 _ (labelTangent_ne _ hv)

theorem motion_shape {q : Label n × ℝ} (hq : q.2 ∈ Ioo 0 T) (v : TangentSpace I q.1) :
    (R.motion hn hc hT hr).dZ q v = R.κ q.2 • (R.motion hn hc hT hr).dX q v := by
  change mvfderiv J (fun p : Label n × ℝ => R.ν p.2 p.1) q (v,(0:ℝ)) =
    R.κ q.2 • mvfderiv J (fun p : Label n × ℝ => R.X p.2 p.1) q (v,(0:ℝ))
  have hs := R.smooth (hr _ hq.2) q.1
  rw [restriction_space (U := R.X) (q := q) hs.1,
    restriction_space (U := R.ν) (q := q) hs.2,
    R.weingarten (hr _ hq.2)]
  exact map_smul (fderiv ℝ (R.X q.2) q.1) (R.κ q.2) (labelTangent q.1 v : E n)

theorem motion_velocity {q : Label n × ℝ} (hq : q.2 ∈ Ioo 0 T) :
    mvfderiv J (R.motion hn hc hT hr).X q (dtField I q) =
      (-(R.motion hn hc hT hr).f q.1 q.2) • (R.motion hn hc hT hr).Z q := by
  let D := R.motion hn hc hT hr
  have he := (D.hX q hq).mdifferentiableAt (by simp)
  refine (he.mvfderiv_prod_eq_apply_of_fst_eq_zero (v := dtField I q) rfl).trans ?_
  change mvfderiv 𝓘(ℝ) (fun s => R.X s q.1) q.2 (1:ℝ) =
    (-R.f q.2) • R.ν q.2 q.1
  exact (mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (fun s => R.X s q.1) q.2 (1:ℝ)).trans
    (R.velocity (hr _ hq.2) q.1).deriv

end Flow
end HarnackFlows.Round
