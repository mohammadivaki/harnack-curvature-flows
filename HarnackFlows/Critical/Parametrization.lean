import HarnackFlows.Critical.UnitSphere

/-!
# An embedding in Gauss map coordinates

For a fixed unit vector `v`, the support function is `s(t, z(v)²)`.
The embedding has normal `v` independently of time.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Critical

namespace Ellipsoid

open Profile

local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

open FiberBundle

def R (t d : ℝ) : ℝ := r t (d^2)

def L (t : ℝ) (v : S) : V := (v : V) + z v • (β t • axis)

def X (p : S × ℝ) : V := R p.2 (z p.1) • L p.2 p.1

theorem R_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => R p.1 p.2) := by
  have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a p.1) := a_smooth.comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => β p.1) := β_smooth.comp contDiff_fst
  have hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 (p.2^2)) := by unfold q; fun_prop
  have hs := (ha.mul hq).sqrt (fun p => (mul_pos (a_pos p.1) (q_pos p.1 (sq_nonneg p.2))).ne')
  exact ha.div hs (fun p => (s_pos p.1 (sq_nonneg p.2)).ne')

theorem R_deriv (t d : ℝ) :
    HasDerivAt (R t) (-(R t d * d * (β t / q t (d^2)))) d := by
  have hs := s_pos t (sq_nonneg d)
  have hq := q_pos t (sq_nonneg d)
  have ha := a_pos t
  have h : HasDerivAt (fun D => a t * q t (D^2)) (a t*(β t*(2*d))) d := by
    convert (((((hasDerivAt_id' d).pow 2).const_mul (β t)).const_add 1).const_mul (a t)) using 1 <;> try rfl
    ring
  have h' := (hasDerivAt_const d (a t)).div ((h.sqrt (mul_pos ha hq).ne')) hs.ne'
  convert h' using 1 <;> try rfl
  change -(R t d * d * (β t / q t (d^2))) =
    (0 * s t (d^2) - a t * (_ / (2 * s t (d^2)))) / s t (d^2)^2
  rw [R, r, s_sq t (sq_nonneg d)]
  field_simp
  ring

theorem z_sm : ContMDiff I 𝓘(ℝ) ∞ z :=
  (innerSL ℝ axis).contDiff.contMDiff.comp coe_smooth

theorem L_sm : ContMDiff J 𝓘(ℝ,V) ∞ (fun p : S × ℝ => L p.2 p.1) :=
  (coe_smooth.comp contMDiff_fst).add
    ((z_sm.comp contMDiff_fst).smul ((β_smooth.contMDiff.comp contMDiff_snd).smul contMDiff_const))

theorem X_sm : ContMDiff J 𝓘(ℝ,V) ∞ X :=
  (R_smooth.contMDiff.comp (contMDiff_snd.prodMk_space (z_sm.comp contMDiff_fst))).smul L_sm

def normal (p : S × ℝ) : TangentSpace 𝓘(ℝ,V) (X p) := (p.1 : V)

theorem normal_sm : ContMDiff J 𝓘(ℝ,V).tangent ∞
    (fun p => TotalSpace.mk' V (X p) (normal p)) := by
  intro p
  apply (contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ,V)) (E := TangentSpace 𝓘(ℝ,V))).mpr
  refine ⟨X_sm p, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact (coe_smooth.comp contMDiff_fst) p

theorem z_deriv (v : S) (w : TangentSpace I v) :
    mvfderiv I z v w = ⟪axis, incl v w⟫ :=
  (innerSL ℝ axis).mvfderiv_comp_apply ((coe_smooth v).mdifferentiableAt (by simp)) w

theorem radius_deriv (t : ℝ) (v : S) (w : TangentSpace I v) :
    mvfderiv I (R t ∘ z) v w =
      ⟪axis, incl v w⟫ * (-(r t (y v) * z v * (β t / q t (y v)))) := by
  have hd := R_deriv t (z v)
  rw [mvfderiv_comp_apply_of_differentiableAt hd.differentiableAt
    ((z_sm v).mdifferentiableAt (by simp)), hd.hasFDerivAt.fderiv, z_deriv]
  rfl

theorem L_deriv (t : ℝ) (v : S) (w : TangentSpace I v) :
    mvfderiv I (L t) v w = incl v w + ⟪axis, incl v w⟫ • (β t • axis) := by
  have h₁ := (coe_smooth v).mdifferentiableAt (by simp)
  have h₂ := (z_sm v).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt I 𝓘(ℝ,V) (fun _ : S => β t • axis) v := mdifferentiableAt_const
  change mvfderiv I (((↑) : S → V) + z • (fun _ : S => β t • axis)) v w = _
  rw [mvfderiv_add h₁ (h₂.smul h₃), mvfderiv_smul h₂ h₃, mvfderiv_const]
  rw [smul_zero, zero_add]
  change incl v w + (mvfderiv I z v w) • (β t • axis) = _
  rw [z_deriv]

theorem radius_calc (t : ℝ) (v : S) (u : V) :
    r t (y v) • (u + ⟪axis, u⟫ • (β t • axis)) +
      (⟪axis, u⟫ * (-(r t (y v) * z v * (β t / q t (y v))))) • L t v = radii t v u := by
  have he : β t = β t / q t (y v) + (z v)^2 * (β t / q t (y v)) * β t := by
    have := q_pos t (bounds v).1
    field_simp
    unfold q y
    ring
  nth_rw 1 [he]
  unfold L radii A
  module

theorem X_slice (t : ℝ) (v : S) (w : TangentSpace I v) :
    mvfderiv I (fun b => X (b,t)) v w = radii t v (incl v w) := by
  have hz := (z_sm v).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I 𝓘(ℝ,V) (fun _ : S => β t • axis) v := mdifferentiableAt_const
  have hl : MDifferentiableAt I 𝓘(ℝ,V) (L t) v :=
    ((coe_smooth v).mdifferentiableAt (by simp)).add (hz.smul hc)
  have hr := (R_deriv t (z v)).differentiableAt.mdifferentiableAt.comp v hz
  change mvfderiv I ((R t ∘ z) • L t) v w = _
  rw [mvfderiv_smul hr hl]
  change r t (y v) • mvfderiv I (L t) v w + mvfderiv I (R t ∘ z) v w • L t v = _
  rw [radius_deriv, L_deriv]
  exact radius_calc t v (incl v w)

theorem X_space (p : S × ℝ) (w : TangentSpace I p.1) :
    mfderiv J 𝓘(ℝ,V) X p (w,(0:ℝ)) = radii p.2 p.1 (incl p.1 w) := by
  change mvfderiv J X p (w,(0:ℝ)) = _
  refine (((X_sm p).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
    (v := (w,(0:ℝ))) rfl).trans ?_
  exact X_slice _ _ _

theorem normal_space (p : S × ℝ) (w : TangentSpace I p.1) :
    (FlatForm.euclidean V).metric.leviCivitaConnection.alongMap J X normal p (w,(0:ℝ)) =
    incl p.1 w := by
  refine ((FlatForm.euclidean V).along ((normal_sm p).mdifferentiableAt (by simp))
    (w,(0:ℝ))).trans ?_
  change mvfderiv J (fun q : S × ℝ => (q.1 : V)) p (w,(0:ℝ)) = _
  have h : ContMDiff J 𝓘(ℝ,V) ∞ (fun q : S × ℝ => (q.1 : V)) := coe_smooth.comp contMDiff_fst
  exact ((h p).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
    (v := (w,(0:ℝ))) rfl

theorem normal_time (p : S × ℝ) :
    (FlatForm.euclidean V).metric.leviCivitaConnection.alongMap J X normal p (dtField I p) = 0 := by
  refine ((FlatForm.euclidean V).along ((normal_sm p).mdifferentiableAt (by simp))
    (dtField I p)).trans ?_
  have h : ContMDiff J 𝓘(ℝ,V) ∞ (fun q : S × ℝ => (q.1 : V)) := coe_smooth.comp contMDiff_fst
  refine (((h p).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_fst_eq_zero
    (v := dtField I p) rfl).trans ?_
  change mvfderiv 𝓘(ℝ) (fun _ : ℝ => (p.1 : V)) p.2 1 = (0 : V)
  rw [mvfderiv_const]
  rfl

theorem support (v : S) (t : ℝ) : ⟪(v : V),X (v,t)⟫ = s t (y v) := by
  change ⟪(v : V),r t (y v) • L t v⟫ = _
  rw [L,real_inner_smul_right,inner_add_right,unit,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm (x := axis),← r_mul t (bounds v).1]
  unfold q y z
  ring

theorem velocity (v : S) (t : ℝ) :
    -⟪mvfderiv J X (v,t) (dtField I (v,t)),(v : V)⟫ = f t (y v) := by
  rw [real_inner_comm]
  let B := innerSL ℝ (v : V)
  have he : (fun d => (B ∘ X) (v,d)) = fun d => s d (y v) := funext (support v)
  have hd := (X_sm (v,t)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt J 𝓘(ℝ) (B ∘ X) (v,t) :=
    B.differentiableAt.mdifferentiableAt.comp _ hd
  change -B (mvfderiv J X (v,t) (dtField I (v,t))) = _
  rw [← B.mvfderiv_comp_apply hd, mvfderiv_prod_dtField I hc, he, (s_deriv t (bounds v).1).deriv]
  rfl

theorem axial (v : S) (t : ℝ) : ⟪axis, X (v,t)⟫ = r t (y v)*z v*(1+β t) := by
  change ⟪axis,r t (y v) • L t v⟫ = _
  rw [L,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm]
  unfold z
  ring

theorem X_expand (v : S) (t : ℝ) :
    X (v,t) = r t (y v) • (v : V) + (r t (y v)*z v) • (β t • axis) := by
  rw [X, L, smul_add, smul_smul]
  rfl

theorem X_injective (t : ℝ) : Injective (fun v => X (v,t)) := by
  intro v w he
  have haz : r t (y v) * z v = r t (y w) * z w := by
    have ha := congrArg (inner ℝ axis) he
    change ⟪axis,X (v,t)⟫ = ⟪axis,X (w,t)⟫ at ha
    rw [axial,axial] at ha
    exact mul_right_cancel₀ (by have := β_pos t; positivity : 1 + β t ≠ 0) ha
  change X (v,t) = X (w,t) at he
  rw [X_expand,X_expand,haz] at he
  have h := add_right_cancel he
  have hr := congrArg norm h
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (r_pos t (bounds _).1),normal_norm,mul_one] at hr
  rw [hr] at h
  exact Subtype.ext (smul_right_injective V (r_pos t (bounds w).1).ne' h)

theorem embedding (t : ℝ) : IsEmbedding (fun v => X (v,t)) :=
  ((X_sm.continuous.comp (continuous_id.prodMk (continuous_const (y := t)))).isClosedEmbedding
    (X_injective t)).isEmbedding

end Ellipsoid

end HarnackFlows.Critical
