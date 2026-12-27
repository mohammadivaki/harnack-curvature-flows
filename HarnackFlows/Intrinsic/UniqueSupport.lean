import HarnackFlows.Intrinsic.UniqueShape

/-!
# Support comparison in the fixed normal parametrization

For two spacelike solutions with the same Gauss map, put
$q=\langle Y-X,\nu\rangle$. Since $dq=\langle Y-X,d\nu\rangle$,
we have $Y-X=-q\nu$ at a critical point. At a positive maximum,
$h_Y+q\langle d\nu,d\nu\rangle\leq h_X$. Thus $K_X\leq K_Y$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

variable {z : M} {t : ℝ}

def position (x : NormalStaticFlow I M b.metric) (t : ℝ) (z : M) := x.x (z,t)

def normal (x : NormalStaticFlow I M b.metric) (t : ℝ) (z : M) : A := x.ν (z,t)

def delta (x y : NormalStaticFlow I M b.metric) (t : ℝ) : M → A :=
  position y t - position x t

def q (x y : NormalStaticFlow I M b.metric) (t : ℝ) (z : M) :=
  b.B (delta x y t z) (normal x t z)

section
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

theorem position_sm (x : NormalStaticFlow I M b.metric) (t : ℝ) :
    ContMDiff I 𝓘(ℝ,A) ∞ (position x t) := x.hx_sm.comp (contMDiff_id.prodMk contMDiff_const)

theorem normal_joint (x : NormalStaticFlow I M b.metric) :
    ContMDiff J 𝓘(ℝ,A) ∞ (fun p => (x.ν p : A)) := by
  intro p
  have h := (contMDiffAt_totalSpace_iff.mp (x.hν_sm p)).2
  simpa only [trivializationAt_model_space_apply] using h

theorem normal_sm (x : NormalStaticFlow I M b.metric) (t : ℝ) :
    ContMDiff I 𝓘(ℝ,A) ∞ (normal x t) := (normal_joint x).comp (contMDiff_id.prodMk contMDiff_const)

theorem delta_sm (x y : NormalStaticFlow I M b.metric) (t : ℝ) :
    ContMDiff I 𝓘(ℝ,A) ∞ (delta x y t) :=
  (position_sm y t).sub (position_sm x t)

theorem q_joint (x y : NormalStaticFlow I M b.metric) :
    ContMDiff J 𝓘(ℝ) ∞ (fun p : M × ℝ => q x y p.2 p.1) :=
  (b.B.contDiff.contMDiff.comp (y.hx_sm.sub x.hx_sm)).clm_apply (normal_joint x)

theorem q_sm (x y : NormalStaticFlow I M b.metric) (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (q x y t) :=
  (q_joint x y).comp (contMDiff_id.prodMk contMDiff_const)

theorem position_deriv (x : NormalStaticFlow I M b.metric) (t : ℝ)
    (v : TangentSpace I z) : mvfderiv I (position x t) z v = (x.dx (z,t) v : A) :=
  ((x.hx_sm (z,t)).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
    (v := (v,(0:ℝ))) rfl |>.symm

theorem normal_deriv (x : NormalStaticFlow I M b.metric) (t : ℝ)
    (v : TangentSpace I z) : mvfderiv I (normal x t) z v = (x.Dx x.ν (z,t) v : A) := by
  have ht := b.along ((x.hν_sm (z,t)).mdifferentiableAt (by simp)) (v,(0:ℝ))
  have hs := ((normal_joint x (z,t)).mdifferentiableAt
    (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero (v := (v,(0:ℝ))) rfl
  exact hs.symm.trans ht.symm

theorem same_Dx (hn : normal x t = normal y t) (v : TangentSpace I z) :
    (x.Dx x.ν (z,t) v : A) = (y.Dx y.ν (z,t) v : A) := by
  rw [← normal_deriv, ← normal_deriv, hn]

theorem delta_deriv (x y : NormalStaticFlow I M b.metric) (t : ℝ)
    (v : TangentSpace I z) :
    mvfderiv I (delta x y t) z v = (show A from y.dx (z,t) v) - (show A from x.dx (z,t) v) := by
  unfold delta
  rw [mvfderiv_sub ((position_sm y t z).mdifferentiableAt (by simp))
    ((position_sm x t z).mdifferentiableAt (by simp))]
  exact congrArg₂ (fun a c : A => a - c) (position_deriv y t v) (position_deriv x t v)

theorem q_deriv (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (hn : normal x t = normal y t) (v : TangentSpace I z) :
    mvfderiv I (q x y t) z v = b.B (delta x y t z) (mvfderiv I (normal x t) z v) := by
  unfold q
  rw [b.deriv_pair ((delta_sm x y t z).mdifferentiableAt (by simp))
    ((normal_sm x t z).mdifferentiableAt (by simp)), delta_deriv, b.symm, map_sub]
  have h₁ : b.B (normal x t z) (x.dx (z,t) v) = 0 := x.hν_orth (z,t) hx v
  have h₂ : b.B (normal x t z) (y.dx (z,t) v) = 0 := by
    rw [hn]
    exact y.hν_orth (z,t) hy v
  rw [h₁,h₂,sub_zero,zero_add]

end

section
omit [T2Space M] [BoundarylessManifold I M]

theorem critical (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (hn : normal x t = normal y t) (hσ : x.σ = -1)
    (hc : mvfderiv I (q x y t) z = 0) :
    delta x y t z = (-q x y t z) • normal x t z := by
  let ξ := delta x y t z
  have hh (w : TangentSpace I z) : b.B ξ (x.dx (z,t) w) = 0 := by
    have he := q_deriv hx hy hn (x.WInv (p := (z,t)) hx w)
    rw [hc,normal_deriv,x.weingarten_formula hx,x.W_WInv hx] at he
    exact he.symm
  have hv : x.tanProj (z,t) ξ = 0 := by
    by_contra hv
    have hp := x.hg_pos t hx z (x.tanProj (z,t) ξ) hv
    have hm := x.g_tanProj_eq (p := (z,t)) hx ξ (x.tanProj (z,t) ξ)
    exact (ne_of_gt hp) (hm.trans (hh _))
  have hd := x.htanProj_decomp (z,t) hx ξ
  rw [hv,hσ,neg_one_mul] at hd
  change (show TangentSpace 𝓘(ℝ,A) (x.x (z,t)) from ξ) = x.dx (z,t) 0 + _ at hd
  rw [x.dx_zero,zero_add] at hd
  exact hd

omit [FiniteDimensional ℝ E]

theorem normal_orthogonal (hx : t ∈ Ioo 0 x.T) (v : TangentSpace I z) :
    b.B (normal x t z) (mvfderiv I (normal x t) z v) = 0 := by
  rw [b.symm, normal_deriv]
  exact x.gN_Dx_nu_nu (p := (z,t)) hx v

theorem normal_spacelike (hx : t ∈ Ioo 0 x.T) (v : TangentSpace I z) :
    0 ≤ b.B (mvfderiv I (normal x t) z v) (mvfderiv I (normal x t) z v) := by
  rw [normal_deriv,x.weingarten_formula hx]
  by_cases hv : x.W (z,t) v = 0
  · rw [hv,x.dx_zero]
    exact (show 0 ≤ b.B 0 0 by simp)
  · have hm := (x.hg_pos t hx z (x.W (z,t) v) hv).le
    rw [x.hgMetric_eq] at hm
    exact hm

theorem derivative_pair (hn : normal x t = normal y t) (v : TangentSpace I z) :
    b.B (mvfderiv I (delta x y t) z v) (mvfderiv I (normal x t) z v) =
      y.h (z,t) v v - x.h (z,t) v v := by
  rw [b.symm,delta_deriv]
  erw [map_sub]
  refine congrArg₂ (fun a c : ℝ => a-c) ?_ ?_
  · rw [normal_deriv, same_Dx hn]
    rfl
  · rw [normal_deriv]
    rfl

end

omit [T2Space M] in
theorem comparison_at_max (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (hn : normal x t = normal y t) (hσ : x.σ = -1)
    (hm : IsLocalMax (q x y t) z) (hp : 0 ≤ q x y t z) (v : TangentSpace I z) :
    y.h (z,t) v v ≤ x.h (z,t) v v := by
  let V := FiberBundle.extend E v
  let U := fun w => mvfderiv I (normal x t) w (V w)
  have he : V z = v := extend_apply_self E v
  have hV := FiberBundle.contMDiffAt_extend (I := I) (F := E) (k := ∞) v
  have hU : MDifferentiableAt I 𝓘(ℝ,A) U z :=
    (((normal_sm x t z).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' E z (V z))
      (m := ∞) (by simp)).comp z hV).mdifferentiableAt (by simp)
  have hq := q_sm x y t z
  have hc := mvfderiv_eq_zero_of_isLocalMax I (hq.mdifferentiableAt (by simp)) hm
  have ha := connHessian_self_nonpos_of_isLocalMax I (x.cov t hx)
    (hq.of_le (by simp)) hm v
  have hf : (fun w => mvfderiv I (q x y t) w (V w)) =
      fun w => b.B (delta x y t w) (U w) := funext fun _ => q_deriv hx hy hn _
  have hg : (fun w => b.B (normal x t w) (U w)) =
      fun _ => (0:ℝ) := funext fun _ => normal_orthogonal hx _
  have hd := b.deriv_pair ((normal_sm x t z).mdifferentiableAt (by simp)) hU v
  have hu : U z = mvfderiv I (normal x t) z v := congrArg _ he
  rw [hg,mvfderiv_const,hu] at hd
  change (0:ℝ) = _ at hd
  rw [connHessian,hc,show (0 : TangentSpace I z →L[ℝ] ℝ) _ = 0 from rfl,sub_zero,
    hf,b.deriv_pair ((delta_sm x y t z).mdifferentiableAt (by simp)) hU,hu,
    derivative_pair hn, critical hx hy hn hσ hc, map_smul,FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] at ha
  have hb : 0 ≤ (-q x y t z) * b.B (normal x t z) (mvfderiv I U z v) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp)
      (by linarith [normal_spacelike hx v])
  exact sub_nonpos.mp (le_trans (le_add_of_nonneg_right hb) ha)

end HarnackFlows.CrossCurvature.Uniqueness
