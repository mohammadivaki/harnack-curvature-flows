import HarnackFlows.Harnack.MainTheorems
import HarnackFlows.Geometry.UnitWeight

/-!
# Parallel normal weights and the contraction in footnote 8

For a weight invariant under parallel translation, the differential is vertical.
The curvature commutator gives `Rm(ẋ, dx v, ν, Z) = 0` for the vertical gradient
`Z`. The order of the slots matters. We compute the difference between this
identity and the contraction in the speed equation.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

namespace NormalStaticFlow
variable (fl : NormalStaticFlow I M gN) (A : ParallelWeight gN)

/-- Restriction of the ambient weight to the normal map at time `t`. -/
def normalWeight (t : ℝ) (y : M) := A.value ⟨fl.x (y,t), fl.ν (y,t)⟩

/-- Vertical gradient evaluated at the moving normal. -/
def verticalGrad (p : M × ℝ) : TangentSpace IN (fl.x p) := A.grad ⟨fl.x p, fl.ν p⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private lemma normal_nonnull {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    gN (fl.x p) (fl.ν p) (fl.ν p) ≠ 0 := by
  rw [fl.hν_unit p hp]
  exact fun h => by have hσ := fl.hσ; rw [h] at hσ; norm_num at hσ

omit [BoundarylessManifold I M] [T2Space N] in
private lemma Dt_normal_fiber (y : M) {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    gN.leviCivitaConnection.alongMap 𝓘(ℝ) (fun s => fl.x (y,s))
      (fun s => fl.ν (y,s)) t 1 = 0 :=
  (fl.Dt_eq_alongMap_fiber (S := fl.ν) (p := (y,t))
    (fl.hν_sm.mdifferentiable (by simp) _)).symm.trans (fl.lemma_3_2_eq_3_5 ht)

omit [BoundarylessManifold I M] in
/-- Equation (3.5) gives time independence in the parametrization (1.1). -/
theorem normalWeight_time_eq {t s : ℝ} (ht : t ∈ Ioo 0 fl.T) (hs : s ∈ Ioo 0 fl.T) :
    fl.normalWeight A t = fl.normalWeight A s := by
  funext y
  have hd : ∀ r ∈ Ioo 0 fl.T, HasDerivAt (fun a => fl.normalWeight A a y) 0 r := by
    intro r hr
    have H := A.differential (fun a => fl.x (y,a)) (fun a => fl.ν (y,a)) r
      ((fl.hν_sm.comp (contMDiff_const.prodMk contMDiff_id)) r)
      (fl.normal_nonnull (p := (y,r)) hr)
    rw [fl.Dt_normal_fiber y hr, map_zero, FunLike.coe_zero, Pi.zero_apply] at H
    exact H
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun a => fl.normalWeight A a y)
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) ht hs

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem normalWeight_smooth {t : ℝ} (ht : t ∈ Ioo 0 fl.T) :
    ContMDiff I 𝓘(ℝ) ∞ (fl.normalWeight A t) := by
  intro y
  exact (A.smooth ⟨fl.x (y,t), fl.ν (y,t)⟩ (fl.normal_nonnull (p := (y,t)) ht)).comp y
    ((fl.hν_sm.comp (contMDiff_id.prodMk contMDiff_const)) y)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma verticalGrad_sm {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (fl.verticalGrad A q)) p :=
  (A.grad_smooth ⟨fl.x p, fl.ν p⟩ (fl.normal_nonnull hp)).comp p (fl.hν_sm p)

omit [BoundarylessManifold I M] in
theorem Dt_verticalGrad {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    fl.Dt (fl.verticalGrad A) p = 0 := by
  rw [fl.Dt_eq_alongMap_fiber ((fl.verticalGrad_sm A hp).mdifferentiableAt (by simp))]
  exact A.grad_parallel (fun s => fl.x (p.1,s)) (fun s => fl.ν (p.1,s)) p.2
    ((fl.hν_sm.comp (contMDiff_const.prodMk contMDiff_id)) p.2)
    (fl.normal_nonnull hp) ((isOpen_Ioo.eventually_mem hp).mono fun _ ht => fl.Dt_normal_fiber p.1 ht)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Spatial differential of the restriction of a parallel normal weight. -/
theorem normalWeight_deriv {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) (v : TangentSpace I p.1) :
    mvfderiv I (fl.normalWeight A p.2) p.1 v =
      gN (fl.x p) (fl.Dx fl.ν p v) (fl.verticalGrad A p) := by
  obtain ⟨γ, hγ0, hγ, hvel⟩ :=
    TauCeti.Manifold.exists_contMDiff_curveVelocity_eq (I := I) (n := ∞) p.1
      BoundarylessManifold.isInteriorPoint v 0
  let f := fun y : M => fl.x (y, p.2)
  let S := fun y : M => fl.ν (y, p.2)
  have hS : ContMDiff I IN.tangent ∞ (fun y => TotalSpace.mk' EN (f y) (S y)) :=
    fl.hν_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hf : ContMDiff I IN ∞ f := fl.hx_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hsc := mdifferentiableAt_sectionCoord f S (hS.mdifferentiable (by simp) (γ 0))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (f (γ 0)))
  have hcomp := gN.leviCivitaConnection.alongMap_comp f S
    (hγ.mdifferentiable (by simp) 0) (hf.mdifferentiable (by simp) (γ 0)) hsc
  have h := A.differential (f ∘ γ) (fun r => S (γ r)) 0 ((hS.comp hγ) 0)
    (fl.normal_nonnull (p := (γ 0,p.2)) hp)
  have h' := TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ) (g := fl.normalWeight A p.2)
    ((fl.normalWeight_smooth A hp).mdifferentiable (by simp) (γ 0))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ.mdifferentiable (by simp) 0))
  have heq := h'.unique h
  rw [hcomp, ContinuousLinearMap.comp_apply,
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ.mdifferentiable (by simp) 0)).mfderiv] at heq
  change mvfderiv I (fl.normalWeight A p.2) (γ 0) (curveVelocity I γ 0) =
    gN (f (γ 0)) (gN.leviCivitaConnection.alongMap I f S (γ 0) ((1 : ℝ) • curveVelocity I γ 0))
      (fl.verticalGrad A (γ 0,p.2)) at heq
  rw [one_smul, hvel, hγ0] at heq
  rw [fl.Dx_eq_alongMap_slice (fl.hν_sm.mdifferentiable (by simp) p)]
  exact heq

/-- After applying the inverse Weingarten operator, the spatial gradient
is the tangential projection of the vertical gradient. -/
theorem normalWeight_WInv_grad {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    fl.WInv hp (fl.gSharp hp (mvfderiv I (fl.normalWeight A p.2) p.1)) =
      fl.tanProj p (fl.verticalGrad A p) := by
  have heq : fl.gSharp hp (mvfderiv I (fl.normalWeight A p.2) p.1) =
      fl.W p (fl.tanProj p (fl.verticalGrad A p)) := by
    apply fl.g_eq_of_eq_all hp
    intro w
    rw [fl.g_gSharp hp, fl.g_W_symm hp, fl.g_tanProj_eq hp, fl.normalWeight_deriv A hp,
      fl.weingarten_formula hp, gN.apply_comm]
  rw [heq, fl.WInv_W hp]

/-- Commuting the covariant derivatives of the normal in space and time
and differentiating the spatial differential of the weight. -/
theorem Rm_xdot_dx_normal_verticalGrad {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    (v : TangentSpace I p.1) :
    nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p v) (fl.ν p) (fl.verticalGrad A p) = 0 := by
  let := nondegLCContMDiff gN
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  have hDX := (fl.contMDiffAt_Dx_lift (fl.hν_sm p) (hX p.1)).mdifferentiableAt (by simp)
  have hZ := (fl.verticalGrad_sm A hp).mdifferentiableAt (by simp)
  have hprod := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    hDX hZ (dtField I p)
  rw [mvfderiv_prod_dtField I
    (nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      hDX hZ)] at hprod
  have hev : (fun s => gN (fl.x (p.1,s)) (fl.Dx fl.ν (p.1,s) (X p.1))
      (fl.verticalGrad A (p.1,s))) =ᶠ[𝓝 p.2] fun _ =>
        mvfderiv I (fl.normalWeight A p.2) p.1 (X p.1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with s hs
    rw [← fl.normalWeight_deriv A (p := (p.1,s)) hs, fl.normalWeight_time_eq A hs hp]
  change deriv (fun s => gN (fl.x (p.1,s)) (fl.Dx fl.ν (p.1,s) (X p.1))
      (fl.verticalGrad A (p.1,s))) p.2 =
    gN (fl.x p) (fl.Dt (fun q => fl.Dx fl.ν q (X q.1)) p) (fl.verticalGrad A p) +
    gN (fl.x p) (fl.Dx fl.ν p (X p.1)) (fl.Dt (fl.verticalGrad A) p) at hprod
  have hcomm := fl.Dt_Dx_sub_Dx_Dt (fl.hν_sm p) hX
  have hDxDt : fl.Dx (fun q => fl.Dt fl.ν q) p (X p.1) = 0 := by
    have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Ioo 0 fl.T :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
    have he : (fun q => fl.Dt fl.ν q) =ᶠ[𝓝 p] fun q => (0 : TangentSpace IN (fl.x q)) :=
      hmem.mono fun _ hq => fl.lemma_3_2_eq_3_5 hq
    unfold Dx
    rw [gN.leviCivitaConnection.alongMap_congr fl.x _ he,
      gN.leviCivitaConnection.alongMap_fun_zero (f := fl.x) (x := p)]
    rfl
  rw [hDxDt, sub_zero] at hcomm
  rw [hev.deriv_eq, deriv_const, fl.Dt_verticalGrad A hp, map_zero, add_zero,
      hcomm, hxX] at hprod
  exact hprod.symm

/-- The curvature commutator is unchanged if the vertical gradient is
replaced by its tangential projection. -/
theorem Rm_xdot_dx_normal_grad {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    (v : TangentSpace I p.1) :
    nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p v) (fl.ν p)
      (fl.dx p (fl.WInv hp (fl.gSharp hp (mvfderiv I (fl.normalWeight A p.2) p.1)))) = 0 := by
  rw [fl.normalWeight_WInv_grad A hp]
  have h := fl.Rm_xdot_dx_normal_verticalGrad A hp v
  have hd : fl.verticalGrad A p = fl.dx p (fl.tanProj p (fl.verticalGrad A p)) +
      (fl.σ * gN (fl.x p) (fl.verticalGrad A p) (fl.ν p)) • fl.ν p :=
    fl.htanProj_decomp p hp _
  have h0 := nondegRm_self_last gN (fl.x p) (fl.xdot p) (fl.dx p v) (fl.ν p)
  rw [hd] at h
  unfold nondegRm at h h0
  rw [map_add, map_smul, h0, smul_zero, add_zero] at h
  exact h

private theorem Rm_residual {x : N} (ν X V Z : TangentSpace IN x) (c : ℝ)
    (hX : X = c • ν - V) (h : nondegRm gN x X V ν Z = 0) :
    nondegRm gN x X Z ν X = nondegRm gN x V Z ν V := by
  have h4 (u v w : TangentSpace IN x) :
      nondegRm gN x u v w X = c * nondegRm gN x u v w ν - nondegRm gN x u v w V := by
    conv_lhs => rw [hX]
    unfold nondegRm
    rw [map_sub, map_smul, smul_eq_mul]
  have h1 (v w z : TangentSpace IN x) :
      nondegRm gN x X v w z = c * nondegRm gN x ν v w z - nondegRm gN x V v w z := by
    rw [nondegRm_pair_symm, nondegRm_skew_last, h4,
      nondegRm_skew_last gN x w z v ν, nondegRm_skew_last gN x w z v V,
      nondegRm_pair_symm gN x w z ν v, nondegRm_pair_symm gN x w z V v]
    ring
  rw [h1, nondegRm_self_first, sub_zero, nondegRm_pair_symm] at h
  rw [h4, nondegRm_self_last, mul_zero, h1, h]
  ring

/-- Exact remaining curvature term in the contraction from footnote 8. -/
theorem Rm_grad_normalWeight_eq {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    let Z := fl.dx p (fl.WInv hp (fl.gSharp hp (mvfderiv I (fl.normalWeight A p.2) p.1)))
    let V := fl.dx p (fl.V_field p.1 p.2)
    nondegRm gN (fl.x p) (fl.xdot p) Z (fl.ν p) (fl.xdot p) =
      nondegRm gN (fl.x p) V Z (fl.ν p) V :=
  Rm_residual (fl.ν p) (fl.xdot p) (fl.dx p (fl.V_field p.1 p.2)) _
    (-fl.σ * fl.f p.1 p.2) (fl.hflow p hp) (fl.Rm_xdot_dx_normal_grad A hp _)

/-- The weight hypothesis follows wherever the Codazzi equation has no ambient
curvature term. The reference time `s` is arbitrary by (3.5). -/
theorem Rm_grad_normalWeight_zero {s : ℝ} (hs : s ∈ Ioo 0 fl.T)
    {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T)
    (hC : ∀ u v w, nondegRm gN (fl.x p) (fl.dx p u) (fl.dx p v) (fl.ν p) (fl.dx p w) = 0) :
    nondegRm gN (fl.x p) (fl.xdot p)
      (fl.dx p (fl.WInv hp (fl.gSharp hp (mvfderiv I (fl.normalWeight A s) p.1))))
      (fl.ν p) (fl.xdot p) = 0 := by
  rw [fl.normalWeight_time_eq A hs hp, fl.Rm_grad_normalWeight_eq A hp]
  exact hC _ _ _

/-- The `hRm_grad_weight` field for a parallel weight and `φ ≡ 1` in any
spaceform, including either sign of the squared length of the normal. -/
theorem hRm_grad_weight_spaceform {K : ℝ} (hc : HasConstSectCurv gN K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T) {φ : ℝ → ℝ} (hφ : φ = fun _ => 1)
    (a : M × ℝ → ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 fl.T) :
    nondegRm gN (fl.x p) (fl.xdot p)
      (fl.dx p (fl.WInv hp (fl.gSharp hp (mvfderiv I
        (fun y => φ (a (y,p.2)) * fl.normalWeight A s y) p.1))))
      (fl.ν p) (fl.xdot p) = 0 := by
  simp only [hφ, one_mul]
  apply fl.Rm_grad_normalWeight_zero A hs hp
  intro u v w
  rw [hc, gN.apply_comm (fl.x p) (fl.dx p v) (fl.ν p),
    gN.apply_comm (fl.x p) (fl.dx p u) (fl.ν p), fl.gN_ν_dx hp, fl.gN_ν_dx hp]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- In a flat ambient space both factors may depend on the spatial variable. -/
theorem hRm_grad_weight_flat (hflat : IsFlatMetric gN) (φ : ℝ → ℝ)
    (a : M × ℝ → ℝ) (ψ : M → ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 fl.T) :
    nondegRm gN (fl.x p) (fl.xdot p)
      (fl.dx p (fl.WInv hp (fl.gSharp hp (mvfderiv I
        (fun y => φ (a (y,p.2)) * ψ y) p.1))))
      (fl.ν p) (fl.xdot p) = 0 :=
  hflat _ _ _ _ _

omit [BoundarylessManifold I M] in
/-- For spatially constant weights the ambient curvature is arbitrary. -/
theorem hRm_grad_weight_const {φ : ℝ → ℝ} (hφ : φ = fun _ => 1)
    (a : M × ℝ → ℝ) (c : ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 fl.T) :
    nondegRm gN (fl.x p) (fl.xdot p)
      (fl.dx p (fl.WInv hp (fl.gSharp hp (mvfderiv I
        (fun y => φ (a (y,p.2)) * c) p.1))))
      (fl.ν p) (fl.xdot p) = 0 := by
  simp only [hφ, one_mul, mvfderiv_const]
  have hz : fl.WInv hp (fl.gSharp hp 0) = 0 := by
    apply fl.g_eq_of_eq_all hp
    intro w
    rw [fl.g_WInv_symm hp, fl.g_gSharp hp, map_zero]
    rfl
  rw [hz, fl.dx_zero, nondegRm_pair_symm]
  unfold nondegRm
  rw [map_zero]

end NormalStaticFlow

namespace ProductCurvature

/-! A pointwise check on the product of two unit two-spheres. The function
`2 + |v₁|² / 2` is invariant under the orthogonal group of each factor. Its
vertical gradient is the projection onto the first factor. -/

def dot₁ (u v : Fin 4 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1
def dot₂ (u v : Fin 4 → ℝ) : ℝ := u 2 * v 2 + u 3 * v 3
def dot (u v : Fin 4 → ℝ) : ℝ := dot₁ u v + dot₂ u v
def weight (u : Fin 4 → ℝ) : ℝ := 2 + dot₁ u u / 2
def grad (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![u 0, u 1, 0, 0]
def rm (u v w z : Fin 4 → ℝ) : ℝ :=
  (dot₁ v w * dot₁ u z - dot₁ u w * dot₁ v z) +
  (dot₂ v w * dot₂ u z - dot₂ u w * dot₂ v z)

theorem weight_pos (u : Fin 4 → ℝ) : 0 < weight u := by
  unfold weight dot₁
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

theorem weight_invariant {T : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (h : ∀ u v, dot₁ (T u) (T v) = dot₁ u v) (u : Fin 4 → ℝ) :
    weight (T u) = weight u := by
  unfold weight
  rw [h]

theorem weight_deriv (u v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => weight (u + t • v)) (dot v (grad u)) 0 := by
  have hd (i : Fin 4) := ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (u i)
  have h := ((((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1))).div_const 2).const_add 2
  simp [weight, dot, dot₁, dot₂, grad] at h ⊢
  convert h using 1
  ring

/-- The parallel-weight curvature identity can hold for every pair of
vectors while the speed contraction is strictly positive. This calculation
concerns the tangent space at a point and makes no existence assertion about
flows. -/
theorem different_contractions (f : ℝ) :
    let ν : Fin 4 → ℝ := ![3/5, 0, 4/5, 0]
    let V : Fin 4 → ℝ := ![0, 1, 0, 0]
    let X := (-f) • ν - V
    let Z := grad ν - dot (grad ν) ν • ν
    dot ν ν = 1 ∧ dot ν V = 0 ∧ dot ν Z = 0 ∧
      (∀ a b, rm a b ν Z = 0) ∧ rm X Z ν X = 144/625 := by
  refine ⟨?_, ?_, ?_, fun a b => ?_, ?_⟩ <;> simp [dot, dot₁, dot₂, grad, rm] <;> ring

end ProductCurvature
end HarnackFlows
