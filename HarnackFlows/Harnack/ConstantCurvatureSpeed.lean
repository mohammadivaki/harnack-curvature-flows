import HarnackFlows.Harnack.RiemannianComplete
import HarnackFlows.Geometry.FixedNormal

/-!
# The case of unit principal curvatures

If the Weingarten operator is the identity, the curvature factor in the speed
is constant. In (1.1) the normal is parallel along each time line. In (1.2)
it is parallel in the direction $\partial_t-\operatorname{grad}_h f$.
Thus the derivative of the speed in this direction vanishes in either
description, without a compactness assumption.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ} {p : ℝ}

namespace NormalStaticFlow

variable (x : NormalStaticFlow I M gN) (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)
  {F : OperatorCurvatureFn n (posCone n)} {A : ParallelWeight gN}

omit [T2Space M] [T2Space N] in
theorem surface_W {q : M × ℝ} (hq : q.2 ∈ Ioo 0 x.T) (v : TangentSpace I q.1) :
    (x.surface hd).W q v = x.W q v := by
  let D := x.surface hd
  have he : D.Dx D.ν q v = D.dx q (x.W q v) := x.weingarten_formula hq v
  change D.projection q (D.Dx D.ν q v) = x.W q v
  rw [he, D.projection_dx hq]

/-- In (1.1) the speed is independent of time when all principal curvatures are one. -/
theorem u_zero_of_W_id (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A)
    (hw : ∀ y t, t ∈ Ioo 0 x.T → ∀ v, (x.surface hd).W (y,t) v = v)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) : x.u y t = 0 := by
  have he : x.f y =ᶠ[𝓝 t]
      fun _ => realSgn p * (1 * x.normalWeight A t y) * F.Φ (fun _ => 1) ^ p := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    obtain ⟨e, _, _, ho, _⟩ := x.exists_orthonormal_eigenbasis_W h.dimension (p := (y,s)) hs
    rw [x.normalWeight_time_eq A ht hs]
    refine h.equation y s hs e (fun _ => 1) ho (fun i => ?_)
    rw [← x.surface_W hd (q := (y,s)) hs, hw y s hs, one_smul]
  rw [u, he.deriv_eq, deriv_const, zero_div]

/-- Theorem 5.7 in the equality case of the curvature bound. -/
theorem theorem_5_7_of_W_id (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A)
    (hw : ∀ y t, t ∈ Ioo 0 x.T → ∀ v, (x.surface hd).W (y,t) v = v)
    (hp : 0 < p) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ t * x.u y t + p / (p + 1) := by
  rw [x.u_zero_of_W_id hd h hw y t ht, mul_zero, zero_add]
  exact (div_pos hp (add_pos hp one_pos)).le

end NormalStaticFlow

namespace Hypersurface

variable {D : Hypersurface I M gN} {q : M × ℝ} {F : PrincipalSpeed n} {A : UnitWeight gN}

private theorem normal_time_pairing (hq : q.2 ∈ Ioo 0 D.T)
    (hs : D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q) (v : TangentSpace I q.1) :
    gN (D.x q) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x D.ν q (dtField I q))
      (D.dx q v) = D.second q (D.V q.1 q.2) v := by
  obtain ⟨X,hX,hv⟩ := exists_contMDiff_section_eq I E ∞ v
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hc := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((D.hx_sm q hq).of_le (by simp)) ((contMDiff_dtField I).mdifferentiable (by simp) q)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) q)
  rw [mlieBracket_dtField_liftField I hX q, map_zero] at hc
  have ha : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x
      (fun p => D.dx p (X p.1)) q (dtField I q) = D.Dx D.velocity q (X q.1) :=
    sub_eq_zero.mp hc
  have he : (fun r => gN (D.x r) (D.ν r) (D.dx r (X r.1))) =ᶠ[𝓝 q] fun _ => (0:ℝ) :=
    (D.near hq).mono fun r hr => D.hν_orth r hr _
  have hx := (D.hx_sm q hq).mdifferentiableAt (by simp)
  have hn := (D.hν_sm q hq).mdifferentiableAt (by simp)
  have hd := nondeg_mvfderiv_alongMap gN hx hn
    ((D.contMDiffAt_dx_lift hq (hX q.1)).mdifferentiableAt (by simp)) (dtField I q)
  rw [he.mvfderiv_eq, mvfderiv_const, ha, hv, nondeg_symm gN (D.x q) (D.ν q)] at hd
  have df := nondeg_mvfderiv_alongMap gN hx ((D.velocity_sm hq).mdifferentiableAt (by simp))
    hn (v,(0:ℝ))
  rw [D.V_gradient hq, ← mvfderiv_prod_liftField I ((D.hf_sm q hq).mdifferentiableAt (by simp)) v]
  change _ = mvfderiv (I.prod 𝓘(ℝ)) (-(fun r => gN (D.x r) (D.velocity r) (D.ν r))) q (v,(0:ℝ))
  rw [mvfderiv_neg]
  change _ = -(mvfderiv (I.prod 𝓘(ℝ)) (fun r => gN (D.x r) (D.velocity r) (D.ν r)) q (v,(0:ℝ)))
  rw [df]
  change _ = -(gN (D.x q) (D.Dx D.velocity q v) (D.ν q) +
    gN (D.x q) (D.velocity q) (D.Dx D.ν q v))
  rw [hs, nondeg_symm gN (D.x q) _ (D.Dx D.ν q v), map_smul,
    D.normal_derivative_orth hq, smul_zero, add_zero]
  exact eq_neg_of_add_eq_zero_left hd.symm

/-- For a solution of (1.2) the normal is parallel along the direction
corresponding to a fixed label of (1.1). -/
theorem normal_material (hq : q.2 ∈ Ioo 0 D.T)
    (hs : D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q) :
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x D.ν q
      (dtField I q - liftField I (fun y => D.V y q.2) q) = 0 := by
  let w := dtField I q - liftField I (fun y => D.V y q.2) q
  let ξ := gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x D.ν q w
  have hn : gN (D.x q) ξ (D.ν q) = 0 := by
    have he : (fun r => gN (D.x r) (D.ν r) (D.ν r)) =ᶠ[𝓝 q] fun _ => D.σ :=
      (D.near hq).mono fun r hr => D.hν_unit r hr
    have hν := (D.hν_sm q hq).mdifferentiableAt (by simp)
    have h := nondeg_mvfderiv_alongMap gN ((D.hx_sm q hq).mdifferentiableAt (by simp)) hν hν w
    rw [he.mvfderiv_eq, mvfderiv_const, nondeg_symm gN (D.x q) (D.ν q)] at h
    change 0 = gN (D.x q) ξ (D.ν q) + gN (D.x q) ξ (D.ν q) at h
    linarith
  have ht (v : TangentSpace I q.1) : gN (D.x q) ξ (D.dx q v) = 0 := by
    unfold ξ w
    rw [map_sub, map_sub, FunLike.coe_sub, Pi.sub_apply, normal_time_pairing hq hs]
    exact sub_self _
  apply (gN.nondegenerate (D.x q)).1
  intro u
  change gN (D.x q) ξ u = 0
  rw [D.decompose hq u, map_add, ht, map_smul, hn, smul_zero, zero_add]

variable [BoundarylessManifold I M]

/-- A speed depending only on the normal through a parallel weight has
zero derivative in the direction of (1.1). -/
private theorem derivative_weight (hq : q.2 ∈ Ioo 0 D.T)
    (hs : D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q)
    (B : ParallelWeight gN) (c : ℝ)
    (he : ∀ᶠ r in 𝓝 q, D.f r.1 r.2 = B.value ⟨D.x r,D.ν r⟩ * c) :
    deriv (D.f q.1) q.2 = D.gradientTerm q.1 q.2 := by
  let w := dtField I q - liftField I (fun y => D.V y q.2) q
  obtain ⟨γ,h0,hγ,hv⟩ := TauCeti.Manifold.exists_contMDiff_curveVelocity_eq
    (I := I.prod 𝓘(ℝ)) (n := ∞) q BoundarylessManifold.isInteriorPoint w 0
  have hq' : (γ 0).2 ∈ Ioo 0 D.T := h0.symm ▸ hq
  have hν := D.hν_sm (γ 0) hq'
  have hx := (D.hx_sm (γ 0) hq').mdifferentiableAt (by simp)
  have hsc := mdifferentiableAt_sectionCoord D.x D.ν (hν.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (D.x (γ 0)))
  have hcomp := gN.leviCivitaConnection.alongMap_comp D.x D.ν
    (hγ.mdifferentiable (by simp) 0) hx hsc
  have hu : gN (D.x (γ 0)) (D.ν (γ 0)) (D.ν (γ 0)) ≠ 0 := by
    rw [D.hν_unit _ hq']
    intro h
    have hσ := D.hσ
    rw [h] at hσ
    norm_num at hσ
  have hB := B.differential (D.x ∘ γ) (fun s => D.ν (γ s)) 0 (hν.comp 0 (hγ 0)) hu
  let f := fun r : M × ℝ => D.f r.1 r.2
  have hf := TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ) (g := f)
    ((D.hf_sm (γ 0) hq').mdifferentiableAt (by simp))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ.mdifferentiable (by simp) 0))
  have hγ0 : Tendsto γ (𝓝 0) (𝓝 q) := by rw [← h0]; exact hγ.continuous.continuousAt
  have heq := hf.unique ((hB.mul_const c).congr_of_eventuallyEq
    (show (f ∘ γ) =ᶠ[𝓝 0] _ from hγ0.eventually he))
  rw [hcomp, ContinuousLinearMap.comp_apply,
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ.mdifferentiable (by simp) 0)).mfderiv] at heq
  change mvfderiv (I.prod 𝓘(ℝ)) f (γ 0) (curveVelocity (I.prod 𝓘(ℝ)) γ 0) =
    gN (D.x (γ 0)) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x D.ν (γ 0)
      ((1:ℝ) • curveVelocity (I.prod 𝓘(ℝ)) γ 0)) (B.grad ⟨D.x (γ 0),D.ν (γ 0)⟩) * c at heq
  rw [one_smul, hv, h0, normal_material hq hs, map_zero, FunLike.coe_zero, Pi.zero_apply,
    zero_mul] at heq
  have hf' : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) f q :=
    (D.hf_sm q hq).mdifferentiableAt (by simp)
  unfold w at heq
  rw [map_sub, mvfderiv_prod_dtField I hf'] at heq
  rw [gradientTerm, D.V_gradient (q := q) hq,
    ← mvfderiv_prod_liftField I ((D.hf_sm q hq).mdifferentiableAt (by simp))]
  exact sub_eq_zero.mp heq

/-- For unit principal curvatures, the time derivative of the speed in (1.2)
equals the gradient term in (1.3). -/
theorem deriv_eq_gradientTerm_of_W_id (h : D.PrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hw : ∀ y t, t ∈ Ioo 0 D.T → ∀ v, D.W (y,t) v = v)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (D.f y) t = D.gradientTerm y t := by
  refine derivative_weight (q := (y,t)) ht (h.operator.standard (y,t) ht)
    A.toParallelWeight (realSgn p * F.Φ (fun _ => 1) ^ p) ?_
  filter_upwards [D.near (q := (y,t)) ht] with r hr
  obtain ⟨e, _, _, ho, _⟩ := D.frame h.dimension hr
  have hu : Transport.UnitVector gN ⟨D.x r,D.ν r⟩ := by
    change |gN (D.x r) (D.ν r) (D.ν r)| = 1
    rw [D.hν_unit r hr, ← Real.sqrt_sq_eq_abs, D.hσ, Real.sqrt_one]
  have hw' : ∀ i, D.W r (e i) = (1:ℝ) • e i := by
    intro i
    rw [one_smul]
    exact hw r.1 r.2 hr _
  rw [D.speed_eq hr (h.equation r hr e (fun _ => 1) (fun _ => one_pos) ho hw'), A.value_eq hu]
  ring

/-- Theorem 1.7 in the equality case of the curvature bound. -/
theorem theorem_1_7_of_W_id (h : D.PrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hw : ∀ y t, t ∈ Ioo 0 D.T → ∀ v, D.W (y,t) v = v)
    (hp : 0 < p) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t + p / ((p + 1) * t) * D.f y t := by
  have hf := h.operator.sign (q := (y,t)) ht
  rw [realSgn_pos_of_pos hp, one_mul] at hf
  rw [deriv_eq_gradientTerm_of_W_id h hw y t ht, sub_self, zero_add]
  exact (mul_pos (div_pos hp (mul_pos (add_pos hp one_pos) ht.1)) hf).le

end Hypersurface

end HarnackFlows
