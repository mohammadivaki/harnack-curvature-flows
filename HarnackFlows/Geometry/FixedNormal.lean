import HarnackFlows.Geometry.Hypersurface

/-!
# The flow equation in a parametrization with parallel normal

Differentiate the orthogonality identity in time and commute the two
covariant derivatives of the immersion. If `D_t ν = 0`, then the
tangential part of the velocity is `-x_* (grad_h f)`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
namespace Hypersurface

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (D : Hypersurface I M gN) {q : M × ℝ}

def FixedNormal : Prop :=
  ∀ p : M × ℝ, p.2 ∈ Ioo 0 D.T →
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x D.ν p (dtField I p) = 0

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem normal_derivative_orth (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    gN (D.x q) (D.Dx D.ν q v) (D.ν q) = 0 := by
  have he : (fun p => gN (D.x p) (D.ν p) (D.ν p)) =ᶠ[𝓝 q] fun _ => D.σ :=
    (D.near hq).mono fun p hp => D.hν_unit p hp
  have hν := (D.hν_sm q hq).mdifferentiableAt (by simp)
  have h := nondeg_mvfderiv_alongMap gN ((D.hx_sm q hq).mdifferentiableAt (by simp)) hν hν
    (v,(0:ℝ))
  rw [he.mvfderiv_eq, mvfderiv_const, nondeg_symm gN (D.x q) (D.ν q)] at h
  change 0 = gN (D.x q) (D.Dx D.ν q v) (D.ν q) + gN (D.x q) (D.Dx D.ν q v) (D.ν q) at h
  linarith

omit [BoundarylessManifold I M] [T2Space N] in
theorem velocity_orth (h : D.FixedNormal) (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    gN (D.x q) (D.Dx D.velocity q v) (D.ν q) = 0 := by
  obtain ⟨X,hX,hv⟩ := exists_contMDiff_section_eq I E ∞ v
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hc := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((D.hx_sm q hq).of_le (by simp)) ((contMDiff_dtField I).mdifferentiable (by simp) q)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) q)
  rw [mlieBracket_dtField_liftField I hX q, map_zero] at hc
  have he : (fun p => gN (D.x p) (D.ν p) (D.dx p (X p.1))) =ᶠ[𝓝 q] fun _ => (0:ℝ) :=
    (D.near hq).mono fun p hp => D.hν_orth p hp _
  have hd := nondeg_mvfderiv_alongMap gN ((D.hx_sm q hq).mdifferentiableAt (by simp))
    ((D.hν_sm q hq).mdifferentiableAt (by simp))
    ((D.contMDiffAt_dx_lift hq (hX q.1)).mdifferentiableAt (by simp)) (dtField I q)
  rw [he.mvfderiv_eq, mvfderiv_const, h q hq, map_zero] at hd
  simp only [FunLike.coe_zero,Pi.zero_apply,zero_add] at hd
  rw [nondeg_symm gN (D.x q) (D.ν q)] at hd
  have ha : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) D.x
      (fun p => D.dx p (X p.1)) q (dtField I q) = D.Dx D.velocity q (X q.1) :=
    sub_eq_zero.mp hc
  rw [ha,hv] at hd
  exact hd.symm

omit [BoundarylessManifold I M] in
theorem V_projection (h : D.FixedNormal) (hq : q.2 ∈ Ioo 0 D.T) :
    D.V q.1 q.2 = -D.projection q (D.velocity q) := by
  let z := D.projection q (D.velocity q)
  have he (v : TangentSpace I q.1) : D.second q (D.V q.1 q.2) v = -D.second q z v := by
    have hd := nondeg_mvfderiv_alongMap gN ((D.hx_sm q hq).mdifferentiableAt (by simp))
      ((D.velocity_sm hq).mdifferentiableAt (by simp))
      ((D.hν_sm q hq).mdifferentiableAt (by simp)) (v,(0:ℝ))
    have hg := D.V_gradient hq v
    rw [← mvfderiv_prod_liftField I ((D.hf_sm q hq).mdifferentiableAt (by simp)) v] at hg
    change D.second q (D.V q.1 q.2) v = mvfderiv (I.prod 𝓘(ℝ))
      (-(fun p => gN (D.x p) (D.velocity p) (D.ν p))) q (v,(0:ℝ)) at hg
    rw [mvfderiv_neg] at hg
    change D.second q (D.V q.1 q.2) v =
      -(mvfderiv (I.prod 𝓘(ℝ)) (fun p => gN (D.x p) (D.velocity p) (D.ν p)) q (v,(0:ℝ))) at hg
    rw [hd] at hg
    change D.second q (D.V q.1 q.2) v =
      -(gN (D.x q) (D.Dx D.velocity q v) (D.ν q) +
        gN (D.x q) (D.velocity q) (D.Dx D.ν q v)) at hg
    rw [D.velocity_orth h hq, zero_add, nondeg_symm gN, D.decompose hq (D.velocity q),
      map_add, map_smul, D.normal_derivative_orth hq, smul_zero, add_zero] at hg
    rw [D.second_symm hq z]
    exact hg
  by_contra hn
  have hp := D.second_pos hq _ (sub_ne_zero.mpr hn)
  rw [map_sub,map_neg,D.second_symm hq _ (D.V q.1 q.2),
    D.second_symm hq _ (D.projection q _)] at hp
  change 0 < D.second q (D.V q.1 q.2) _ - -D.second q z _ at hp
  rw [he, sub_self] at hp
  exact lt_irrefl _ hp

omit [BoundarylessManifold I M] in
/-- The velocity in (1.1) follows from the fixed normal condition. -/
theorem fixed_velocity (h : D.FixedNormal) (hq : q.2 ∈ Ioo 0 D.T) :
    D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q - D.dx q (D.V q.1 q.2) := by
  rw [D.V_projection h hq, map_neg, sub_neg_eq_add, add_comm, f, neg_mul_neg]
  exact D.decompose hq _

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- The Weingarten equation with the normal component removed. -/
theorem derivative_eq_W (hq : q.2 ∈ Ioo 0 D.T) (v : TangentSpace I q.1) :
    D.Dx D.ν q v = D.dx q (D.W q v) := by
  have hd := D.decompose hq (D.Dx D.ν q v)
  rw [D.normal_derivative_orth hq, mul_zero, zero_smul, add_zero] at hd
  exact hd

/-- Restrict a hypersurface with parallel normal to a compact time interval. -/
def asFlow (h : D.FixedNormal) (hne : D.RegularSpeed) {a b : ℝ}
    (τ : TimeClamp 0 a b D.T) (hab : a < b) : NormalStaticFlow I M gN where
  toSpacelikeFamily := (D.toInterior hne).onSlab τ hab
  hflow p hp := by
    have hc : p.2 ∈ Icc 0 (b-a) := ⟨hp.1.le, hp.2.le⟩
    have hx := (D.toInterior hne).onSlab_xdot τ hab (q := p) hc
    have hd := (D.toInterior hne).onSlab_dx τ hab p (D.V p.1 (τ.time (a+p.2)))
    have he := D.fixed_velocity h (q := (p.1,τ.time (a+p.2))) (τ.mem _)
    exact hx.trans (he.trans (congrArg (fun z =>
      (-D.σ * D.f p.1 (τ.time (a+p.2))) • D.ν (p.1,τ.time (a+p.2)) - z) hd.symm))

end Hypersurface

end HarnackFlows
