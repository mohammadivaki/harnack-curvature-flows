import HarnackFlows.Geometry.Slices
import HarnackFlows.Harnack.PrincipalEvolution

/-!
# Curvature of a spacelike time slice

Pairing the ambient curvature identity with a tangent vector gives the
Gauss equation. This calculation uses only the immersion and its normal.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (x : Hypersurface I M gN) {t : ℝ} {y : M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [T2Space N] in
private theorem tangential_derivative (ht : t ∈ Ioo 0 x.T)
    (hc : (x.inducedMetric t ht).IsLeviCivitaConnection cov)
    {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (v w : TangentSpace I y) :
    gN (x.x (y,t)) (x.Dx (fun q => x.dx q (Y q.1)) (y,t) v) (x.dx (y,t) w) =
      (x.inducedMetric t ht) y (cov Y y v) w := by
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z,hZ,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have pair {U W : ∀ z : M, TangentSpace I z}
      (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (a : TangentSpace I y) :
      mvfderiv I (fun z => x.inducedMetric t ht z (U z) (W z)) y a =
      gN (x.x (y,t)) (x.Dx (fun q => x.dx q (U q.1)) (y,t) a) (x.dx (y,t) (W y)) +
      gN (x.x (y,t)) (x.dx (y,t) (U y)) (x.Dx (fun q => x.dx q (W q.1)) (y,t) a) := by
    have hu := (x.contMDiffAt_dx_lift (p := (y,t)) ht (hU y)).mdifferentiableAt (by simp)
    have hw := (x.contMDiffAt_dx_lift (p := (y,t)) ht (hW y)).mdifferentiableAt (by simp)
    have hx := (x.hx_sm (y,t) ht).mdifferentiableAt (by simp)
    have d := nondeg_mvfderiv_alongMap gN hx hu hw (a,(0 : ℝ))
    rw [mvfderiv_prod_liftField I (nondeg_mdifferentiableAt_alongMap gN hx hu hw) a] at d
    exact d
  have h := hc.two_apply_eq_koszul (hX.mdifferentiable (by simp) y)
    (hY.mdifferentiable (by simp) y) (hZ.mdifferentiable (by simp) y)
  have metr (a b : TangentSpace I y) : x.inducedMetric t ht y a b =
      gN (x.x (y,t)) (x.dx (y,t) a) (x.dx (y,t) b) := rfl
  rw [ContMDiffNondegenerateMetric.koszul_apply, pair hY hZ, pair hZ hX, pair hX hY] at h
  simp only [metr, ← x.Dx_dx_sub_Dx_dx hX hY (y,t) ht,
    ← x.Dx_dx_sub_Dx_dx hX hZ (y,t) ht, ← x.Dx_dx_sub_Dx_dx hY hZ (y,t) ht,
    map_sub, FunLike.coe_sub, Pi.sub_apply] at h
  rw [metr]
  have sym {U : ∀ z : M, TangentSpace I z} (a b : TangentSpace I y) :=
    nondeg_symm gN (x.x (y,t)) (x.dx (y,t) a) (x.Dx (fun q => x.dx q (U q.1)) (y,t) b)
  rw [sym (U := Z), sym (U := X), sym (U := Y)] at h
  linarith

omit [T2Space N] in
private theorem slice_gauss (ht : t ∈ Ioo 0 x.T)
    (hc : (x.inducedMetric t ht).IsLeviCivitaConnection cov)
    {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (v : TangentSpace I y) :
    x.Dx (fun q => x.dx q (Y q.1)) (y,t) v =
      x.dx (y,t) (cov Y y v) - (x.σ * x.second (y,t) v (Y y)) • x.ν (y,t) := by
  let a := x.Dx (fun q => x.dx q (Y q.1)) (y,t) v
  have hd := x.decompose (q := (y,t)) ht a
  have he : x.projection (y,t) a = cov Y y v := by
    apply ((x.inducedMetric t ht).isStrong.flatEquiv y).injective
    ext w
    change x.first (y,t) (x.projection (y,t) a) w = (x.inducedMetric t ht) y (cov Y y v) w
    rw [← x.tangential_derivative ht hc hY]
    change gN (x.x (y,t)) (x.dx (y,t) (x.projection (y,t) a)) (x.dx (y,t) w) =
      gN (x.x (y,t)) a (x.dx (y,t) w)
    conv_rhs => rw [hd]
    have hn : gN (x.x (y,t)) (x.ν (y,t)) (x.dx (y,t) w) = 0 := x.hν_orth (y,t) ht w
    rw [map_add, FunLike.coe_add, Pi.add_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hn, mul_zero, add_zero]
  rw [he, show gN (x.x (y,t)) a (x.ν (y,t)) = -x.second (y,t) v (Y y) from
    x.gN_Dx_dx_nu (p := (y,t)) ht hY v, mul_neg,neg_smul, ← sub_eq_add_neg] at hd
  exact hd

variable [ContMDiffCovariantDerivative cov ∞]

private theorem tangential_second_derivative (ht : t ∈ Ioo 0 x.T)
    (hc : (x.inducedMetric t ht).IsLeviCivitaConnection cov)
    {Y Z W : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (v : TangentSpace I y) :
    gN (x.x (y,t))
      (x.Dx (fun q => x.Dx (fun r => x.dx r (Z r.1)) q (Y q.1)) (y,t) v)
      (x.dx (y,t) (W y)) =
    x.inducedMetric t ht y (cov (fun z => cov Z z (Y z)) y v) (W y) -
      x.σ * x.second (y,t) v (W y) * x.second (y,t) (Y y) (Z y) := by
  have hcov : CMDiff ∞ (T% (fun z => cov Z z (Y z))) :=
    cov.contMDiff_apply (n := ∞) hY (by simpa using hZ)
  have hDZ := (x.contMDiffAt_Dx_lift (x.contMDiffAt_dx_lift (p := (y,t)) ht (hZ y))
    (hY y)).mdifferentiableAt (by simp)
  have hDW := (x.contMDiffAt_dx_lift (p := (y,t)) ht (hW y)).mdifferentiableAt (by simp)
  have hx := (x.hx_sm (y,t) ht).mdifferentiableAt (by simp)
  have hpair := nondeg_mvfderiv_alongMap gN hx hDZ hDW (v, (0 : ℝ))
  rw [mvfderiv_prod_liftField I (nondeg_mdifferentiableAt_alongMap gN hx hDZ hDW) v] at hpair
  have hfun : (fun z : M => gN (x.x (z,t))
      (x.Dx (fun q => x.dx q (Z q.1)) (z,t) (Y z)) (x.dx (z,t) (W z))) =
      fun z => x.inducedMetric t ht z (cov Z z (Y z)) (W z) :=
    funext fun z => x.tangential_derivative ht hc hZ (Y z) (W z)
  have hm := hc.isMetricCompatible.mvfderiv_eq
    (hcov.mdifferentiable (by simp) y) (hW.mdifferentiable (by simp) y) v
  change mvfderiv I (fun z : M => gN (x.x (z,t))
      (x.Dx (fun q => x.dx q (Z q.1)) (z,t) (Y z)) (x.dx (z,t) (W z))) y v =
    gN (x.x (y,t))
      (x.Dx (fun q => x.Dx (fun r => x.dx r (Z r.1)) q (Y q.1)) (y,t) v)
      (x.dx (y,t) (W y)) +
    gN (x.x (y,t)) (x.Dx (fun q => x.dx q (Z q.1)) (y,t) (Y y))
      (x.Dx (fun q => x.dx q (W q.1)) (y,t) v) at hpair
  rw [hfun,hm,x.slice_gauss ht hc hW v,map_sub,map_smul,smul_eq_mul,
    x.tangential_derivative ht hc hZ,x.gN_Dx_dx_nu (p := (y,t)) ht hZ] at hpair
  linarith

/-- The Gauss equation on an interior time slice for either causal sign. -/
theorem gauss_equation (ht : t ∈ Ioo 0 x.T)
    (hc : (x.inducedMetric t ht).IsLeviCivitaConnection cov)
    (u v w z : TangentSpace I y) :
    x.inducedMetric t ht y (cov.curvatureTensor y u v w) z =
      nondegRm gN (x.x (y,t)) (x.dx (y,t) u) (x.dx (y,t) v) (x.dx (y,t) w) (x.dx (y,t) z) +
      x.σ * (x.second (y,t) u z * x.second (y,t) v w -
        x.second (y,t) v z * x.second (y,t) u w) := by
  have := nondegLCContMDiff gN
  obtain ⟨X,hX,rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y,hY,rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z,hZ,rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨W,hW,rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hS := x.contMDiffAt_dx_lift (p := (y,t)) ht (hZ y)
  have hcurve := gN.leviCivitaConnection.alongMap_alongMap_sub_alongMap_alongMap
    (hS.of_le (by simp)) ((contMDiff_liftField I hX).mdifferentiable (by simp) (y,t))
    ((contMDiff_liftField I hY).mdifferentiable (by simp) (y,t))
  rw [mlieBracket_liftField_liftField I hX hY (y,t)] at hcurve
  have hd : x.Dx (fun q => x.Dx (fun r => x.dx r (Z r.1)) q (Y q.1)) (y,t) (X y) -
      x.Dx (fun q => x.Dx (fun r => x.dx r (Z r.1)) q (X q.1)) (y,t) (Y y) -
      x.Dx (fun q => x.dx q (Z q.1)) (y,t) (mlieBracket I X Y y) =
      gN.leviCivitaConnection.curvatureTensor (x.x (y,t))
        (x.dx (y,t) (X y)) (x.dx (y,t) (Y y)) (x.dx (y,t) (Z y)) := hcurve
  have hb := congrArg (fun ξ => gN (x.x (y,t)) ξ (x.dx (y,t) (W y))) hd
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
    x.tangential_second_derivative ht hc hY hZ hW, x.tangential_second_derivative ht hc hX hZ hW,
    x.tangential_derivative ht hc hZ] at hb
  rw [cov.curvatureTensor_apply y hX hY hZ, CovariantDerivative.curvatureOperator_apply]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, nondegRm]
  linarith

end HarnackFlows.Hypersurface
