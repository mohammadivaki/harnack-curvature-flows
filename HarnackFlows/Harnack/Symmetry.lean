import HarnackFlows.Harnack.OpenTime

/-!
# Symmetries of a motion in standard labels

For a fixed label diffeomorphism and an ambient isometry preserving the
oriented immersion, differentiation in time gives invariance of the speed.
The first variation of the induced metric then gives invariance of the
second fundamental form.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.InteriorFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {x : InteriorFamily I M gN}

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in

private theorem tangential_rate (h : x.Standard) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 x.T)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (w : TangentSpace I p.1) :
    gN (x.x p)
      (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x
        (fun q => x.dx q (X q.1)) p (dtField I p)) (x.dx p w) =
    (-x.σ * x.f p.1 p.2) * x.h p (X p.1) w := by
  have hι := x.hx_sm p hp
  have htor : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv htor
    (hι.of_le (by simp)) ((contMDiff_dtField I).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
  rw [mlieBracket_dtField_liftField I hX p, map_zero] at hcomm
  let f := fun q : M × ℝ => -x.σ * x.f q.1 q.2
  have hev : x.xdot =ᶠ[𝓝 p] fun q => f q • x.ν q := by
    have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Ioo 0 x.T :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
    filter_upwards [hmem] with q hq
    exact h q hq
  have hn := mdifferentiableAt_sectionCoord x.x x.ν
    ((x.hν_sm p hp).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (x.x p))
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) f p :=
    (contMDiffAt_const.mul (x.hf_sm p hp)).mdifferentiableAt (by simp)
  have hdt : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x
        (fun q => x.dx q (X q.1)) p (dtField I p) =
      gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x.x x.xdot p (liftField I X p) :=
    sub_eq_zero.mp hcomm
  rw [hdt, gN.leviCivitaConnection.alongMap_congr x.x x.xdot hev,
    gN.leviCivitaConnection.alongMap_fun_smul x.x x.ν f hf hn]
  have hzero : gN (x.x p) (x.ν p) (x.dx p w) = 0 := x.hν_orth p hp w
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul, hzero, mul_zero, add_zero]
  rfl

omit [BoundarylessManifold I M] [T2Space N] in
/-- First variation of the metric in (1.2) at an interior time. -/
theorem metric_deriv (h : x.Standard) {p : M × ℝ} (hp : p.2 ∈ Ioo 0 x.T)
    (v w : TangentSpace I p.1) :
    deriv (fun s => gN (x.x (p.1,s)) (x.dx (p.1,s) v) (x.dx (p.1,s) w)) p.2 =
      2 * (-x.σ * x.f p.1 p.2) * x.h p v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hι := x.hx_sm p hp
  have hd {Z : ∀ y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
        (fun q => TotalSpace.mk' EN (x.x q) (x.dx q (Z q.1))) p :=
    (hι.contMDiffAt_tangentMap (X := TotalSpace.mk' (E × ℝ) p (liftField I Z p))
      (m := ∞) (by simp)).comp p (contMDiff_liftField I hZ p)
  have hmd := nondeg_mdifferentiableAt_alongMap gN (hι.mdifferentiableAt (by simp))
    ((hd hX).mdifferentiableAt (by simp)) ((hd hY).mdifferentiableAt (by simp))
  have hpv := nondeg_mvfderiv_alongMap gN (hι.mdifferentiableAt (by simp))
    ((hd hX).mdifferentiableAt (by simp)) ((hd hY).mdifferentiableAt (by simp)) (dtField I p)
  have he := (x.gTildeMetric p.2 hp).apply_comm p.1 (Y p.1) (X p.1)
  rw [x.hgTilde_eq, x.hgTilde_eq] at he
  have hsym : x.h p (Y p.1) (X p.1) = x.h p (X p.1) (Y p.1) :=
    mul_left_cancel₀ (inv_ne_zero (x.hf_ne _ _ hp)) he
  rw [mvfderiv_prod_dtField I hmd, gN.apply_comm (x.x p) (x.dx p (X p.1)),
    tangential_rate h hp hX, tangential_rate h hp hY, hsym] at hpv
  exact hpv.trans (by ring)

/-- A fixed isometry preserves the oriented immersion throughout (0,T). -/
structure OrientedSymmetry (x : InteriorFamily I M gN) (A : M ≃ₘ^∞⟮I, I⟯ M) (B : N → N) :
    Prop where
  isometry : gN.IsLocalIsometry gN B
  point : ∀ t ∈ Ioo 0 x.T, ∀ y, x.x (A y,t) = B (x.x (y,t))
  normal : ∀ t ∈ Ioo 0 x.T, ∀ y, x.ν (A y,t) = mfderiv IN IN B (x.x (y,t)) (x.ν (y,t))

namespace OrientedSymmetry

variable {A : M ≃ₘ^∞⟮I, I⟯ M} {B : N → N} (s : x.OrientedSymmetry A B)

include s

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem differential {t : ℝ} (ht : t ∈ Ioo 0 x.T) (y : M)
    (v : TangentSpace I y) (r : ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) IN x.x (A y,t) (mfderiv I I A y v,r) =
      mfderiv IN IN B (x.x (y,t)) (mfderiv (I.prod 𝓘(ℝ)) IN x.x (y,t) (v,r)) := by
  let F : M × ℝ → M × ℝ := Prod.map A id
  have he : x.x ∘ F =ᶠ[𝓝 (y,t)] B ∘ x.x := by
    have hmem : ∀ᶠ q : M × ℝ in 𝓝 (y,t), q.2 ∈ Ioo 0 x.T :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hmem] with q hq
    exact s.point _ hq _
  have hA := A.mdifferentiable (by simp) y
  have hF : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) F (y,t) :=
    (hA.comp (y,t) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hd : mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) F (y,t) (v,r) = (mfderiv I I A y v,r) := by
    rw [show F = Prod.map A id from rfl, mfderiv_prodMap hA mdifferentiableAt_id, mfderiv_id]
    rfl
  have h := congrArg (fun L => L (v,r)) (he.mfderiv_eq (I := I.prod 𝓘(ℝ)) (I' := IN))
  erw [mfderiv_comp_apply _ ((x.hx_sm (F (y,t)) ht).mdifferentiableAt (by simp)) hF,
    hd, mfderiv_comp_apply _ (s.isometry.contMDiff.mdifferentiable (by simp) _)
    ((x.hx_sm (y,t) ht).mdifferentiableAt (by simp))] at h
  exact h

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem speed (h : x.Standard) (t : ℝ) (ht : t ∈ Ioo 0 x.T) (y : M) :
    x.f (A y) t = x.f y t := by
  have hd := s.differential ht y 0 1
  rw [map_zero] at hd
  change x.xdot (A y,t) = mfderiv IN IN B (x.x (y,t)) (x.xdot (y,t)) at hd
  rw [h _ ht, h _ ht, map_smul, ← s.normal _ ht] at hd
  have hσ : x.σ ≠ 0 := by
    intro hz
    have he := x.hσ
    simp [hz] at he
  have hν : x.ν (A y,t) ≠ 0 := by
    intro hz
    have he := x.hν_unit (A y,t) ht
    simp [hz, hσ.symm] at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr hσ) (smul_left_injective ℝ hν hd)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem metric {t : ℝ} (ht : t ∈ Ioo 0 x.T) (y : M) (v w : TangentSpace I y) :
    gN (x.x (A y,t)) (x.dx (A y,t) (mfderiv I I A y v)) (x.dx (A y,t) (mfderiv I I A y w)) =
      gN (x.x (y,t)) (x.dx (y,t) v) (x.dx (y,t) w) := by
  unfold dx
  rw [s.differential ht y v 0, s.differential ht y w 0, s.point _ ht, s.isometry.apply_mfderiv]

end OrientedSymmetry

omit [BoundarylessManifold I M] [T2Space N] in
/-- Equivariance of the oriented immersion in (1.2) suffices for the two
symmetries needed in the compact representative argument. -/
theorem OrientedSymmetry.preservesFlowData {A : M ≃ₘ^∞⟮I, I⟯ M} {B : N → N}
    (s : x.OrientedSymmetry A B) (h : x.Standard) : x.PreservesFlowData A := by
  refine ⟨s.speed h, ?_⟩
  intro t ht y v w
  have he : (fun r => gN (x.x (A y,r)) (x.dx (A y,r) (mfderiv I I A y v))
      (x.dx (A y,r) (mfderiv I I A y w))) =ᶠ[𝓝 t]
      fun r => gN (x.x (y,r)) (x.dx (y,r) v) (x.dx (y,r) w) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact s.metric hr y v w
  have hd := he.deriv_eq
  rw [metric_deriv h (p := (A y,t)) ht, metric_deriv h (p := (y,t)) ht,
    s.speed h t ht y] at hd
  have hσ : x.σ ≠ 0 := by
    intro hz
    have hu := x.hσ
    simp [hz] at hu
  exact mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ)
    (mul_ne_zero (neg_ne_zero.mpr hσ) (x.hf_ne y t ht))) hd

omit [BoundarylessManifold I M] [T2Space N] in
/-- A compact representative set for ambient symmetries supplies the
hypothesis of the open-interval Harnack estimates. -/
theorem compactRepresentatives_of_isometries (h : x.Standard)
    {K : Set M} (hK : IsCompact K)
    (hcover : ∀ z : M, ∃ y ∈ K, ∃ (A : M ≃ₘ^∞⟮I, I⟯ M) (B : N → N),
      A y = z ∧ x.OrientedSymmetry A B) :
    x.CompactRepresentatives K := by
  refine ⟨hK, fun z => ?_⟩
  obtain ⟨y, hy, A, B, hz, hs⟩ := hcover z
  exact ⟨y, hy, A, hz, hs.preservesFlowData h⟩

end HarnackFlows.InteriorFamily
