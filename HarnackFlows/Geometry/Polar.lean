import HarnackFlows.Geometry.FlowCalculus

/-!
# Polar hypersurfaces and the dual evolution in (4.4)

We separate the static geometry of the polar immersion from its velocity.
The first argument works for every strictly convex spacelike family. If the
normal is parallel in time and the normal component of the velocity is
prescribed, differentiating the orthogonality relation determines the entire
tangential component.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows
namespace SpacelikeFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

variable {I M} (fl : SpacelikeFamily I M gN)

/-- Spatial pushforward `x_* v` at `p = (y, t)`. -/
def dx (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace IN (fl.x p) :=
  mfderiv (I.prod 𝓘(ℝ)) IN fl.x p (v, (0 : ℝ))

/-- Flow velocity `ẋ = ∂_t x` at `p = (y, t)`. -/
def xdot (p : M × ℝ) : TangentSpace IN (fl.x p) :=
  mfderiv (I.prod 𝓘(ℝ)) IN fl.x p (dtField I p)

/-- Ambient covariant time derivative `D_t S = ∇̄_{∂_t} S` along `x`. -/
def Dt (S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)) (p : M × ℝ) : TangentSpace IN (fl.x p) :=
  gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x S p (dtField I p)

/-- Ambient covariant spatial derivative `D_v S = ∇̄_{(v, 0)} S` along `x`. -/
def Dx (S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)) (p : M × ℝ) (v : TangentSpace I p.1) :
    TangentSpace IN (fl.x p) :=
  gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x S p (v, (0 : ℝ))

/-- Induced second fundamental form `h(v, w) := gN(∇̄_v ν, x_* w)`. -/
def h (p : M × ℝ) (v w : TangentSpace I p.1) : ℝ :=
  gN (fl.x p) (fl.Dx fl.ν p v) (fl.dx p w)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma dx_add (p : M × ℝ) (v w : TangentSpace I p.1) :
    fl.dx p (v + w) = fl.dx p v + fl.dx p w := by
  unfold dx
  have h : ((v + w, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) +
      ((w, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext rfl (add_zero (0 : ℝ)).symm
  rw [h]
  exact (mfderiv (I.prod 𝓘(ℝ)) IN fl.x p).map_add (v, (0 : ℝ)) (w, (0 : ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma dx_smul (p : M × ℝ) (c : ℝ) (v : TangentSpace I p.1) :
    fl.dx p (c • v) = c • fl.dx p v := by
  unfold dx
  have h : ((c • v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      c • ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext rfl (smul_zero c).symm
  rw [h]
  exact (mfderiv (I.prod 𝓘(ℝ)) IN fl.x p).map_smul c (v, (0 : ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma dx_neg (p : M × ℝ) (v : TangentSpace I p.1) :
    fl.dx p (-v) = -fl.dx p v := by
  simpa using fl.dx_smul p (-1) v

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma contMDiff_xdot :
    ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (fl.x p) (fl.xdot p)) :=
  (fl.hx_sm.contMDiff_tangentMap (m := ∞) (by simp)).comp (contMDiff_dtField I)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma contMDiff_dx_lift {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))) :
    ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (fl.x p) (fl.dx p (X p.1))) :=
  (fl.hx_sm.contMDiff_tangentMap (m := ∞) (by simp)).comp (contMDiff_liftField I hX)

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Pulled-back torsion identity (`∂_t` vs `X`): **`D_t (x_* X) = D_X ẋ`**. -/
theorem Dt_dx_eq_Dx_xdot {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))) (p : M × ℝ) :
    fl.Dt (fun q => fl.dx q (X q.1)) p = fl.Dx fl.xdot p (X p.1) := by
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((fl.hx_sm p).of_le (by simp)) ((contMDiff_dtField I).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
  rw [mlieBracket_dtField_liftField I hX p, map_zero] at hcomm
  exact sub_eq_zero.mp hcomm

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- `D_v ν` is orthogonal to `ν` (from differentiating `gN(ν, ν) = σ`). -/
lemma gN_Dx_nu_nu {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    gN (fl.x p) (fl.Dx fl.ν p v) (fl.ν p) = 0 := by
  have hev : (fun q : M × ℝ => gN (fl.x q) (fl.ν q) (fl.ν q)) =ᶠ[𝓝 p] fun _ => fl.σ := by
    have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
    filter_upwards [hmem] with q hq
    exact fl.hν_unit q hq
  have h0 : mvfderiv (I.prod 𝓘(ℝ)) (fun q => gN (fl.x q) (fl.ν q) (fl.ν q)) p (v, (0 : ℝ)) = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
  have hprod := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (fl.hν_sm.mdifferentiable (by simp) p) (fl.hν_sm.mdifferentiable (by simp) p) (v, (0 : ℝ))
  rw [hprod, nondeg_symm gN (fl.x p) (fl.ν p)] at h0
  change gN (fl.x p) (fl.Dx fl.ν p v) (fl.ν p) + gN (fl.x p) (fl.Dx fl.ν p v) (fl.ν p) = 0 at h0
  linarith

omit [BoundarylessManifold I M] [T2Space N] in
/-- A parallel normal determines the tangential component of the velocity. -/
theorem normal_static_of_parallel
    (hs : ∀ q : M × ℝ, q.2 ∈ Ioo 0 fl.T →
      gN (fl.x q) (fl.ν q) (fl.xdot q) = -fl.f q.1 q.2)
    {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) (hpar : fl.Dt fl.ν p = 0) :
    fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) := by
  have hm : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hx := fl.hx_sm.mdifferentiable (by simp) p
  have hn := fl.hν_sm.mdifferentiable (by simp) p
  have hv := fl.contMDiff_xdot.mdifferentiable (by simp) p
  have hf := fl.hf_sm.mdifferentiable (by simp) p
  have hpair : ∀ v : TangentSpace I p.1,
      gN (fl.x p) (fl.Dx fl.ν p v) (fl.xdot p) =
        -mvfderiv I (fun y => fl.f y p.2) p.1 v := by
    intro v
    obtain ⟨X,hX,hvX⟩ := exists_contMDiff_section_eq I E ∞ v
    have ho : (fun q => gN (fl.x q) (fl.ν q) (fl.dx q (X q.1))) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      hm.mono fun q hq => fl.hν_orth q hq _
    have ht := nondeg_mvfderiv_alongMap gN hx hn
      ((fl.contMDiff_dx_lift hX).mdifferentiable (by simp) p) (dtField I p)
    rw [ho.mvfderiv_eq, mvfderiv_const] at ht
    change 0 = gN (fl.x p) (fl.Dt fl.ν p) (fl.dx p (X p.1)) +
      gN (fl.x p) (fl.ν p) (fl.Dt (fun q => fl.dx q (X q.1)) p) at ht
    rw [hpar, map_zero, FunLike.coe_zero, Pi.zero_apply, zero_add,
      fl.Dt_dx_eq_Dx_xdot hX, hvX] at ht
    have he : (fun q => gN (fl.x q) (fl.ν q) (fl.xdot q)) =ᶠ[𝓝 p]
        (fun q => -fl.f q.1 q.2) := hm.mono hs
    have hd := nondeg_mvfderiv_alongMap gN hx hn hv (v, (0 : ℝ))
    rw [he.mvfderiv_eq, mvfderiv_fun_neg] at hd
    change -mvfderiv (I.prod 𝓘(ℝ)) (fun q => fl.f q.1 q.2) p (v, (0 : ℝ)) = _ at hd
    rw [mvfderiv_prod_liftField I hf v] at hd
    change _ = gN (fl.x p) (fl.Dx fl.ν p v) (fl.xdot p) +
      gN (fl.x p) (fl.ν p) (fl.Dx fl.xdot p v) at hd
    rw [← ht, add_zero] at hd
    exact hd.symm
  let w := fl.tanProj p (fl.xdot p)
  let V := fl.V_field p.1 p.2
  have hd : fl.xdot p = fl.dx p w + (-fl.σ * fl.f p.1 p.2) • fl.ν p := by
    have h := fl.htanProj_decomp p hp (fl.xdot p)
    rw [nondeg_symm gN (fl.x p) (fl.xdot p), hs p hp, mul_neg, ← neg_mul] at h
    exact h
  have hsum : w + V = 0 := by
    by_contra hnz
    have hpos : 0 < fl.h p (w+V) (w+V) := fl.hh_pos p hp _ hnz
    have ha := hpair (w+V)
    rw [hd, map_add, map_smul, fl.gN_Dx_nu_nu hp, smul_eq_mul, mul_zero, add_zero] at ha
    have hb : fl.h p V (w+V) = mvfderiv I (fun y => fl.f y p.2) p.1 (w+V) :=
      fl.hV_grad p hp _
    have hsym : fl.h p (w+V) V = fl.h p V (w+V) := by
      have hh := (fl.gTildeMetric p.2 hp).apply_comm p.1 (w+V) V
      rw [fl.hgTilde_eq, fl.hgTilde_eq] at hh
      exact mul_left_cancel₀ (inv_ne_zero (fl.hf_ne _ _ hp)) hh
    have h0 : fl.h p (w+V) (w+V) = 0 := by
      rw [show fl.h p (w+V) (w+V) = fl.h p (w+V) w + fl.h p (w+V) V by
        unfold h; rw [fl.dx_add, map_add], hsym, hb]
      rw [show fl.h p (w+V) w = _ from ha, neg_add_cancel]
    exact hpos.ne' h0
  rw [hd, eq_neg_of_add_eq_zero_left hsum, fl.dx_neg, add_comm, sub_eq_add_neg]

end SpacelikeFamily
end HarnackFlows
