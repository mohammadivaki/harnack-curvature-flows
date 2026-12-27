import HarnackFlows.Geometry.Polar
import HarnackFlows.Geometry.EvolutionEqs

/-!
# Gauss maps of hypersurfaces in quadrics

The original position is X and the polar position is Z. The squared length τ
of Z is 1 on the sphere and de Sitter space, and −1 on hyperbolic space. We work with the ambient bilinear
form in either signature. The geometric input from Gerhardt in §4 is
the smooth polar family with normal X. The Gauss formula of the ambient
quadric applies to every smooth field along the polar immersion. There
is no prescribed tangential velocity in the definition of a polar pair.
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
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Extrinsic realization of the polar immersion in a unit quadric. -/
structure PolarPair (P : SpacelikeFamily I M gN) (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] where
  τ : ℝ
  hτ : τ ^ 2 = 1
  B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ
  X : M × ℝ → A
  Z : M × ℝ → A
  J : ∀ q : M × ℝ, TangentSpace IN (P.x q) →ₗ[ℝ] A
  hX : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ X
  hZ : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ,A) ∞ Z
  unit : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → B (Z q) (Z q) = τ
  normal : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → J q (P.ν q) = X q
  orthogonal : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ∀ u, B (J q u) (Z q) = 0
  isometry : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ∀ u v, B (J q u) (J q v) = gN (P.x q) u v
  tangent : ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ∀ w : TangentSpace (I.prod 𝓘(ℝ)) q,
    mvfderiv (I.prod 𝓘(ℝ)) Z q w = J q (mfderiv (I.prod 𝓘(ℝ)) IN P.x q w)
  gauss : ∀ (Y : ∀ q : M × ℝ, TangentSpace IN (P.x q)),
    ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun q => TotalSpace.mk' EN (P.x q) (Y q)) →
    ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ∀ w : TangentSpace (I.prod 𝓘(ℝ)) q,
    mvfderiv (I.prod 𝓘(ℝ)) (fun r => J r (Y r)) q w =
      J q (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) P.x Y q w) -
        (τ * gN (P.x q) (Y q) (mfderiv (I.prod 𝓘(ℝ)) IN P.x q w)) • Z q

namespace PolarPair

variable {P : SpacelikeFamily I M gN} (D : PolarPair P A)

/-- The standard motion (4.3) with signed speed −P.f and original normal Z of squared length τ. -/
def Evolves : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T →
    mvfderiv (I.prod 𝓘(ℝ)) D.X q (dtField I q) = (D.τ * P.f q.1 q.2) • D.Z q

def dX (q : M × ℝ) (v : TangentSpace I q.1) : A :=
  mvfderiv (I.prod 𝓘(ℝ)) D.X q (v, (0 : ℝ))

def dZ (q : M × ℝ) (v : TangentSpace I q.1) : A :=
  mvfderiv (I.prod 𝓘(ℝ)) D.Z q (v, (0 : ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem gauss_normal {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (w : TangentSpace (I.prod 𝓘(ℝ)) q) :
    mvfderiv (I.prod 𝓘(ℝ)) D.X q w =
      D.J q (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) P.x P.ν q w) -
        (D.τ * gN (P.x q) (P.ν q) (mfderiv (I.prod 𝓘(ℝ)) IN P.x q w)) • D.Z q := by
  have hm : ∀ᶠ r : M × ℝ in 𝓝 q, r.2 ∈ Ioo 0 P.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)
  have he : (fun r => D.J r (P.ν r)) =ᶠ[𝓝 q] D.X := hm.mono D.normal
  rw [← he.mvfderiv_eq]
  exact D.gauss P.ν P.hν_sm q hq w

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem normal_components (he : D.Evolves) {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T) :
    gN (P.x q) (P.ν q) (P.xdot q) = -P.f q.1 q.2 ∧ P.Dt P.ν q = 0 := by
  have h := D.gauss_normal hq (dtField I q)
  rw [he q hq] at h
  change (D.τ * P.f q.1 q.2) • D.Z q = D.J q (P.Dt P.ν q) -
    (D.τ * gN (P.x q) (P.ν q) (P.xdot q)) • D.Z q at h
  have hc := congrArg (fun a => D.B a (D.Z q)) h
  have hτ (a : ℝ) : D.τ * a * D.τ = a := by rw [show D.τ * a * D.τ = D.τ ^ 2 * a by ring, D.hτ, one_mul]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.unit q hq, D.orthogonal q hq, hτ] at hc
  have hs : gN (P.x q) (P.ν q) (P.xdot q) = -P.f q.1 q.2 := by linarith
  refine ⟨hs, ?_⟩
  rw [hs, mul_neg, neg_smul, sub_neg_eq_add] at h
  have hv : D.J q (P.Dt P.ν q) = 0 := add_right_cancel (h.symm.trans (zero_add _).symm)
  apply (gN.isStrong.flatEquiv (P.x q)).injective
  apply ContinuousLinearMap.ext
  intro u
  change gN (P.x q) (P.Dt P.ν q) u = gN (P.x q) 0 u
  rw [← D.isometry q hq, hv, map_zero, map_zero]
  rfl

omit [BoundarylessManifold I M] [T2Space N] in
/-- The polar velocity in (4.4) follows from (4.3) and the Gauss formula. -/
theorem equation_4_4 (he : D.Evolves) {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T) :
    P.xdot q = (-P.σ * P.f q.1 q.2) • P.ν q - P.dx q (P.V_field q.1 q.2) :=
  P.normal_static_of_parallel (fun _ hr => (D.normal_components he hr).1)
    hq (D.normal_components he hq).2

def flow (he : D.Evolves) : NormalStaticFlow I M gN where
  toSpacelikeFamily := P
  hflow := fun _ hq => D.equation_4_4 he hq

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem dX_eq {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T) (v : TangentSpace I q.1) :
    D.dX q v = D.J q (P.Dx P.ν q v) := by
  unfold dX
  rw [D.gauss_normal hq (v, (0 : ℝ)), P.hν_orth q hq v, mul_zero, zero_smul, sub_zero]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem dZ_eq {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T) (v : TangentSpace I q.1) :
    D.dZ q v = D.J q (P.dx q v) := D.tangent q hq _

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem fundamental_form {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v w : TangentSpace I q.1) : D.B (D.dX q v) (D.dZ q w) = P.h q v w := by
  rw [D.dX_eq hq, D.dZ_eq hq, D.isometry q hq]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Quadric and normal equations for the original immersion. -/
theorem position_eq {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T) :
    D.B (D.X q) (D.X q) = P.σ ∧ D.B (D.X q) (D.Z q) = 0 := by
  rw [← D.normal q hq, D.isometry q hq, P.hν_unit q hq, D.orthogonal q hq]
  exact ⟨rfl, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem tangent_orthogonal {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v : TangentSpace I q.1) :
    D.B (D.dX q v) (D.X q) = 0 ∧ D.B (D.dX q v) (D.Z q) = 0 ∧
    D.B (D.dZ q v) (D.X q) = 0 ∧ D.B (D.dZ q v) (D.Z q) = 0 := by
  rw [D.dX_eq hq, D.dZ_eq hq, ← D.normal q hq, D.isometry q hq, D.isometry q hq,
    D.orthogonal q hq, D.orthogonal q hq, P.gN_Dx_nu_nu hq,
    gN.apply_comm (P.x q) (P.dx q v) (P.ν q)]
  exact ⟨rfl, rfl, P.hν_orth q hq v, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem polar_metric {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v w : TangentSpace I q.1) :
    D.B (D.dZ q v) (D.dZ q w) = P.gMetric q.2 hq q.1 v w := by
  rw [D.dZ_eq hq, D.dZ_eq hq, D.isometry q hq]
  exact (P.hgMetric_eq _ hq _ v w).symm

/-- The polar Weingarten operator only uses the geometry of the time slice. -/
def _root_.HarnackFlows.SpacelikeFamily.shape (S : SpacelikeFamily I M gN)
    (q : M × ℝ) (v : TangentSpace I q.1) := S.tanProj q (S.Dx S.ν q v)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem weingarten_static {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v : TangentSpace I q.1) : D.dX q v = D.dZ q (P.shape q v) := by
  have hd := P.htanProj_decomp q hq (P.Dx P.ν q v)
  rw [P.gN_Dx_nu_nu hq, mul_zero, zero_smul, add_zero] at hd
  rw [D.dX_eq hq, D.dZ_eq hq]
  exact congrArg (D.J q) hd

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- The first fundamental form of the original immersion is the third
fundamental form of its polar. -/
theorem original_metric {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v w : TangentSpace I q.1) :
    D.B (D.dX q v) (D.dX q w) = P.gMetric q.2 hq q.1 (P.shape q v) (P.shape q w) := by
  rw [D.weingarten_static hq, D.weingarten_static hq, D.polar_metric hq]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem original_pos {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v : TangentSpace I q.1) (hv : v ≠ 0) : 0 < D.B (D.dX q v) (D.dX q v) := by
  rw [D.original_metric hq]
  apply P.hg_pos
  intro hz
  have hh : 0 < P.h q v v := P.hh_pos q hq v hv
  rw [← D.fundamental_form hq, D.weingarten_static hq, D.polar_metric hq, hz, map_zero] at hh
  exact (lt_irrefl (0 : ℝ)) hh

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem reciprocal_static {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v : TangentSpace I q.1) {k : ℝ} (hk : 0 < k)
    (hv : P.shape q v = k • v) : D.dZ q v = k⁻¹ • D.dX q v := by
  rw [D.weingarten_static hq, hv, D.dZ_eq hq, D.dZ_eq hq]
  rw [P.dx_smul, map_smul, inv_smul_smul₀ hk.ne']

omit [BoundarylessManifold I M] [T2Space N] in
/-- The two Weingarten maps are inverses in the common parameters. -/
theorem weingarten (he : D.Evolves) {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v : TangentSpace I q.1) : D.dX q v = D.dZ q ((D.flow he).W q v) :=
  D.weingarten_static hq v

omit [BoundarylessManifold I M] [T2Space N] in
theorem reciprocal (he : D.Evolves) {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    (v : TangentSpace I q.1) {k : ℝ} (hk : 0 < k)
    (hv : (D.flow he).W q v = k • v) : D.dZ q v = k⁻¹ • D.dX q v :=
  D.reciprocal_static hq v hk hv

omit [BoundarylessManifold I M] [T2Space N] in
/-- For a polar pair the two equations of motion are equivalent.
In particular the argument also applies with de Sitter space as
the original ambient quadric, when τ = −1. -/
theorem evolves_iff :
    D.Evolves ↔ ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T →
      P.xdot q = (-P.σ * P.f q.1 q.2) • P.ν q - P.dx q (P.V_field q.1 q.2) := by
  refine ⟨fun he _ hq => D.equation_4_4 he hq, ?_⟩
  intro h q hq
  let L : NormalStaticFlow I M gN := ⟨P, h⟩
  have ht : P.Dt P.ν q = 0 := L.lemma_3_2_eq_3_5 hq
  have hn : gN (P.x q) (P.ν q) (P.xdot q) = -P.f q.1 q.2 := by
    rw [h q hq, map_sub, map_smul, smul_eq_mul, P.hν_unit q hq]
    have hz : gN (P.x q) (P.ν q) (P.dx q (P.V_field q.1 q.2)) = 0 :=
      P.hν_orth q hq _
    rw [hz, sub_zero, show -P.σ * P.f q.1 q.2 * P.σ = -(P.σ ^ 2) * P.f q.1 q.2 by ring,
      P.hσ, neg_one_mul]
  rw [D.gauss_normal hq]
  change D.J q (P.Dt P.ν q) - (D.τ * gN (P.x q) (P.ν q) (P.xdot q)) • D.Z q = _
  rw [ht, map_zero, hn, mul_neg, neg_smul, sub_neg_eq_add, zero_add]

omit [BoundarylessManifold I M] [T2Space N] in
/-- The polar Gauss equation in the flat vector space. The signs in front
of X and Z record the squared lengths of the two normals. -/
theorem polar_gauss (he : D.Evolves) {q : M × ℝ} (hq : q.2 ∈ Ioo 0 P.T)
    {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (v : TangentSpace I q.1) :
    mvfderiv (I.prod 𝓘(ℝ)) (fun r => D.dZ r (Y r.1)) q (v, (0 : ℝ)) =
      D.dZ q ((D.flow he).cov q.2 hq Y q.1 v) -
        (P.σ * P.h q v (Y q.1)) • D.X q -
        (D.τ * P.gMetric q.2 hq q.1 v (Y q.1)) • D.Z q := by
  have hm : ∀ᶠ r : M × ℝ in 𝓝 q, r.2 ∈ Ioo 0 P.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)
  have heq : (fun r => D.dZ r (Y r.1)) =ᶠ[𝓝 q] fun r => D.J r (P.dx r (Y r.1)) :=
    hm.mono fun _ hr => D.dZ_eq hr _
  have hg : P.Dx (fun r => P.dx r (Y r.1)) q v =
      P.dx q ((D.flow he).cov q.2 hq Y q.1 v) - (P.σ * P.h q v (Y q.1)) • P.ν q :=
    (D.flow he).gauss_formula hq hY v
  have hmet : gN (P.x q) (P.dx q (Y q.1)) (P.dx q v) =
      P.gMetric q.2 hq q.1 v (Y q.1) := by
    rw [gN.apply_comm]
    exact (P.hgMetric_eq _ hq _ _ _).symm
  rw [heq.mvfderiv_eq, D.gauss _ (P.contMDiff_dx_lift hY) q hq (v, (0 : ℝ))]
  change D.J q (P.Dx (fun r => P.dx r (Y r.1)) q v) -
    (D.τ * gN (P.x q) (P.dx q (Y q.1)) (P.dx q v)) • D.Z q = _
  rw [hg, map_sub, map_smul, D.normal q hq, hmet, D.dZ_eq hq]

end PolarPair
end HarnackFlows
