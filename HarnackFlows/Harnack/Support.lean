import HarnackFlows.Harnack.Standard
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# The signed support function in Theorem 1.1

The paper uses s = σ⟨x,ν⟩ in both signatures. In normal-static coordinates
the time derivative of ⟨x,ν⟩ equals −f. Replacing the argument of φ by
σ times that argument and using ⟨x,ν⟩ as variable leaves the speed unchanged.
The first derivative condition becomes σφ′ ≤ 0, and σ² = 1 leaves the
second derivative condition unchanged.
-/

open Bundle Filter Set Topology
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

/-- A position vector along the immersion in affine space. Only its covariant
time derivative is needed for the evolution of the support function. -/
structure Position (fl : NormalStaticFlow I M gN) where
  X : ∀ p : M × ℝ, TangentSpace IN (fl.x p)
  smooth : ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞
    (fun p => TotalSpace.mk' EN (fl.x p) (X p))
  velocity : ∀ p : M × ℝ, p.2 ∈ Ioo 0 fl.T → fl.Dt X p = fl.xdot p

namespace Position

variable {fl : NormalStaticFlow I M gN} (x : fl.Position)

/-- The support convention of Theorem 1.1. -/
def support (p : M × ℝ) : ℝ := fl.σ * gN (fl.x p) (x.X p) (fl.ν p)

omit [BoundarylessManifold I M] [T2Space N] in
theorem pairing_deriv {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    deriv (fun s => gN (fl.x (p.1,s)) (x.X (p.1,s)) (fl.ν (p.1,s))) p.2 =
      -fl.f p.1 p.2 := by
  have hd := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (x.smooth.mdifferentiable (by simp) p) (fl.hν_sm.mdifferentiable (by simp) p) (dtField I p)
  have hm := nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (x.smooth.mdifferentiable (by simp) p) (fl.hν_sm.mdifferentiable (by simp) p)
  rw [mvfderiv_prod_dtField I hm] at hd
  change deriv (fun s => gN (fl.x (p.1,s)) (x.X (p.1,s)) (fl.ν (p.1,s))) p.2 =
    gN (fl.x p) (fl.Dt x.X p) (fl.ν p) + gN (fl.x p) (x.X p) (fl.Dt fl.ν p) at hd
  rw [hd, x.velocity p hp, fl.lemma_3_2_eq_3_5 hp, map_zero, add_zero, fl.gN_xdot_ν hp]

omit [BoundarylessManifold I M] [T2Space N] in
/-- In particular, s increases at rate f for σ = −1. -/
theorem support_deriv {p : M × ℝ} (hp : p.2 ∈ Ioo 0 fl.T) :
    deriv (fun s => x.support (p.1,s)) p.2 = -fl.σ * fl.f p.1 p.2 := by
  have hm := nondeg_contMDiffAt_alongMap gN (fl.hx_sm p) (x.smooth p) (fl.hν_sm p)
  have hd : DifferentiableAt ℝ
      (fun s => gN (fl.x (p.1,s)) (x.X (p.1,s)) (fl.ν (p.1,s))) p.2 :=
    (contMDiffAt_iff_contDiffAt.mp
      (hm.comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
  unfold support
  rw [deriv_const_mul _ hd, x.pairing_deriv hp, mul_neg, neg_mul]

end Position

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma sigma_twice (fl : NormalStaticFlow I M gN) (a : ℝ) : fl.σ * (fl.σ * a) = a := by
  rw [← mul_assoc, ← sq, fl.hσ, one_mul]

end NormalStaticFlow

namespace CurvatureSpeedFlow

variable {n : ℕ} (fl : CurvatureSpeedFlow I M gN n)

/-- Use the variable σs and the weight a ↦ φ(σa). The immersion, the speed
and the geometric data of the flow are unchanged. -/
def unsigned : CurvatureSpeedFlow I M gN n where
  toNormalStaticFlow := fl.toNormalStaticFlow
  hn := fl.hn
  F := fl.F
  hF_pos := fl.hF_pos
  hF_mono := fl.hF_mono
  hF_hom := fl.hF_hom
  p_exp := fl.p_exp
  hp_ne := fl.hp_ne
  φ := fun a => fl.φ (fl.σ * a)
  s_fn := fun p => fl.σ * fl.s_fn p
  hφ_sm := by
    intro p hp
    have hc : ContDiffAt ℝ ∞ fl.φ (fl.σ * (fl.σ * fl.s_fn p)) := by
      rw [fl.sigma_twice]
      exact fl.hφ_sm p hp
    exact hc.comp (fl.σ * fl.s_fn p) (contDiffAt_const.mul contDiffAt_id)
  hs_sm := contMDiff_const.mul fl.hs_sm
  hφ_pos := fun p hp => by rw [fl.sigma_twice]; exact fl.hφ_pos p hp
  ψ := fl.ψ
  hψ_sm := fl.hψ_sm
  hψ_pos := fl.hψ_pos
  hf_eq := by
    intro y t ht B W
    rw [fl.sigma_twice]
    exact fl.hf_eq y t ht
  hRm_grad_weight := by
    intro p hp
    simp only [fl.sigma_twice]
    exact fl.hRm_grad_weight p hp

omit [T2Space M] [BoundarylessManifold I M] in
lemma unsigned_weight (p : M × ℝ) :
    fl.unsigned.φ (fl.unsigned.s_fn p) = fl.φ (fl.s_fn p) :=
  congrArg fl.φ (fl.sigma_twice _)

omit [T2Space M] [BoundarylessManifold I M] in
lemma unsigned_weight_deriv (p : M × ℝ) :
    deriv fl.unsigned.φ (fl.unsigned.s_fn p) = fl.σ * deriv fl.φ (fl.s_fn p) := by
  change deriv (fun a => fl.φ (fl.σ * a)) (fl.σ * fl.s_fn p) = _
  rw [deriv_comp_mul_left, smul_eq_mul, fl.sigma_twice]

omit [T2Space M] [BoundarylessManifold I M] in
lemma unsigned_weight_deriv2 (p : M × ℝ) :
    deriv (deriv fl.unsigned.φ) (fl.unsigned.s_fn p) = deriv (deriv fl.φ) (fl.s_fn p) := by
  have h1 : deriv fl.unsigned.φ = fun r => fl.σ * deriv fl.φ (fl.σ * r) :=
    funext (deriv_comp_mul_left fl.σ fl.φ)
  rw [h1]
  change deriv (fun r => fl.σ * deriv fl.φ (fl.σ * r)) (fl.σ * fl.s_fn p) = _
  rw [deriv_const_mul_field (v := fun r => deriv fl.φ (fl.σ * r)), deriv_comp_mul_left,
    smul_eq_mul, fl.sigma_twice, fl.sigma_twice]

omit [BoundarylessManifold I M] in
/-- The two sign changes cancel in the evolution of the unsigned variable. -/
lemma unsigned_s_deriv (x : fl.toNormalStaticFlow.Position)
    (hs : ∀ p : M × ℝ, p.2 ∈ Ioo 0 fl.T → fl.s_fn p = x.support p)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T) :
    deriv (fun r => fl.unsigned.s_fn (y,r)) t = -fl.f y t := by
  have he : (fun r => fl.unsigned.s_fn (y,r)) =ᶠ[𝓝 t]
      fun r => gN (fl.x (y,r)) (x.X (y,r)) (fl.ν (y,r)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    change fl.σ * fl.s_fn (y,r) = _
    rw [hs (y,r) hr, NormalStaticFlow.Position.support, fl.sigma_twice]
  exact he.deriv_eq.trans (x.pairing_deriv (p := (y,t)) ht)

/-- Theorem 1.1 and (1.4) with the paper's support s = σ⟨x,ν⟩ for both
Euclidean and Minkowski space. The same compact representatives give the
standard parametrization and allow application of the maximum principle. -/
theorem theorem_1_1_signed_support (hflat : IsFlatMetric gN)
    {K : Set M} (hK : fl.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 fl.T)
    (x : fl.toNormalStaticFlow.Position)
    (hsupport : ∀ p : M × ℝ, p.2 ∈ Ioo 0 fl.T → fl.s_fn p = x.support p)
    (hφ_anti : ∀ y : M, ∀ t ∈ Ioo 0 fl.T, fl.σ * deriv fl.φ (fl.s_fn (y, t)) ≤ 0)
    (hφ_cond : ∀ y : M, ∀ t ∈ Ioo 0 fl.T,
      0 ≤ realSgn (fl.p_exp * (fl.p_exp + 1)) *
        (((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2 +
          deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t))))
    (hcurv : (-1 < fl.p_exp ∧ ConcaveOn ℝ (posCone n) fl.F.dualΦ) ∨
      (fl.p_exp < -1 ∧ ConvexOn ℝ (posCone n) fl.F.dualΦ)) :
    let P := hK.standardParam hs
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T),
      let Q := deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        (fl.p_exp / ((fl.p_exp + 1) * t)) * P.f y t
      if -1 < fl.p_exp then 0 ≤ Q else Q ≤ 0 := by
  refine fl.unsigned.theorem_1_1_standard hflat hK hs
    (Or.inl (fl.unsigned_s_deriv x hsupport)) ?_ ?_ hcurv
  · intro y t ht
    rw [fl.unsigned_weight_deriv]
    exact hφ_anti y t ht
  · intro y t ht
    rw [fl.unsigned_weight_deriv2, fl.unsigned_weight, fl.unsigned_weight_deriv, mul_pow, fl.hσ,
      one_mul, add_comm (_ * fl.φ _)]
    exact hφ_cond y t ht

end CurvatureSpeedFlow
end HarnackFlows
