import HarnackFlows.Curvature.DualOperator
import HarnackFlows.Geometry.GaussMap
import HarnackFlows.Harnack.MainTheorems

/-!
# Pseudo-Harnack inequalities in the sphere and hyperbolic space

For the speed −F^p of (4.3), the polar speed in (4.4) is G^(-p),
where G(μ) = 1/F(1/μ). We construct the operator G from F, check all
speed assumptions, and derive the bounds in Theorems 5.6 and 5.9
from Theorems 5.5 and 5.7 in the same parameters.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows
variable {n : ℕ}

/-- The assumptions on the curvature function in Theorem 1.9. -/
structure InverseConvexSpeed (F : OperatorCurvatureFn n (posCone n)) : Prop where
  pos : ∀ κ ∈ posCone n, 0 < F.Φ κ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ
  convex : ConvexOn ℝ (posCone n) F.dualΦ

variable {F G : OperatorCurvatureFn n (posCone n)}

namespace InverseConvexSpeed
variable (hF : InverseConvexSpeed F) (hG : ∀ κ ∈ posCone n, G.Φ κ = F.dualΦ κ)
include hF hG

theorem dual_pos (μ : Fin n → ℝ) (hμ : μ ∈ posCone n) : 0 < G.Φ μ := by
  rw [hG μ hμ, OperatorCurvatureFn.dualΦ]
  exact inv_pos.mpr (hF.pos _ (fun i => inv_pos.mpr (hμ i)))

theorem dual_mono (μ : Fin n → ℝ) (hμ : μ ∈ posCone n) (i : Fin n) :
    0 < fderiv ℝ G.Φ μ (Pi.single i 1) := by
  let κ := fun j => (μ j)⁻¹
  have hk : κ ∈ posCone n := fun j => inv_pos.mpr (hμ j)
  have he : G.Φ =ᶠ[𝓝 μ] F.dualΦ := (isOpen_posCone n).eventually_mem hμ |>.mono hG
  have hd := F.fderiv_dualΦ_single hk hk (hF.pos _ hk).ne' i
  have hi : (fun a => (κ a)⁻¹) = μ := by ext; simp [κ]
  dsimp only at hd
  rw [hi] at hd
  rw [he.fderiv_eq, hd]
  exact mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr (hF.pos _ hk))) (hF.mono _ hk i))
    (sq_pos_of_pos (hk i))

theorem dual_hom (μ : Fin n → ℝ) (hμ : μ ∈ posCone n) (r : ℝ) (hr : 0 < r) :
    G.Φ (r • μ) = r * G.Φ μ := by
  have hrμ : r • μ ∈ posCone n := fun i => mul_pos hr (hμ i)
  have hi : (fun i => ((r • μ) i)⁻¹) = r⁻¹ • (fun i => (μ i)⁻¹) := by
    ext i
    simp [mul_comm]
  rw [hG _ hrμ, hG _ hμ, OperatorCurvatureFn.dualΦ, OperatorCurvatureFn.dualΦ,
    hi, hF.hom _ (fun i => inv_pos.mpr (hμ i)) _ (inv_pos.mpr hr)]
  simp [mul_comm]

theorem dual_convex : ConvexOn ℝ (posCone n) G.Φ := by
  refine ⟨convex_posCone _, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [hG _ (convex_posCone n hx hy ha hb hab), hG x hx, hG y hy]
  exact hF.convex.2 hx hy ha hb hab

end InverseConvexSpeed


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Evaluation in any frame from the list of eigenvalues. -/
theorem OperatorCurvatureFn.spectral_value {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : OperatorCurvatureFn n (posCone n)) (W : V →ₗ[ℝ] V)
    (b e : Module.Basis (Fin n) ℝ V) (μ : Fin n → ℝ)
    (he : ∀ i, W (e i) = μ i • e i) :
    G.val (LinearMap.toMatrix b b W) = G.Φ μ := by
  have hd : LinearMap.toMatrix e e W = Matrix.diagonal μ := by
    ext i j
    simp only [LinearMap.toMatrix_apply, he, map_smul, smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  have hc : LinearMap.toMatrix b b W =
      b.toMatrix e * LinearMap.toMatrix e e W * e.toMatrix b := by
    calc LinearMap.toMatrix b b W
        = LinearMap.toMatrix b b (LinearMap.id.comp (W.comp LinearMap.id)) := by simp
      _ = LinearMap.toMatrix e b LinearMap.id *
            LinearMap.toMatrix b e (W.comp LinearMap.id) := LinearMap.toMatrix_comp b e b _ _
      _ = _ := by
          rw [LinearMap.toMatrix_comp b e e W LinearMap.id,
            LinearMap.toMatrix_id_eq_basis_toMatrix, LinearMap.toMatrix_id_eq_basis_toMatrix,
            Matrix.mul_assoc]
  rw [hc, G.val_conj _ _ _ (Module.Basis.toMatrix_mul_toMatrix_flip e b)
    (Module.Basis.toMatrix_mul_toMatrix_flip b e), hd, G.val_diagonal]

namespace PolarPair

variable {P : SpacelikeFamily I M gN} (D : PolarPair P A)

/-- Evaluate the speed in a principal frame of the original immersion.
Here P.f is the positive expansion rate. -/
def HasSpeed (F : OperatorCurvatureFn n (posCone n)) (p : ℝ) : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T →
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I q.1)) (κ : Fin n → ℝ), κ ∈ posCone n →
      (∀ i, D.dZ q (e i) = κ i • D.dX q (e i)) → P.f q.1 q.2 = F.Φ κ ^ p

/-- The weaker, non-strict bound suffices in the hyperbolic case. -/
def Horoconvex : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 P.T → ∀ v : TangentSpace I q.1, v ≠ 0 →
    ∀ k : ℝ, D.dZ q v = k • D.dX q v → 1 ≤ k

omit [BoundarylessManifold I M] [T2Space N] in
theorem dual_bound (he : D.Evolves) (hh : D.Horoconvex) (hn : Module.finrank ℝ E = n)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) (v : TangentSpace I y) :
    (D.flow he).h (y,t) v v ≤ P.gMetric t ht y v v := by
  let L := D.flow he
  obtain ⟨e, μ, hμ, ho, hw⟩ := L.exists_orthonormal_eigenbasis_W hn (p := (y,t)) ht
  have hle : ∀ i, μ i ≤ 1 := fun i => by
    have hi := hh (y,t) ht (e i) (e.ne_zero i) _ (D.reciprocal he ht _ (hμ i) (hw i))
    simpa using (le_inv_comm₀ zero_lt_one (hμ i)).mp hi
  change L.h (y,t) v v ≤ L.gMetric t ht y v v
  rw [← L.g_W_eq_h (p := (y,t)) ht, L.g_W_symm (p := (y,t)) ht, L.g_norm_sq_ge_coord_sq (p := (y,t)) ht e ho v]
  have hv := (e.sum_repr v).symm
  have hrepr : ∀ i, e.repr v i = L.gMetric t ht y (e i) v := by
    intro i
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, ho, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  nth_rw 1 [hv]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr i,
    ← L.g_W_symm (p := (y,t)) ht, hw i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hle i)) (sq_nonneg (L.gMetric t ht y (e i) v))]

variable {p : ℝ}

/-- The flow (4.4) with curvature function G, exponent −p and unit weights. -/
def dualFlow (he : D.Evolves) (hsp : D.HasSpeed F p) (hF : InverseConvexSpeed F)
    (hn : Module.finrank ℝ E = n) (hp : p < 0)
    (hG : ∀ κ ∈ posCone n, G.Φ κ = F.dualΦ κ) :
    CurvatureSpeedFlow I M gN n where
  toNormalStaticFlow := D.flow he
  hn := hn
  F := G
  hF_pos := hF.dual_pos hG
  hF_mono := hF.dual_mono hG
  hF_hom := hF.dual_hom hG
  p_exp := -p
  hp_ne := (neg_pos.mpr hp).ne'
  φ := fun _ => 1
  s_fn := fun _ => 0
  hφ_sm := fun _ _ => contDiffAt_const
  hs_sm := contMDiff_const
  hφ_pos := fun _ _ => one_pos
  ψ := fun _ => 1
  hψ_sm := contMDiff_const
  hψ_pos := fun _ => one_pos
  hf_eq := by
    intro y t ht B W
    obtain ⟨e, μ, hμ, _, hw⟩ :=
      (D.flow he).exists_orthonormal_eigenbasis_W hn (p := (y,t)) ht
    let κ := fun i => (μ i)⁻¹
    have hk : κ ∈ posCone n := fun i => inv_pos.mpr (hμ i)
    have h := hsp (y,t) ht e κ hk (fun i => D.reciprocal he (q := (y,t)) ht _ (hμ i) (hw i))
    rw [realSgn_pos_of_pos (neg_pos.mpr hp), one_mul, one_mul, one_mul,
      G.spectral_value W B e μ hw, hG μ hμ, OperatorCurvatureFn.dualΦ,
      Real.inv_rpow (hF.pos κ hk).le, Real.rpow_neg (hF.pos κ hk).le, inv_inv]
    exact h
  hRm_grad_weight := by
    intro q hq
    simp only [one_mul, mvfderiv_const, NormalStaticFlow.gSharp, NormalStaticFlow.WInv,
      NormalStaticFlow.gTildeSharp, map_zero, smul_zero, NormalStaticFlow.dx_zero]
    unfold nondegRm
    simp

/-- Theorem 1.9 in the two ambient signatures, with P.f = F^p.
The negative of P.f is the signed speed of (4.3). -/
theorem theorem_1_9 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hc : HasConstSectCurv gN 1) (hs : P.σ = 1 ∨ (P.σ = -1 ∧ D.Horoconvex))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
    0 ≤ deriv (P.f y) t + (p / ((p - 1) * t)) * P.f y t := by
  obtain ⟨G, hG⟩ := F.exists_dual hF.pos
  let L := D.dualFlow he hsp hF hn hp hG
  have ha : 0 < L.p_exp := neg_pos.mpr hp
  have hb : L.p_exp ≤ 1 := show -p ≤ 1 by linarith
  have hi : 0 ≤ deriv (L.f y) t + (L.p_exp / ((L.p_exp + 1) * t)) * L.f y t := by
    rcases hs with hs | ⟨hs, hh⟩
    · exact L.theorem_1_7_i_speed_form hc hs ha hb rfl (hF.dual_convex hG) y t ht
    · exact L.theorem_1_7_ii_speed_form hc hs ha hb rfl (hF.dual_convex hG)
        (D.dual_bound he hh hn) y t ht
  have hratio : L.p_exp / ((L.p_exp + 1) * t) = p / ((p - 1) * t) := by
    change -p / ((-p + 1) * t) = _
    rw [show -p + 1 = -(p - 1) by ring, neg_mul, neg_div_neg_eq]
  rw [hratio] at hi
  exact hi

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private theorem weighted_speed {a : ℝ} (y : M) {t : ℝ} (ht : t ∈ Ioo 0 P.T)
    (h : 0 ≤ deriv (P.f y) t + (a / t) * P.f y t) :
    deriv (fun s => -P.f y s * s ^ a) t ≤ 0 := by
  have hf : DifferentiableAt ℝ (P.f y) t := by
    have hh := (P.hf_sm.mdifferentiable (by simp) (y,t)).comp t
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    exact mdifferentiableAt_iff_differentiableAt.mp hh
  have hpow := Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.1.ne')
  refine le_trans (le_of_eq (hf.hasDerivAt.neg.mul hpow).deriv) ?_
  rw [Real.rpow_sub_one ht.1.ne', Pi.neg_apply]
  have hh := mul_nonneg h (Real.rpow_pos_of_pos ht.1 a).le
  apply le_of_eq_of_le _ (neg_nonpos.mpr hh)
  ring

theorem theorem_5_6 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hc : HasConstSectCurv gN 1) (hs : P.σ = 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
    deriv (fun s => -P.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  apply weighted_speed y ht
  rw [div_div]
  exact D.theorem_1_9 he hsp hF hn hp₁ hp hc (Or.inl hs) y t ht

theorem theorem_5_9 [CompactSpace M] (he : D.Evolves) (hsp : D.HasSpeed F p)
    (hF : InverseConvexSpeed F) (hn : Module.finrank ℝ E = n) (hp₁ : -1 ≤ p) (hp : p < 0)
    (hc : HasConstSectCurv gN 1) (hs : P.σ = -1) (hh : D.Horoconvex)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
    deriv (fun s => -P.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  apply weighted_speed y ht
  rw [div_div]
  exact D.theorem_1_9 he hsp hF hn hp₁ hp hc (Or.inr ⟨hs, hh⟩) y t ht

end PolarPair
end HarnackFlows
