import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.Normed

/-!
# Non-Selfadjoint Operator Curvature Functions (Section 2 & Lemma 5.1)

This file treats the operator representation in §2, differentiation in
arbitrary matrix directions, Proposition 2.9, Remark 2.10 and Lemma 5.1.
See `Bilinear` for the bilinear forms and Proposition 2.7, `Examples` for
Example 2.11, and `DualOperator` for the dual curvature function.

All derivatives are genuine Fréchet derivatives (`fderiv ℝ`) on the full space of endomorphisms
`Matrix (Fin n) (Fin n) ℝ` — including non-symmetric directions `η` arising from the normal-static
reparametrization `Ẇ = A ∘ W + Λ^♯`.
-/

open Filter Metric Set Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

/-! ## 1. Helper Lemmas for Matrix Calculus and Convexity -/

private lemma hf_clm_smul_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousConstSMul ℝ W]
    (c : ℝ) (f : V →L[ℝ] W) (x : V) :
    (c • f) x = c • f x := rfl

private lemma hf_continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  | @insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hf_continuous_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X => (1 : ℝ))
  | @insert a s ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matDet {n : ℕ} :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := by
    funext M; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine hf_continuous_sum (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ (M : Matrix (Fin n) (Fin n) ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i)
    fun σ _ => continuous_const.mul ?_
  refine hf_continuous_prod (Finset.univ : Finset (Fin n))
    (fun i (M : Matrix (Fin n) (Fin n) ℝ) => M (σ i) i) fun i _ => ?_
  exact (continuous_apply i).comp (continuous_apply (σ i))

private lemma continuous_matAdjugate {n : ℕ} :
    Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ => M.adjugate i j) =
      fun M => (M.updateRow j (Pi.single i 1)).det := by
    funext M; rw [Matrix.adjugate_apply]
  rw [heq]
  refine continuous_matDet.comp ?_
  refine continuous_pi fun a => continuous_pi fun b => ?_
  by_cases haj : a = j
  · subst haj; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne haj]; exact (continuous_apply b).comp (continuous_apply a)

private lemma continuousAt_matInv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹) W := by
  have h1 : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ => (M.det)⁻¹ • M.adjugate) W :=
    (continuous_matDet.continuousAt.inv₀ hW).smul continuous_matAdjugate.continuousAt
  have hev : (fun M : Matrix (Fin n) (Fin n) ℝ => (M.det)⁻¹ • M.adjugate) =ᶠ[𝓝 W]
      fun M => M⁻¹ := by
    have hopen : IsOpen {M : Matrix (Fin n) (Fin n) ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage continuous_matDet
    filter_upwards [hopen.mem_nhds hW] with M hM
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h1.congr hev

private lemma contDiff_matMul_pair {n : ℕ} :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => p.1 * p.2) :=
  (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := Matrix (Fin n) (Fin n) ℝ)).contDiff

/-- The positive orthant $\Gamma_+ = \{\kappa \in \mathbb{R}^n : \kappa_i > 0 \;\forall i\}$. -/
def posCone (n : ℕ) : Set (Fin n → ℝ) :=
  {κ | ∀ i, 0 < κ i}

theorem isOpen_posCone (n : ℕ) : IsOpen (posCone n) := by
  have heq : posCone n = ⋂ i : Fin n, (fun κ : Fin n → ℝ => κ i) ⁻¹' Set.Ioi 0 := by
    ext κ; simp [posCone]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

theorem convex_posCone (n : ℕ) : Convex ℝ (posCone n) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · nlinarith [hx i, hy i]

/-- Positive sign function matching the paper's `sgn(p)` for `p ≠ 0`: `+1` if `p > 0`, `-1` if `p < 0`. -/
def realSgn (p : ℝ) : ℝ :=
  if 0 < p then 1 else -1

lemma realSgn_mul_self_of_ne_zero {p : ℝ} (hp : p ≠ 0) :
    realSgn p * p = |p| := by
  unfold realSgn
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · push Not at h
    have hlt : p < 0 := lt_of_le_of_ne h hp
    rw [abs_of_neg hlt]; ring

lemma realSgn_sq (p : ℝ) : (realSgn p) ^ 2 = 1 := by
  unfold realSgn; split_ifs <;> norm_num

lemma realSgn_ne_zero (p : ℝ) : realSgn p ≠ 0 := by
  unfold realSgn; split_ifs <;> norm_num

lemma realSgn_pos_of_pos {p : ℝ} (hp : 0 < p) : realSgn p = 1 := by
  simp [realSgn, hp]

lemma realSgn_neg_of_neg {p : ℝ} (hp : p < 0) : realSgn p = -1 := by
  simp [realSgn, not_lt.mpr (le_of_lt hp)]

lemma realSgn_neg (p : ℝ) (hp : p ≠ 0) : realSgn (-p) = -realSgn p := by
  rcases lt_or_gt_of_ne hp with h | h
  · rw [realSgn_neg_of_neg h, realSgn_pos_of_pos (neg_pos.mpr h)]; ring
  · rw [realSgn_pos_of_pos h, realSgn_neg_of_neg (neg_lt_zero.mpr h)]

/-- Second directional derivative along a line `t ↦ A + t • H` at `t = 0`. -/
def secondDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (A H : E) : ℝ :=
  deriv (fun t : ℝ => fderiv ℝ f (A + t • H) H) 0

/-- For a `C^2` map `f`, `secondDirDeriv f A H = fderiv ℝ (fderiv ℝ f) A H H`. -/
theorem secondDirDeriv_eq_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {A : E} (hf : ContDiffAt ℝ 2 f A) (H : E) :
    secondDirDeriv f A H = fderiv ℝ (fderiv ℝ f) A H H := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) A :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • H) H 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const H).congr_deriv (one_smul ℝ H)
    exact h1.const_add A
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (A + t • H))
      (fderiv ℝ (fderiv ℝ f) A H) 0 :=
    hf1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have heval : HasDerivAt (fun t : ℝ => fderiv ℝ f (A + t • H) H)
      (fderiv ℝ (fderiv ℝ f) A H H) 0 := by
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ H
    exact ev.hasFDerivAt.comp_hasDerivAt 0 hcomp
  exact heval.deriv

/-- If `f` is `C^2` at `A` and convex on an open neighborhood `U` of `A`, then
`0 ≤ secondDirDeriv f A H`. -/
theorem secondDirDeriv_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} {A : E} (hA : A ∈ U)
    (hf : ContDiffAt ℝ 2 f A) (hconv : ConvexOn ℝ U f) (H : E) :
    0 ≤ secondDirDeriv f A H := by
  let g : ℝ → ℝ := fun t => f (A + t • H)
  let g' : ℝ → ℝ := fun t => fderiv ℝ f (A + t • H) H
  have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), A + t • H ∈ U := by
    have hcont : Continuous (fun t : ℝ => A + t • H) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hA)
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.mp hU_ev
  have hf_diff_ev : ∀ᶠ x in 𝓝 A, DifferentiableAt ℝ f x := by
    have h1 : ContDiffAt ℝ (1 : ℕ∞) f A := by exact_mod_cast hf.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  have hg_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
    have hcont : Continuous (fun t : ℝ => A + t • H) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (A + t • H) :=
      hcont.continuousAt.eventually (by simpa using hf_diff_ev)
    filter_upwards [hpre] with t ht
    have hline : HasDerivAt (fun s : ℝ => A + s • H) H t := by
      have h1 : HasDerivAt (fun s : ℝ => s • H) H t :=
        ((hasDerivAt_id t).smul_const H).congr_deriv (one_smul ℝ H)
      exact h1.const_add A
    exact ht.hasFDerivAt.comp_hasDerivAt t hline
  obtain ⟨r₂, hr₂_pos, hr₂_mem⟩ := Metric.eventually_nhds_iff.mp hg_diff_ev
  let δ : ℝ := min r r₂
  have hδ_pos : 0 < δ := lt_min hr_pos hr₂_pos
  have hg_conv : ConvexOn ℝ (Set.Ioo (-δ) δ) g := by
    refine ⟨convex_Ioo (-δ) δ, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
    have h1 : A + t₁ • H ∈ U := hr_mem (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left r r₂)) ht₁.1,
        lt_of_lt_of_le ht₁.2 (min_le_left r r₂)⟩)
    have h2 : A + t₂ • H ∈ U := hr_mem (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left r r₂)) ht₂.1,
        lt_of_lt_of_le ht₂.2 (min_le_left r r₂)⟩)
    have hcomb : A + (a * t₁ + b * t₂) • H = a • (A + t₁ • H) + b • (A + t₂ • H) := by
      rw [smul_add, smul_add, add_smul, mul_smul, mul_smul]
      have hA_eq : a • A + b • A = A := by rw [← add_smul, hab, one_smul]
      calc A + (a • t₁ • H + b • t₂ • H)
          = (a • A + b • A) + (a • t₁ • H + b • t₂ • H) := by rw [hA_eq]
        _ = (a • A + a • t₁ • H) + (b • A + b • t₂ • H) := by abel
    simpa only [g, smul_eq_mul, hcomb] using hconv.2 h1 h2 ha hb hab
  have hg'_mono : MonotoneOn g' (Set.Ioo (-δ) δ) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hlt1 : dist t₁ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right r r₂)) ht₁.1,
        lt_of_lt_of_le ht₁.2 (min_le_right r r₂)⟩
    have hlt2 : dist t₂ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right r r₂)) ht₂.1,
        lt_of_lt_of_le ht₂.2 (min_le_right r r₂)⟩
    have hd1 : HasDerivAt g (g' t₁) t₁ := hr₂_mem hlt1
    have hd2 : HasDerivAt g (g' t₂) t₂ := hr₂_mem hlt2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have h1 := hg_conv.le_slope_of_hasDerivAt ht₁ ht₂ hlt hd1
      have h2 := hg_conv.slope_le_of_hasDerivAt ht₁ ht₂ hlt hd2
      exact le_trans h1 h2
  have hg'_deriv : HasDerivAt g' (secondDirDeriv f A H) 0 := by
    rw [secondDirDeriv_eq_fderiv2 hf H]
    have hf1 : DifferentiableAt ℝ (fderiv ℝ f) A :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • H) H 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const H).congr_deriv (one_smul ℝ H)
      exact h1.const_add A
    have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (A + t • H))
        (fderiv ℝ (fderiv ℝ f) A H) 0 :=
      hf1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ H
    exact ev.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (g' t - g' 0) / (t - 0) := by
    have hmem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hmem] with t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
    have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨lt_trans (neg_lt_zero.mpr hδ_pos) ht.1, ht.2⟩
    have hle : g' 0 ≤ g' t := hg'_mono h0_mem ht_mem (le_of_lt ht.1)
    exact div_nonneg (sub_nonneg.mpr hle) (by linarith [ht.1])
  have htend : Tendsto (fun t : ℝ => (g' t - g' 0) / (t - 0)) (𝓝[>] 0)
      (𝓝 (secondDirDeriv f A H)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hg'_deriv).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
    have hfun : (fun t : ℝ => (g' t - g' 0) / (t - 0)) = slope g' 0 := by
      funext t; simp [slope_def_field]
    rw [hfun]; exact h
  exact ge_of_tendsto htend hslope_nn

theorem secondDirDeriv_nonpos_of_concaveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} {A : E} (hA : A ∈ U)
    (hf : ContDiffAt ℝ 2 f A) (hconc : ConcaveOn ℝ U f) (H : E) :
    secondDirDeriv f A H ≤ 0 := by
  have hconv : ConvexOn ℝ U (fun x => -f x) := hconc.neg
  have hnn := secondDirDeriv_nonneg_of_convexOn hU hA hf.neg hconv H
  have hneg : secondDirDeriv (fun x => -f x) A H = -secondDirDeriv f A H := by
    rw [secondDirDeriv_eq_fderiv2 hf.neg H, secondDirDeriv_eq_fderiv2 hf H]
    have h1 : fderiv ℝ (fun x => -f x) = -(fderiv ℝ f) := by
      ext x v; change fderiv ℝ (fun y => -f y) x v = -(fderiv ℝ f x v)
      rw [fderiv_fun_neg]; rfl
    rw [h1, fderiv_neg]
    rfl
  linarith

/-! ## 2. Power Sums $p_k(\kappa)$ and $P_k(W) = \operatorname{Tr}(W^k)$ (`Example 2.2`) -/

/-- Scalar power sum $p_k(\kappa) = \sum_{i=1}^n \kappa_i^k$. -/
def powerSumVec {n : ℕ} (k : ℕ) (κ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (κ i) ^ k

/-- Operator power sum $P_k(W) = \operatorname{Tr}(W^k)$. -/
def powerSumMat {n : ℕ} (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (W ^ k).trace

/-- Tuple of the first `m` scalar power sums `(p_1(κ), ..., p_m(κ))`. -/
def powerSumMap {n : ℕ} (m : ℕ) (κ : Fin n → ℝ) : Fin m → ℝ :=
  fun r => powerSumVec (r.val + 1) κ

/-- Tuple of the first `m` operator power sums `(P_1(W), ..., P_m(W))`. -/
def powerSumMatMap {n : ℕ} (m : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  fun r => powerSumMat (r.val + 1) W

theorem powerSumMat_diagonal {n : ℕ} (k : ℕ) (κ : Fin n → ℝ) :
    powerSumMat k (Matrix.diagonal κ) = powerSumVec k κ := by
  simp only [powerSumMat, powerSumVec, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]

theorem powerSumMatMap_diagonal {n : ℕ} (m : ℕ) (κ : Fin n → ℝ) :
    powerSumMatMap m (Matrix.diagonal κ) = powerSumMap m κ := by
  ext r; exact powerSumMat_diagonal (r.val + 1) κ

theorem powerSumVec_perm {n : ℕ} (k : ℕ) (κ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    powerSumVec k (κ ∘ σ) = powerSumVec k κ :=
  Equiv.sum_comp σ (fun i => (κ i) ^ k)

theorem powerSumMap_perm {n : ℕ} (m : ℕ) (κ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    powerSumMap m (κ ∘ σ) = powerSumMap m κ := by
  ext r; exact powerSumVec_perm (r.val + 1) κ σ

theorem matPow_conj {n : ℕ} (k : ℕ) (P Q W : Matrix (Fin n) (Fin n) ℝ)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    (P * W * Q) ^ k = P * W ^ k * Q := by
  induction k with
  | zero => simp [hPQ]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * W ^ k * Q * (P * W * Q)
        = P * W ^ k * (Q * P) * W * Q := by simp only [Matrix.mul_assoc]
      _ = P * (W ^ k * W) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem powerSumMat_conj {n : ℕ} (k : ℕ) (P Q W : Matrix (Fin n) (Fin n) ℝ)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    powerSumMat k (P * W * Q) = powerSumMat k W := by
  simp only [powerSumMat, matPow_conj k P Q W hQP hPQ]
  rw [Matrix.trace_mul_comm (P * W ^ k) Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

theorem powerSumMatMap_conj {n : ℕ} (m : ℕ) (P Q W : Matrix (Fin n) (Fin n) ℝ)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    powerSumMatMap m (P * W * Q) = powerSumMatMap m W := by
  ext r; exact powerSumMat_conj (r.val + 1) P Q W hQP hPQ

/-- `Matrix.trace` as a continuous linear map on `Matrix (Fin n) (Fin n) ℝ`. -/
def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

@[simp]
lemma traceCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    traceCLM n A = A.trace := rfl

theorem contDiff_matPow {n : ℕ} (k : ℕ) :
    ContDiff ℝ ∞ (fun W : Matrix (Fin n) (Fin n) ℝ => W ^ k) := by
  induction k with
  | zero => simp [contDiff_const]
  | succ k ih =>
    have h := contDiff_matMul_pair.comp (ih.prodMk contDiff_id)
    simpa only [Function.comp_def, pow_succ, id_eq] using h

theorem contDiff_powerSumMat {n : ℕ} (k : ℕ) :
    ContDiff ℝ ∞ (powerSumMat (n := n) k) :=
  (traceCLM n).contDiff.comp (contDiff_matPow k)

theorem contDiff_powerSumMatMap {n : ℕ} (m : ℕ) :
    ContDiff ℝ ∞ (powerSumMatMap (n := n) m) :=
  contDiff_pi.mpr fun r => contDiff_powerSumMat (r.val + 1)

theorem contDiff_powerSumVec {n : ℕ} (k : ℕ) :
    ContDiff ℝ ∞ (powerSumVec (n := n) k) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow k

theorem contDiff_powerSumMap {n : ℕ} (m : ℕ) :
    ContDiff ℝ ∞ (powerSumMap (n := n) m) :=
  contDiff_pi.mpr fun r => contDiff_powerSumVec (r.val + 1)

/-- Derivative of `t ↦ (W + t • B)^k` at `t = 0`:
`∑_{r=0}^{k-1} W^r * B * W^{k-1-r}` (for arbitrary non-commuting matrices `W, B`). -/
theorem hasDerivAt_matPow_add_smul {n : ℕ} (k : ℕ) (W B : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (W + t • B) ^ k)
      (∑ r ∈ Finset.range k, W ^ r * B * W ^ (k - 1 - r)) 0 := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  | succ k ih =>
    have hlin : HasDerivAt (fun t : ℝ => W + t • B) B 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • B) B 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const B).congr_deriv (one_smul ℝ B)
      exact h1.const_add W
    have hmul := ih.fun_mul hlin
    simp only [zero_smul, add_zero] at hmul
    convert hmul using 1
    · funext t; rw [pow_succ]
    · rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hexp : k - r = (k - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      simp only [Matrix.mul_assoc]

/-- Exact Fréchet derivative of `P_k(W) = Tr(W^k)` in ANY direction `B ∈ M_n(ℝ)`:
`dP_k(W)(B) = k * Tr(W^{k-1} * B)` for `k ≥ 1`. -/
theorem fderiv_powerSumMat_apply {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (W B : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (powerSumMat k) W B = (k : ℝ) * (W ^ (k - 1) * B).trace := by
  have hdiff : DifferentiableAt ℝ (powerSumMat k) W :=
    (contDiff_powerSumMat k).differentiable (by simp) W
  have hline : HasDerivAt (fun t : ℝ => W + t • B) B 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • B) B 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const B).congr_deriv (one_smul ℝ B)
    exact h1.const_add W
  have hd1 : HasDerivAt (fun t : ℝ => powerSumMat k (W + t • B))
      (fderiv ℝ (powerSumMat k) W B) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hd2 : HasDerivAt (fun t : ℝ => powerSumMat k (W + t • B))
      ((∑ r ∈ Finset.range k, W ^ r * B * W ^ (k - 1 - r)).trace) 0 :=
    (traceCLM n).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_matPow_add_smul k W B)
  have heq := hd1.unique hd2
  rw [heq, Matrix.trace_sum]
  have hterm : ∀ r ∈ Finset.range k,
      (W ^ r * B * W ^ (k - 1 - r)).trace = (W ^ (k - 1) * B).trace := by
    intro r hr
    have hrk : r < k := Finset.mem_range.mp hr
    rw [Matrix.trace_mul_comm (W ^ r * B) (W ^ (k - 1 - r)), ← Matrix.mul_assoc, ← pow_add]
    have hexp : k - 1 - r + r = k - 1 := by omega
    rw [hexp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact Fréchet derivative of scalar power sum `p_k(κ)` in direction `v`:
`dp_k(κ)(v) = ∑_i k * κ_i^{k-1} * v_i`. -/
theorem fderiv_powerSumVec_apply {n : ℕ} (k : ℕ) (_hk : 1 ≤ k) (κ v : Fin n → ℝ) :
    fderiv ℝ (powerSumVec k) κ v = ∑ i : Fin n, (k : ℝ) * (κ i) ^ (k - 1) * v i := by
  have hdiff : DifferentiableAt ℝ (powerSumVec k) κ :=
    (contDiff_powerSumVec k).differentiable (by simp) κ
  have hline : HasDerivAt (fun t : ℝ => κ + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
    exact h1.const_add κ
  have hd1 : HasDerivAt (fun t : ℝ => powerSumVec k (κ + t • v))
      (fderiv ℝ (powerSumVec k) κ v) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hd2 : HasDerivAt (fun t : ℝ => powerSumVec k (κ + t • v))
      (∑ i : Fin n, (k : ℝ) * (κ i) ^ (k - 1) * v i) 0 := by
    unfold powerSumVec
    have hterm : ∀ i : Fin n, HasDerivAt (fun t : ℝ => (κ i + t * v i) ^ k)
        ((k : ℝ) * (κ i) ^ (k - 1) * v i) 0 := fun i => by
      have hi : HasDerivAt (fun t : ℝ => κ i + t * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (κ i)
      simpa using hi.fun_pow k
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum
  exact hd1.unique hd2

/-- Divided difference coefficient of `p_k'`:
`powerSumDivDiff k x y = k * ∑_{r=0}^{k-2} x^r * y^{k-2-r}` for `k ≥ 2`, and `0` for `k < 2`. -/
def powerSumDivDiff (k : ℕ) (x y : ℝ) : ℝ :=
  if k < 2 then 0 else (k : ℝ) * ∑ r ∈ Finset.range (k - 1), x ^ r * y ^ (k - 2 - r)

lemma powerSumDivDiff_comm (k : ℕ) (x y : ℝ) :
    powerSumDivDiff k x y = powerSumDivDiff k y x := by
  unfold powerSumDivDiff
  split_ifs with h
  · rfl
  · congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < k - 1 := Finset.mem_range.mp hr
    have h1 : k - 2 - (k - 1 - 1 - r) = r := by omega
    have h2 : k - 1 - 1 - r = k - 2 - r := by omega
    rw [h1, h2, mul_comm]

lemma powerSumDivDiff_self (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    powerSumDivDiff k x x = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * x ^ (k - 2) := by
  unfold powerSumDivDiff
  have hnot : ¬ k < 2 := by omega
  simp only [hnot, ↓reduceIte]
  have hterm : ∀ r ∈ Finset.range (k - 1), x ^ r * x ^ (k - 2 - r) = x ^ (k - 2) := by
    intro r hr
    have hr' : r < k - 1 := Finset.mem_range.mp hr
    rw [← pow_add]
    have hexp : r + (k - 2 - r) = k - 2 := by omega
    rw [hexp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma powerSumDivDiff_mul_sub (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) :
    (x - y) * powerSumDivDiff k x y = (k : ℝ) * x ^ (k - 1) - (k : ℝ) * y ^ (k - 1) := by
  unfold powerSumDivDiff
  by_cases h2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1; simp
  · simp only [h2, ↓reduceIte]
    have hgeom : (∑ r ∈ Finset.range (k - 1), x ^ r * y ^ (k - 1 - 1 - r)) * (x - y) =
        x ^ (k - 1) - y ^ (k - 1) :=
      geom_sum₂_mul x y (k - 1)
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at hgeom
    calc (x - y) * ((k : ℝ) * ∑ r ∈ Finset.range (k - 1), x ^ r * y ^ (k - 2 - r))
        = (k : ℝ) * ((∑ r ∈ Finset.range (k - 1), x ^ r * y ^ (k - 2 - r)) * (x - y)) := by ring
      _ = (k : ℝ) * (x ^ (k - 1) - y ^ (k - 1)) := by rw [hgeom]
      _ = (k : ℝ) * x ^ (k - 1) - (k : ℝ) * y ^ (k - 1) := by ring

/-- Exact second directional derivative of `P_k(W) = Tr(W^k)` at `D = diag(κ)` in ANY
(not necessarily symmetric!) direction `η ∈ M_n(ℝ)`:
`d²P_k(diag κ)(η, η) = ∑_{i, j} powerSumDivDiff k (κ i) (κ j) * η i j * η j i`. -/
theorem hasDerivAt_fderiv_powerSumMat_diag {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (κ : Fin n → ℝ) (η : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (powerSumMat k) (Matrix.diagonal κ + t • η) η)
      (∑ i : Fin n, ∑ j : Fin n, powerSumDivDiff k (κ i) (κ j) * η i j * η j i) 0 := by
  have hfun : (fun t : ℝ => fderiv ℝ (powerSumMat k) (Matrix.diagonal κ + t • η) η) =
      fun t : ℝ => (k : ℝ) * ((Matrix.diagonal κ + t • η) ^ (k - 1) * η).trace := by
    funext t; exact fderiv_powerSumMat_apply k hk _ η
  rw [hfun]
  by_cases h2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul, powerSumDivDiff,
      Nat.one_lt_ofNat, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) η.trace
  · have hpow := hasDerivAt_matPow_add_smul (k - 1) (Matrix.diagonal κ) η
    have hmul : HasDerivAt (fun t : ℝ => (Matrix.diagonal κ + t • η) ^ (k - 1) * η)
        ((∑ r ∈ Finset.range (k - 1),
          Matrix.diagonal κ ^ r * η * Matrix.diagonal κ ^ (k - 1 - 1 - r)) * η) 0 := by
      simpa using hpow.mul_const η
    have htr : HasDerivAt (fun t : ℝ => (k : ℝ) * ((Matrix.diagonal κ + t • η) ^ (k - 1) * η).trace)
        ((k : ℝ) * ((∑ r ∈ Finset.range (k - 1),
          Matrix.diagonal κ ^ r * η * Matrix.diagonal κ ^ (k - 1 - 1 - r)) * η).trace) 0 :=
      ((traceCLM n).hasFDerivAt.comp_hasDerivAt 0 hmul).const_mul (k : ℝ)
    convert htr using 1
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hsub : k - 1 - 1 = k - 2 := by omega
    simp only [hsub, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Pi.pow_apply]
    have hterm : ∀ r : ℕ,
        ∑ i : Fin n, ∑ x : Fin n,
          (∑ x_1 : Fin n,
            (∑ x_2 : Fin n, (if i = x_2 then (κ i) ^ r else 0) * η x_2 x_1) *
            (if x_1 = x then (κ x_1) ^ (k - 2 - r) else 0)) * η x i =
        ∑ i : Fin n, ∑ j : Fin n, (κ i) ^ r * (κ j) ^ (k - 2 - r) * η i j * η j i := by
      intro r
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs1 : ∀ x_1 : Fin n,
          ∑ x_2 : Fin n, (if i = x_2 then (κ i) ^ r else 0) * η x_2 x_1 =
          (κ i) ^ r * η i x_1 := fun x_1 => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x_2 _ hx2; simp [hx2.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [hs1]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; ring
      · intro x_1 _ hx1; simp [hx1]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp_rw [hterm]
    rw [Finset.mul_sum]
    have hswap : ∑ r ∈ Finset.range (k - 1),
          (k : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (κ i) ^ r * (κ j) ^ (k - 2 - r) * η i j * η j i =
        ∑ i : Fin n, ∑ j : Fin n,
          ((k : ℝ) * ∑ r ∈ Finset.range (k - 1), (κ i) ^ r * (κ j) ^ (k - 2 - r)) * η i j * η j i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold powerSumDivDiff
    simp [h2]

/-- Second directional derivative of scalar power sum `p_k(κ)` in direction `v`:
`d²p_k(κ)(v, v) = ∑_i powerSumDivDiff k (κ i) (κ i) * (v i)^2`. -/
theorem hasDerivAt_fderiv_powerSumVec {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (κ v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (powerSumVec k) (κ + t • v) v)
      (∑ i : Fin n, powerSumDivDiff k (κ i) (κ i) * (v i) ^ 2) 0 := by
  have hfun : (fun t : ℝ => fderiv ℝ (powerSumVec k) (κ + t • v) v) =
      fun t : ℝ => ∑ i : Fin n, (k : ℝ) * (κ i + t * v i) ^ (k - 1) * v i := by
    funext t; simp [fderiv_powerSumVec_apply k hk]
  rw [hfun]
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t : ℝ => (k : ℝ) * (κ i + t * v i) ^ (k - 1) * v i)
      (powerSumDivDiff k (κ i) (κ i) * (v i) ^ 2) 0 := fun i => by
    by_cases h2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul, powerSumDivDiff,
        Nat.one_lt_ofNat, ↓reduceIte, zero_mul]
      exact hasDerivAt_const (0 : ℝ) (v i)
    · have hk2 : 2 ≤ k := by omega
      have hi : HasDerivAt (fun t : ℝ => κ i + t * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (κ i)
      have hp := (hi.pow (k - 1)).const_mul (k : ℝ) |>.mul_const (v i)
      convert hp using 1
      rw [powerSumDivDiff_self k hk2 (κ i)]
      have hsub : k - 1 - 1 = k - 2 := by omega
      simp only [zero_mul, add_zero, hsub]
      ring
  exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i

/-! ## 3. Operator Curvature Functions $F = \rho(P_1, \dots, P_m)$ (`Theorem 2.3`, Eq. (2.5)–(2.7)) -/

/-- An associated smooth operator curvature function $F = \rho(P_1, \dots, P_m)$ (Eq. (2.5)–(2.6))
acting on endomorphisms `Matrix (Fin n) (Fin n) ℝ`, corresponding to the symmetric function
$\Phi(\kappa) = \rho(p_1(\kappa), \dots, p_m(\kappa))$ on $\Gamma \subseteq \mathbb{R}^n$. -/
structure OperatorCurvatureFn (n : ℕ) (Γ : Set (Fin n → ℝ)) where
  m : ℕ
  ρ : (Fin m → ℝ) → ℝ
  Ω_ρ : Set (Fin m → ℝ)
  isOpen_Ω_ρ : IsOpen Ω_ρ
  ρ_smooth : ContDiffOn ℝ ∞ ρ Ω_ρ
  mem_Ω_ρ : ∀ κ ∈ Γ, powerSumMap m κ ∈ Ω_ρ

namespace OperatorCurvatureFn

variable {n : ℕ} {Γ : Set (Fin n → ℝ)} (F : OperatorCurvatureFn n Γ)

/-- The symmetric eigenvalue function $\Phi(\kappa) = \rho(p_1(\kappa), \dots, p_m(\kappa))$. -/
def Φ (κ : Fin n → ℝ) : ℝ := F.ρ (powerSumMap F.m κ)

/-- The operator function $F(W) = \rho(P_1(W), \dots, P_m(W))$ on `Matrix (Fin n) (Fin n) ℝ`. -/
def val (W : Matrix (Fin n) (Fin n) ℝ) : ℝ := F.ρ (powerSumMatMap F.m W)

/-- Open domain $\Omega = P^{-1}(\Omega_\rho) \subseteq M_n(\mathbb{R})$. -/
def Ω : Set (Matrix (Fin n) (Fin n) ℝ) := (powerSumMatMap F.m) ⁻¹' F.Ω_ρ

/-- The operator gradient $F'(W) = \sum_{r=1}^m r (\partial_r \rho)(P(W)) W^{r-1} \in M_n(\mathbb{R})$. -/
def gradOp (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ r : Fin F.m,
    (((r.val + 1 : ℕ) : ℝ) * fderiv ℝ F.ρ (powerSumMatMap F.m W) (Pi.single r 1)) • W ^ r.val

/-- Off-diagonal second-derivative coefficient `q_{ij}(κ)` in Theorem 2.3 (ii), Eq. (2.7). -/
def offDiagCoeff (κ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ r : Fin F.m,
    fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) * powerSumDivDiff (r.val + 1) (κ i) (κ j)

theorem isOpen_Ω : IsOpen F.Ω :=
  F.isOpen_Ω_ρ.preimage (contDiff_powerSumMatMap F.m).continuous

theorem diag_mem_Ω {κ : Fin n → ℝ} (hκ : κ ∈ Γ) : Matrix.diagonal κ ∈ F.Ω := by
  change powerSumMatMap F.m (Matrix.diagonal κ) ∈ F.Ω_ρ
  rw [powerSumMatMap_diagonal]; exact F.mem_Ω_ρ κ hκ

theorem conj_mem_Ω {P Q W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) : P * W * Q ∈ F.Ω := by
  change powerSumMatMap F.m (P * W * Q) ∈ F.Ω_ρ
  rw [powerSumMatMap_conj F.m P Q W hQP hPQ]; exact hW

theorem val_diagonal (κ : Fin n → ℝ) : F.val (Matrix.diagonal κ) = F.Φ κ := by
  simp only [val, Φ, powerSumMatMap_diagonal]

theorem val_conj (P Q W : Matrix (Fin n) (Fin n) ℝ) (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    F.val (P * W * Q) = F.val W := by
  simp only [val, powerSumMatMap_conj F.m P Q W hQP hPQ]

theorem Φ_perm (κ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : F.Φ (κ ∘ σ) = F.Φ κ := by
  simp only [Φ, powerSumMap_perm]

theorem contDiffOn_val : ContDiffOn ℝ ∞ F.val F.Ω :=
  F.ρ_smooth.comp (contDiff_powerSumMatMap F.m).contDiffOn (fun _ h => h)

theorem contDiffAt_val {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω) :
    ContDiffAt ℝ ∞ F.val W :=
  F.contDiffOn_val.contDiffAt (F.isOpen_Ω.mem_nhds hW)

theorem contDiffAt_Φ {κ : Fin n → ℝ} (hκ : κ ∈ Γ) : ContDiffAt ℝ ∞ F.Φ κ :=
  (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds (F.mem_Ω_ρ κ hκ))).comp κ
    (contDiff_powerSumMap F.m).contDiffAt

theorem gradOp_comm (W : Matrix (Fin n) (Fin n) ℝ) :
    F.gradOp W * W = W * F.gradOp W := by
  simp only [gradOp, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← pow_succ, ← pow_succ']

theorem gradOp_conj (P Q W : Matrix (Fin n) (Fin n) ℝ) (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    F.gradOp (P * W * Q) = P * F.gradOp W * Q := by
  simp only [gradOp, powerSumMatMap_conj F.m P Q W hQP hPQ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [matPow_conj r.val P Q W hQP hPQ, Matrix.mul_smul, Matrix.smul_mul]

/-- Linear expansion of `fderiv ℝ ρ y v` in the standard coordinate basis `Pi.single r 1`. -/
lemma fderiv_pi_eq_sum {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {y : Fin m → ℝ} (v : Fin m → ℝ) :
    fderiv ℝ ρ y v = ∑ r : Fin m, v r * fderiv ℝ ρ y (Pi.single r 1) := by
  have hv : v = ∑ r : Fin m, v r • Pi.single r (1 : ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]

/-- **Theorem 2.3 (i)** (derivative on all endomorphisms):
for every `W ∈ F.Ω` and every (possibly non-symmetric!) `B ∈ M_n(ℝ)`,
`dF(W)(B) = Tr(F'(W) * B)`. -/
theorem fderiv_val_apply {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ F.val W B = (F.gradOp W * B).trace := by
  have hρ : DifferentiableAt ℝ F.ρ (powerSumMatMap F.m W) :=
    (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds hW)).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ (powerSumMatMap F.m) W :=
    (contDiff_powerSumMatMap F.m).differentiable (by simp) W
  have hcomp : fderiv ℝ F.val W B =
      fderiv ℝ F.ρ (powerSumMatMap F.m W) (fderiv ℝ (powerSumMatMap F.m) W B) := by
    change fderiv ℝ (F.ρ ∘ powerSumMatMap F.m) W B = _
    rw [fderiv_comp W hρ hP]; rfl
  have hPB : ∀ r : Fin F.m,
      fderiv ℝ (powerSumMatMap F.m) W B r = ((r.val + 1 : ℕ) : ℝ) * (W ^ r.val * B).trace := by
    intro r
    have hcomp_r : fderiv ℝ (powerSumMat (r.val + 1)) W B =
        fderiv ℝ (powerSumMatMap F.m) W B r := by
      have hproj : HasFDerivAt (fun v : Fin F.m → ℝ => v r)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r)
          (powerSumMatMap F.m W) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r).hasFDerivAt
      have h := (hproj.comp W hP.hasFDerivAt).fderiv
      exact congrArg (fun L => L B) h
    rw [← hcomp_r, fderiv_powerSumMat_apply (r.val + 1) (Nat.succ_pos _) W B, Nat.add_sub_cancel]
  rw [hcomp, fderiv_pi_eq_sum]
  simp_rw [hPB, gradOp, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Derivative of `Φ` along `v`: `dΦ(κ)(v) = ∑_i (∂_i Φ)(κ) v_i` with
`∂_i Φ(κ) = ∑_r (r+1) (∂_r ρ)(p(κ)) κ_i^r`. -/
theorem fderiv_Φ_single {κ : Fin n → ℝ} (hκ : κ ∈ Γ) (i : Fin n) :
    fderiv ℝ F.Φ κ (Pi.single i 1) =
      ∑ r : Fin F.m,
        ((r.val + 1 : ℕ) : ℝ) * fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) * (κ i) ^ r.val := by
  have hρ : DifferentiableAt ℝ F.ρ (powerSumMap F.m κ) :=
    (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds (F.mem_Ω_ρ κ hκ))).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ (powerSumMap F.m) κ :=
    (contDiff_powerSumMap F.m).differentiable (by simp) κ
  have hcomp : fderiv ℝ F.Φ κ (Pi.single i 1) =
      fderiv ℝ F.ρ (powerSumMap F.m κ) (fderiv ℝ (powerSumMap F.m) κ (Pi.single i 1)) := by
    change fderiv ℝ (F.ρ ∘ powerSumMap F.m) κ (Pi.single i 1) = _
    rw [fderiv_comp κ hρ hP]; rfl
  have hPe : ∀ r : Fin F.m,
      fderiv ℝ (powerSumMap F.m) κ (Pi.single i 1) r =
        ((r.val + 1 : ℕ) : ℝ) * (κ i) ^ r.val := by
    intro r
    have hcomp_r : fderiv ℝ (powerSumVec (r.val + 1)) κ (Pi.single i 1) =
        fderiv ℝ (powerSumMap F.m) κ (Pi.single i 1) r := by
      have hproj : HasFDerivAt (fun v : Fin F.m → ℝ => v r)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r)
          (powerSumMap F.m κ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r).hasFDerivAt
      exact congrArg (fun L => L (Pi.single i 1)) (hproj.comp κ hP.hasFDerivAt).fderiv
    rw [← hcomp_r, fderiv_powerSumVec_apply (r.val + 1) (Nat.succ_pos _) κ (Pi.single i 1),
      Nat.add_sub_cancel, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hcomp, fderiv_pi_eq_sum]
  simp_rw [hPe]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **Theorem 2.3 (i)** (simultaneous diagonalization):
at `D = diag(κ)`, `F'(diag κ) = diag(∂_1 Φ(κ), ..., ∂_n Φ(κ))`. -/
theorem gradOp_diagonal {κ : Fin n → ℝ} (hκ : κ ∈ Γ) :
    F.gradOp (Matrix.diagonal κ) = Matrix.diagonal (fun i => fderiv ℝ F.Φ κ (Pi.single i 1)) := by
  ext i j
  simp only [gradOp, powerSumMatMap_diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_pow, Pi.pow_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, fderiv_Φ_single F hκ i]
  · simp [hij]

/-- Conjugation invariance of `fderiv ℝ F.val`: `dF(P W Q)(P B Q) = dF(W)(B)`. -/
theorem fderiv_val_conj {P Q W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (B : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ F.val (P * W * Q) (P * B * Q) = fderiv ℝ F.val W B := by
  rw [F.fderiv_val_apply (F.conj_mem_Ω hW hQP hPQ), F.fderiv_val_apply hW,
    F.gradOp_conj P Q W hQP hPQ]
  calc (P * F.gradOp W * Q * (P * B * Q)).trace
      = (P * F.gradOp W * (Q * P) * B * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (P * (F.gradOp W * B) * Q).trace := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Q * (P * (F.gradOp W * B))).trace := Matrix.trace_mul_comm _ Q
    _ = ((Q * P) * (F.gradOp W * B)).trace := by simp only [Matrix.mul_assoc]
    _ = (F.gradOp W * B).trace := by rw [hQP, Matrix.one_mul]

/-- Conjugation invariance of `secondDirDeriv F.val`:
`d²F(P W Q)(P η Q, P η Q) = d²F(W)(η, η)`. -/
theorem secondDirDeriv_val_conj {P Q W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (η : Matrix (Fin n) (Fin n) ℝ) :
    secondDirDeriv F.val (P * W * Q) (P * η * Q) = secondDirDeriv F.val W η := by
  unfold secondDirDeriv
  have hev : (fun t : ℝ => fderiv ℝ F.val (P * W * Q + t • (P * η * Q)) (P * η * Q)) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ F.val (W + t • η) η) := by
    have hcont : Continuous (fun t : ℝ => W + t • η) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), W + t • η ∈ F.Ω :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using F.isOpen_Ω.mem_nhds hW)
    filter_upwards [hmem] with t ht
    have hlin : P * W * Q + t • (P * η * Q) = P * (W + t • η) * Q := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hlin]
    exact F.fderiv_val_conj ht hQP hPQ η
  exact hev.deriv_eq

/-- For `κ i ≠ κ j`, `offDiagCoeff F κ i j = (∂_i Φ(κ) - ∂_j Φ(κ)) / (κ i - κ j)`. -/
theorem offDiagCoeff_eq_div {κ : Fin n → ℝ} (hκ : κ ∈ Γ) {i j : Fin n} (hne : κ i ≠ κ j) :
    F.offDiagCoeff κ i j =
      (fderiv ℝ F.Φ κ (Pi.single i 1) - fderiv ℝ F.Φ κ (Pi.single j 1)) / (κ i - κ j) := by
  have hsub_ne : κ i - κ j ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hsub_ne, mul_comm, offDiagCoeff, fderiv_Φ_single F hκ i, fderiv_Φ_single F hκ j,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmul := powerSumDivDiff_mul_sub (r.val + 1) (Nat.succ_pos _) (κ i) (κ j)
  rw [Nat.add_sub_cancel] at hmul
  calc (κ i - κ j) * (fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
          powerSumDivDiff (r.val + 1) (κ i) (κ j))
      = fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
          ((κ i - κ j) * powerSumDivDiff (r.val + 1) (κ i) (κ j)) := by ring
    _ = fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
          (((r.val + 1 : ℕ) : ℝ) * (κ i) ^ r.val - ((r.val + 1 : ℕ) : ℝ) * (κ j) ^ r.val) := by
        rw [hmul]
    _ = ((r.val + 1 : ℕ) : ℝ) * fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) * (κ i) ^ r.val -
        ((r.val + 1 : ℕ) : ℝ) * fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) * (κ j) ^ r.val := by
        ring

/-- **Theorem 2.3 (ii) (Eq. (2.7))**:
For `κ ∈ Γ` and ANY (not necessarily symmetric!) matrix `η ∈ M_n(ℝ)`,
`d²F(diag κ)(η, η) = d²Φ(κ)(diag η, diag η) + ∑_{i ≠ j} offDiagCoeff F κ i j * η i j * η j i`. -/
theorem secondDirDeriv_val_diagonal {κ : Fin n → ℝ} (hκ : κ ∈ Γ)
    (η : Matrix (Fin n) (Fin n) ℝ) :
    secondDirDeriv F.val (Matrix.diagonal κ) η =
      secondDirDeriv F.Φ κ (Matrix.diag η) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F.offDiagCoeff κ i j * η i j * η j i := by
  let D := Matrix.diagonal κ
  let v : Fin n → ℝ := Matrix.diag η
  have hD_mem : D ∈ F.Ω := F.diag_mem_Ω hκ
  have hρ_sm : ContDiffAt ℝ 2 F.ρ (powerSumMap F.m κ) :=
    (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds (F.mem_Ω_ρ κ hκ))).of_le (by simp)
  have hρ1 : DifferentiableAt ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) :=
    (hρ_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- Helper: compute `HasDerivAt` of `t ↦ fderiv ℝ F.val (D + t • η) η` at `t = 0`.
  have hMat_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ F.val (D + t • η) η =
        ∑ r : Fin F.m,
          fderiv ℝ F.ρ (powerSumMatMap F.m (D + t • η)) (Pi.single r 1) *
            fderiv ℝ (powerSumMat (r.val + 1)) (D + t • η) η := by
    have hcont : Continuous (fun t : ℝ => D + t • η) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), D + t • η ∈ F.Ω :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using F.isOpen_Ω.mem_nhds hD_mem)
    filter_upwards [hmem] with t ht
    rw [F.fderiv_val_apply ht η, gradOp, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      fderiv_powerSumMat_apply (r.val + 1) (Nat.succ_pos _) _ η, Nat.add_sub_cancel]
    ring
  have hVec_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ F.Φ (κ + t • v) v =
        ∑ r : Fin F.m,
          fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (Pi.single r 1) *
            fderiv ℝ (powerSumVec (r.val + 1)) (κ + t • v) v := by
    have hcont : Continuous (fun t : ℝ => powerSumMap F.m (κ + t • v)) :=
      (contDiff_powerSumMap F.m).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), powerSumMap F.m (κ + t • v) ∈ F.Ω_ρ :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using F.isOpen_Ω_ρ.mem_nhds (F.mem_Ω_ρ κ hκ))
    filter_upwards [hmem] with t ht
    have hρt : DifferentiableAt ℝ F.ρ (powerSumMap F.m (κ + t • v)) :=
      (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds ht)).differentiableAt (by simp)
    have hPt : DifferentiableAt ℝ (powerSumMap F.m) (κ + t • v) :=
      (contDiff_powerSumMap F.m).differentiable (by simp) _
    have hcomp : fderiv ℝ F.Φ (κ + t • v) v =
        fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (fderiv ℝ (powerSumMap F.m) (κ + t • v) v) := by
      change fderiv ℝ (F.ρ ∘ powerSumMap F.m) (κ + t • v) v = _
      rw [fderiv_comp (κ + t • v) hρt hPt]; rfl
    rw [hcomp, fderiv_pi_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcomp_r : fderiv ℝ (powerSumVec (r.val + 1)) (κ + t • v) v =
        fderiv ℝ (powerSumMap F.m) (κ + t • v) v r := by
      have hproj : HasFDerivAt (fun w : Fin F.m → ℝ => w r)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r)
          (powerSumMap F.m (κ + t • v)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r).hasFDerivAt
      exact congrArg (fun L => L v) (hproj.comp (κ + t • v) hPt.hasFDerivAt).fderiv
    rw [← hcomp_r, mul_comm]
  -- At `t = 0`, the first-order velocity of `powerSumMatMap` and `powerSumMap` are IDENTICAL!
  let w : Fin F.m → ℝ := fun r => ((r.val + 1 : ℕ) : ℝ) * ∑ i : Fin n, (κ i) ^ r.val * v i
  have hPmat_d : HasDerivAt (fun t : ℝ => powerSumMatMap F.m (D + t • η)) w 0 := by
    rw [hasDerivAt_pi]
    intro r
    have hline : HasDerivAt (fun t : ℝ => D + t • η) η 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • η) η 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const η).congr_deriv (one_smul ℝ η)
      exact h1.const_add D
    have hdiff := (contDiff_powerSumMat (r.val + 1)).differentiable (by simp) D
    have hd := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [fderiv_powerSumMat_apply (r.val + 1) (Nat.succ_pos _) D η, Nat.add_sub_cancel] at hd
    refine hd.congr_deriv ?_
    simp only [w, D, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Pi.pow_apply, v]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hPvec_d : HasDerivAt (fun t : ℝ => powerSumMap F.m (κ + t • v)) w 0 := by
    rw [hasDerivAt_pi]
    intro r
    have hline : HasDerivAt (fun t : ℝ => κ + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
      exact h1.const_add κ
    have hdiff := (contDiff_powerSumVec (r.val + 1)).differentiable (by simp) κ
    have hd := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [fderiv_powerSumVec_apply (r.val + 1) (Nat.succ_pos _) κ v, Nat.add_sub_cancel] at hd
    refine hd.congr_deriv ?_
    simp only [w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Also `fderiv (powerSumMat (r+1)) D η = fderiv (powerSumVec (r+1)) κ v = w r`!
  have hP0_mat : ∀ r : Fin F.m, fderiv ℝ (powerSumMat (r.val + 1)) D η = w r := fun r => by
    rw [fderiv_powerSumMat_apply (r.val + 1) (Nat.succ_pos _) D η, Nat.add_sub_cancel]
    simp only [w, D, Matrix.diagonal_pow, Pi.pow_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, v]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hP0_vec : ∀ r : Fin F.m, fderiv ℝ (powerSumVec (r.val + 1)) κ v = w r := fun r => by
    rw [fderiv_powerSumVec_apply (r.val + 1) (Nat.succ_pos _) κ v, Nat.add_sub_cancel]
    simp only [w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Compute derivative of both sums at `t = 0`!
  have hderiv_mat : HasDerivAt
      (fun t : ℝ => ∑ r : Fin F.m,
        fderiv ℝ F.ρ (powerSumMatMap F.m (D + t • η)) (Pi.single r 1) *
          fderiv ℝ (powerSumMat (r.val + 1)) (D + t • η) η)
      (∑ r : Fin F.m,
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) w (Pi.single r 1) * w r +
          fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
            ∑ i : Fin n, ∑ j : Fin n, powerSumDivDiff (r.val + 1) (κ i) (κ j) * η i j * η j i)) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ F.ρ (powerSumMatMap F.m (D + t • η)) (Pi.single r 1))
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) w (Pi.single r 1)) 0 := by
      let ev : ((Fin F.m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)
      have hc := hρ1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPmat_d
        (by simp [D, powerSumMatMap_diagonal])
      exact ev.hasFDerivAt.comp_hasDerivAt 0 hc
    have h2 := hasDerivAt_fderiv_powerSumMat_diag (r.val + 1) (Nat.succ_pos _) κ η
    simpa only [zero_smul, add_zero, D, powerSumMatMap_diagonal, hP0_mat r] using h1.fun_mul h2
  have hderiv_vec : HasDerivAt
      (fun t : ℝ => ∑ r : Fin F.m,
        fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (Pi.single r 1) *
          fderiv ℝ (powerSumVec (r.val + 1)) (κ + t • v) v)
      (∑ r : Fin F.m,
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) w (Pi.single r 1) * w r +
          fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
            ∑ i : Fin n, powerSumDivDiff (r.val + 1) (κ i) (κ i) * (v i) ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (Pi.single r 1))
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) w (Pi.single r 1)) 0 := by
      let ev : ((Fin F.m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)
      have hc := hρ1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPvec_d (by simp)
      exact ev.hasFDerivAt.comp_hasDerivAt 0 hc
    have h2 := hasDerivAt_fderiv_powerSumVec (r.val + 1) (Nat.succ_pos _) κ v
    simpa only [zero_smul, add_zero, hP0_vec r] using h1.fun_mul h2
  have hsd_mat : secondDirDeriv F.val D η =
      ∑ r : Fin F.m,
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) w (Pi.single r 1) * w r +
          fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
            ∑ i : Fin n, ∑ j : Fin n, powerSumDivDiff (r.val + 1) (κ i) (κ j) * η i j * η j i) := by
    unfold secondDirDeriv
    rw [Filter.EventuallyEq.deriv_eq hMat_ev]
    exact hderiv_mat.deriv
  have hsd_vec : secondDirDeriv F.Φ κ v =
      ∑ r : Fin F.m,
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) w (Pi.single r 1) * w r +
          fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
            ∑ i : Fin n, powerSumDivDiff (r.val + 1) (κ i) (κ i) * (v i) ^ 2) := by
    unfold secondDirDeriv
    rw [Filter.EventuallyEq.deriv_eq hVec_ev]
    exact hderiv_vec.deriv
  rw [hsd_mat, hsd_vec]
  simp_rw [Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  -- Split `∑_i ∑_j` into diagonal `j = i` and off-diagonal `j ∈ univ.erase i`!
  have hsplit : ∀ r : Fin F.m,
      ∑ i : Fin n, ∑ j : Fin n, powerSumDivDiff (r.val + 1) (κ i) (κ j) * η i j * η j i =
      (∑ i : Fin n, powerSumDivDiff (r.val + 1) (κ i) (κ i) * (v i) ^ 2) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        powerSumDivDiff (r.val + 1) (κ i) (κ j) * η i j * η j i := by
    intro r
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    simp only [v, Matrix.diag_apply]; ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  congr 1
  -- Swap `∑ r` and `∑ i ∑ j ∈ erase i`!
  simp_rw [offDiagCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun r _ => by ring

/-- At a repeated eigenvalue `κ i = κ j` (`i ≠ j`),
`offDiagCoeff F κ i j = (1 / 2) * secondDirDeriv F.Φ κ (e_i - e_j)`. -/
theorem offDiagCoeff_eq_half_secondDirDeriv_of_eq {κ : Fin n → ℝ} (hκ : κ ∈ Γ)
    {i j : Fin n} (hij : i ≠ j) (heq : κ i = κ j) :
    F.offDiagCoeff κ i j =
      (1 / 2 : ℝ) * secondDirDeriv F.Φ κ (Pi.single i 1 - Pi.single j 1) := by
  let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  -- Use `secondDirDeriv_val_diagonal`? Even easier: direct formula from `hVec_ev` on `v`!
  have hρ_sm : ContDiffAt ℝ 2 F.ρ (powerSumMap F.m κ) :=
    (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds (F.mem_Ω_ρ κ hκ))).of_le (by simp)
  have hρ1 : DifferentiableAt ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) :=
    (hρ_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hVec_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ F.Φ (κ + t • v) v =
        ∑ r : Fin F.m,
          fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (Pi.single r 1) *
            fderiv ℝ (powerSumVec (r.val + 1)) (κ + t • v) v := by
    have hcont : Continuous (fun t : ℝ => powerSumMap F.m (κ + t • v)) :=
      (contDiff_powerSumMap F.m).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), powerSumMap F.m (κ + t • v) ∈ F.Ω_ρ :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using F.isOpen_Ω_ρ.mem_nhds (F.mem_Ω_ρ κ hκ))
    filter_upwards [hmem] with t ht
    have hρt : DifferentiableAt ℝ F.ρ (powerSumMap F.m (κ + t • v)) :=
      (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds ht)).differentiableAt (by simp)
    have hPt : DifferentiableAt ℝ (powerSumMap F.m) (κ + t • v) :=
      (contDiff_powerSumMap F.m).differentiable (by simp) _
    have hcomp : fderiv ℝ F.Φ (κ + t • v) v =
        fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (fderiv ℝ (powerSumMap F.m) (κ + t • v) v) := by
      change fderiv ℝ (F.ρ ∘ powerSumMap F.m) (κ + t • v) v = _
      rw [fderiv_comp (κ + t • v) hρt hPt]; rfl
    rw [hcomp, fderiv_pi_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcomp_r : fderiv ℝ (powerSumVec (r.val + 1)) (κ + t • v) v =
        fderiv ℝ (powerSumMap F.m) (κ + t • v) v r := by
      have hproj : HasFDerivAt (fun w : Fin F.m → ℝ => w r)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r)
          (powerSumMap F.m (κ + t • v)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.m => ℝ) r).hasFDerivAt
      exact congrArg (fun L => L v) (hproj.comp (κ + t • v) hPt.hasFDerivAt).fderiv
    rw [← hcomp_r, mul_comm]
  -- At `t = 0`, `fderiv (powerSumVec (r+1)) κ v = 0` because `κ i = κ j`!
  have hP0_zero : ∀ r : Fin F.m, fderiv ℝ (powerSumVec (r.val + 1)) κ v = 0 := fun r => by
    rw [fderiv_powerSumVec_apply (r.val + 1) (Nat.succ_pos _) κ v, Nat.add_sub_cancel]
    have hv_sum : ∀ a : Fin n, ((r.val + 1 : ℕ) : ℝ) * (κ a) ^ r.val * v a =
        (if a = i then ((r.val + 1 : ℕ) : ℝ) * (κ i) ^ r.val else 0) -
        (if a = j then ((r.val + 1 : ℕ) : ℝ) * (κ j) ^ r.val else 0) := by
      intro a
      simp only [v, Pi.sub_apply, Pi.single_apply]
      by_cases hai : a = i <;> by_cases haj : a = j
      · exact absurd (hai.symm.trans haj) hij
      · subst hai; simp [haj]
      · subst haj; simp [hai]
      · simp [hai, haj]
    simp only [hv_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      heq, sub_self]
  have hPvec_d : HasDerivAt (fun t : ℝ => powerSumMap F.m (κ + t • v)) (0 : Fin F.m → ℝ) 0 := by
    rw [hasDerivAt_pi]
    intro r
    have hline : HasDerivAt (fun t : ℝ => κ + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
      exact h1.const_add κ
    have hdiff := (contDiff_powerSumVec (r.val + 1)).differentiable (by simp) κ
    have hd := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact hd.congr_deriv (by simp only [hP0_zero r, Pi.zero_apply])
  have hderiv_vec : HasDerivAt
      (fun t : ℝ => ∑ r : Fin F.m,
        fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (Pi.single r 1) *
          fderiv ℝ (powerSumVec (r.val + 1)) (κ + t • v) v)
      (∑ r : Fin F.m,
        fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
          ∑ a : Fin n, powerSumDivDiff (r.val + 1) (κ a) (κ a) * (v a) ^ 2) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ F.ρ (powerSumMap F.m (κ + t • v)) (Pi.single r 1))
        (fderiv ℝ (fderiv ℝ F.ρ) (powerSumMap F.m κ) 0 (Pi.single r 1)) 0 := by
      let ev : ((Fin F.m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)
      have hc := hρ1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPvec_d (by simp)
      exact ev.hasFDerivAt.comp_hasDerivAt 0 hc
    have h2 := hasDerivAt_fderiv_powerSumVec (r.val + 1) (Nat.succ_pos _) κ v
    simpa only [zero_smul, add_zero, hP0_zero r, mul_zero, zero_add] using h1.fun_mul h2
  have hsd : secondDirDeriv F.Φ κ v =
      ∑ r : Fin F.m,
        fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) *
          (2 * powerSumDivDiff (r.val + 1) (κ i) (κ j)) := by
    unfold secondDirDeriv
    rw [Filter.EventuallyEq.deriv_eq hVec_ev, hderiv_vec.deriv]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hsq : ∀ a : Fin n, powerSumDivDiff (r.val + 1) (κ a) (κ a) * (v a) ^ 2 =
        (if a = i then powerSumDivDiff (r.val + 1) (κ i) (κ i) else 0) +
        (if a = j then powerSumDivDiff (r.val + 1) (κ j) (κ j) else 0) := by
      intro a
      simp only [v, Pi.sub_apply, Pi.single_apply]
      by_cases hai : a = i <;> by_cases haj : a = j
      · exact absurd (hai.symm.trans haj) hij
      · subst hai; simp [haj]
      · subst haj; simp [hai]
      · simp [hai, haj]
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, heq]
    ring
  rw [hsd, offDiagCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **`[1, Lemma 2.20]` (convex case)**: if `U` is open, convex, and permutation-symmetric,
and `F.Φ` is convex on `U`, then `0 ≤ F.offDiagCoeff κ i j` for ALL `i ≠ j` at every `κ ∈ U ∩ Γ`
(including repeated eigenvalues `κ i = κ j`!). -/
theorem offDiagCoeff_nonneg_of_convexOn {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUs : ∀ x ∈ U, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ U)
    (hconv : ConvexOn ℝ U F.Φ) {κ : Fin n → ℝ} (hκU : κ ∈ U) (hκ : κ ∈ Γ)
    {i j : Fin n} (hij : i ≠ j) :
    0 ≤ F.offDiagCoeff κ i j := by
  by_cases heq : κ i = κ j
  · rw [F.offDiagCoeff_eq_half_secondDirDeriv_of_eq hκ hij heq]
    have hnn := secondDirDeriv_nonneg_of_convexOn hUo hκU ((F.contDiffAt_Φ hκ).of_le (by simp))
      hconv (Pi.single i 1 - Pi.single j 1)
    linarith
  · rw [F.offDiagCoeff_eq_div hκ heq]
    -- Apply convexity along the segment `t ↦ (1 - t) • κ + t • (κ ∘ swap i j)`!
    let σ := Equiv.swap i j
    let κ' : Fin n → ℝ := κ ∘ σ
    have hκ' : κ' ∈ U := hUs κ hκU σ
    let g : ℝ → ℝ := fun t => F.Φ ((1 - t) • κ + t • κ')
    have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
      refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
      have hm1 : (1 - t₁) • κ + t₁ • κ' ∈ U :=
        hUc hκU hκ' (by linarith [ht₁.2]) ht₁.1 (by ring)
      have hm2 : (1 - t₂) • κ + t₂ • κ' ∈ U :=
        hUc hκU hκ' (by linarith [ht₂.2]) ht₂.1 (by ring)
      have hcomb : (1 - (a * t₁ + b * t₂)) • κ + (a * t₁ + b * t₂) • κ' =
          a • ((1 - t₁) • κ + t₁ • κ') + b • ((1 - t₂) • κ + t₂ • κ') := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
          have : a + b = 1 := hab; nlinarith
        rw [h1]; ring
      simpa only [g, smul_eq_mul, hcomb] using hconv.2 hm1 hm2 ha hb hab
    have hdiff0 : DifferentiableAt ℝ F.Φ κ := (F.contDiffAt_Φ hκ).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => (1 - t) • κ + t • κ') (κ' - κ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) • κ) (-κ) 0 := by
        have ht : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
        simpa using ht.smul_const κ
      have h2 : HasDerivAt (fun t : ℝ => t • κ') κ' 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const κ'
      convert h1.fun_add h2 using 1; abel
    have hd0 : HasDerivAt g (fderiv ℝ F.Φ κ (κ' - κ)) 0 :=
      hdiff0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hle_slope := hg_conv.le_slope_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_lt_one hd0
    have hg1 : g 1 = g 0 := by simp [g, κ', F.Φ_perm]
    rw [slope_def_field, hg1, sub_self, zero_div] at hle_slope
    -- Compute `κ' - κ = (κ j - κ i) • (e_i - e_j)`!
    have hdiff_vec : κ' - κ = (κ j - κ i) • (Pi.single i 1 - Pi.single j 1) := by
      ext a
      simp only [κ', Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, σ]
      by_cases hai : a = i
      · subst hai; simp [hij]
      · by_cases haj : a = j
        · subst haj; simp [hij.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
    rw [hdiff_vec, map_smul, map_sub, smul_eq_mul] at hle_slope
    -- `hle_slope : (κ j - κ i) * (∂_i Φ - ∂_j Φ) ≤ 0`, hence `(κ i - κ j) * (∂_i Φ - ∂_j Φ) ≥ 0`!
    have hprod_nn : 0 ≤ (κ i - κ j) *
        (fderiv ℝ F.Φ κ (Pi.single i 1) - fderiv ℝ F.Φ κ (Pi.single j 1)) := by linarith
    have hsq_pos : 0 < (κ i - κ j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
    have hdiv : (fderiv ℝ F.Φ κ (Pi.single i 1) - fderiv ℝ F.Φ κ (Pi.single j 1)) / (κ i - κ j) =
        ((κ i - κ j) * (fderiv ℝ F.Φ κ (Pi.single i 1) - fderiv ℝ F.Φ κ (Pi.single j 1))) /
          (κ i - κ j) ^ 2 := by
      field_simp [sub_ne_zero.mpr heq]
    rw [hdiv]
    exact div_nonneg hprod_nn (le_of_lt hsq_pos)

/-- **`[1, Lemma 2.20]` (concave case)**: if `F.Φ` is concave on open convex symmetric `U`,
then `F.offDiagCoeff κ i j ≤ 0` for ALL `i ≠ j` at every `κ ∈ U ∩ Γ`. -/
theorem offDiagCoeff_nonpos_of_concaveOn {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUs : ∀ x ∈ U, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ U)
    (hconc : ConcaveOn ℝ U F.Φ) {κ : Fin n → ℝ} (hκU : κ ∈ U) (hκ : κ ∈ Γ)
    {i j : Fin n} (hij : i ≠ j) :
    F.offDiagCoeff κ i j ≤ 0 := by
  let Fneg : OperatorCurvatureFn n Γ :=
    { m := F.m
      ρ := fun y => -F.ρ y
      Ω_ρ := F.Ω_ρ
      isOpen_Ω_ρ := F.isOpen_Ω_ρ
      ρ_smooth := F.ρ_smooth.neg
      mem_Ω_ρ := F.mem_Ω_ρ }
  have hnn := Fneg.offDiagCoeff_nonneg_of_convexOn hUo hUc hUs hconc.neg hκU hκ hij
  have heq : Fneg.offDiagCoeff κ i j = -F.offDiagCoeff κ i j := by
    simp only [offDiagCoeff, Fneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfd : fderiv ℝ (fun y => -F.ρ y) (powerSumMap F.m κ) (Pi.single r 1) =
        -fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) := by
      rw [fderiv_fun_neg]; rfl
    rw [hfd]; ring
  linarith

/-! ## 4. Proposition 2.4, Euler Homogeneity, Dual Function, & Proposition 2.9 -/

/-- Symmetrization of a bilinear form matrix `a`: `a_sym = (1/2) (a + aᵀ)`. -/
def matSym {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (a + aᵀ)

/-- The bilinear-form operator `ℱ(g, h) = F(g⁻¹ * h_sym)` (`Proposition 2.4`). -/
def bilinVal (g h : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  F.val (g⁻¹ * matSym h)

/-- **Proposition 2.4**: for fixed `g` and `h` with `g⁻¹ * h_sym ∈ F.Ω`,
`d_h ℱ(g, h)(a) = Tr(F'(g⁻¹ * h_sym) * (g⁻¹ * a_sym)) = dF(g⁻¹ * h_sym)(g⁻¹ * a_sym)`. -/
theorem fderiv_bilinVal_apply {g h : Matrix (Fin n) (Fin n) ℝ}
    (hh : g⁻¹ * matSym h ∈ F.Ω) (a : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun X => F.bilinVal g X) h a =
      (F.gradOp (g⁻¹ * matSym h) * (g⁻¹ * matSym a)).trace := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => g⁻¹ * matSym X
        map_add' := fun X Y => by
          ext i j
          simp only [matSym, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.transpose_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        map_smul' := fun c X => by
          ext i j
          simp only [matSym, RingHom.id_apply, Matrix.mul_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
  have hdiffF : DifferentiableAt ℝ F.val (L h) := (F.contDiffAt_val hh).differentiableAt (by simp)
  have hcomp : fderiv ℝ (fun X => F.bilinVal g X) h a = fderiv ℝ F.val (L h) (L a) := by
    change fderiv ℝ (F.val ∘ L) h a = _
    rw [fderiv_comp h hdiffF L.differentiableAt, L.fderiv]; rfl
  rw [hcomp]
  exact F.fderiv_val_apply hh (L a)

/-- **Euler's theorem** for a 1-homogeneous `Φ`: `∑_i ∂_i Φ(κ) * κ_i = Φ(κ)`. -/
theorem euler_one_homog {κ : Fin n → ℝ} (hκ : κ ∈ Γ)
    (hhom : ∀ t : ℝ, 0 < t → F.Φ (t • κ) = t * F.Φ κ) :
    ∑ i : Fin n, fderiv ℝ F.Φ κ (Pi.single i 1) * κ i = F.Φ κ := by
  have hdiff : DifferentiableAt ℝ F.Φ κ := (F.contDiffAt_Φ hκ).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • κ) κ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const κ
  have hd1 : HasDerivAt (fun t : ℝ => F.Φ (t • κ)) (fderiv ℝ F.Φ κ κ) 1 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ κ).symm
  have hd2 : HasDerivAt (fun t : ℝ => F.Φ (t • κ)) (F.Φ κ) 1 := by
    have hev : (fun t : ℝ => F.Φ (t • κ)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ => t * F.Φ κ := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
      exact hhom t ht
    have h0 : HasDerivAt (fun t : ℝ => t * F.Φ κ) (F.Φ κ) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (F.Φ κ)
    exact h0.congr_of_eventuallyEq hev
  have heq := hd1.unique hd2
  rw [← heq, fderiv_pi_eq_sum]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Proposition 2.9 (Eq. (2.8)) at diagonal `W = diag(κ)`** (`g = I`):
if `κ ∈ posCone n`, `F.Φ` is positive, strictly monotone, and 1-homogeneous, then for ANY
(possibly non-symmetric!) matrix `η ∈ M_n(ℝ)`:
`dF(diag κ)(ηᵀ * (diag κ)⁻¹ * η) ≥ (F(diag κ))⁻¹ * (dF(diag κ)(η))²`. -/
theorem prop_2_9_diag {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hpos : 0 < F.Φ κ)
    (hmono : ∀ i, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    (hhom : ∀ t : ℝ, 0 < t → F.Φ (t • κ) = t * F.Φ κ)
    (η : Matrix (Fin n) (Fin n) ℝ) :
    (F.val (Matrix.diagonal κ))⁻¹ * (fderiv ℝ F.val (Matrix.diagonal κ) η) ^ 2 ≤
      fderiv ℝ F.val (Matrix.diagonal κ) (ηᵀ * (Matrix.diagonal κ)⁻¹ * η) := by
  let D := Matrix.diagonal κ
  let Fi : Fin n → ℝ := fun i => fderiv ℝ F.Φ κ (Pi.single i 1)
  have hD_mem : D ∈ F.Ω := F.diag_mem_Ω hκ
  have hD_inv : D⁻¹ = Matrix.diagonal (fun i => (κ i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hd_η : fderiv ℝ F.val D η = ∑ i : Fin n, Fi i * η i i := by
    rw [F.fderiv_val_apply hD_mem η, F.gradOp_diagonal hκ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Fi]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hd_quad : fderiv ℝ F.val D (ηᵀ * D⁻¹ * η) =
      ∑ i : Fin n, ∑ j : Fin n, Fi i * (κ j)⁻¹ * (η j i) ^ 2 := by
    rw [F.fderiv_val_apply hD_mem, F.gradOp_diagonal hκ, hD_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Fi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj; simp [hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hdiag_le : ∑ i : Fin n, Fi i * (κ i)⁻¹ * (η i i) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, Fi i * (κ j)⁻¹ * (η j i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (mul_nonneg (le_of_lt (hmono i)) (inv_nonneg.mpr (le_of_lt (hκ_pos j))))
        (sq_nonneg _))
      (Finset.mem_univ i)
  -- Cauchy–Schwarz: `(∑ Fi_i η_{ii})² ≤ (∑ Fi_i κ_i) * (∑ Fi_i κ_i⁻¹ η_{ii}²)`!
  have hcs : (∑ i : Fin n, Fi i * η i i) ^ 2 ≤
      (∑ i : Fin n, Fi i * κ i) * (∑ i : Fin n, Fi i * (κ i)⁻¹ * (η i i) ^ 2) := by
    let a : Fin n → ℝ := fun i => Real.sqrt (Fi i * κ i)
    let b : Fin n → ℝ := fun i => Real.sqrt (Fi i * (κ i)⁻¹) * η i i
    have hsum_ab : ∑ i : Fin n, a i * b i = ∑ i : Fin n, Fi i * η i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : 0 < Fi i := hmono i
      have h2 : 0 < κ i := hκ_pos i
      calc Real.sqrt (Fi i * κ i) * (Real.sqrt (Fi i * (κ i)⁻¹) * η i i)
          = Real.sqrt ((Fi i * κ i) * (Fi i * (κ i)⁻¹)) * η i i := by
            rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (le_of_lt h1) (le_of_lt h2))]
        _ = Real.sqrt ((Fi i) ^ 2) * η i i := by
            congr 2; field_simp [ne_of_gt h2]
        _ = Fi i * η i i := by rw [Real.sqrt_sq (le_of_lt h1)]
    have hsq_a : ∑ i : Fin n, (a i) ^ 2 = ∑ i : Fin n, Fi i * κ i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (le_of_lt (hmono i)) (le_of_lt (hκ_pos i)))
    have hsq_b : ∑ i : Fin n, (b i) ^ 2 = ∑ i : Fin n, Fi i * (κ i)⁻¹ * (η i i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [b]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt (hmono i)) (inv_nonneg.mpr (le_of_lt (hκ_pos i))))]
    rw [← hsum_ab, ← hsq_a, ← hsq_b]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have heuler : ∑ i : Fin n, Fi i * κ i = F.Φ κ := F.euler_one_homog hκ hhom
  rw [heuler] at hcs
  rw [F.val_diagonal, hd_η, hd_quad]
  have h1 : (F.Φ κ)⁻¹ * (∑ i : Fin n, Fi i * η i i) ^ 2 ≤
      ∑ i : Fin n, Fi i * (κ i)⁻¹ * (η i i) ^ 2 := by
    rw [inv_mul_le_iff₀ hpos]
    exact hcs
  exact le_trans h1 hdiag_le

/-- **Proposition 2.9 (Eq. (2.8)) for any `g`-selfadjoint `W = P * diag(κ) * Q`**
(where `Pᵀ * g * P = 1`, `Q * P = 1`, `P * Q = 1`, so `ad_g(η) = g⁻¹ * ηᵀ * g`):
`dF(W)(ad_g(η) * W⁻¹ * η) ≥ F(W)⁻¹ * (dF(W)(η))²`. -/
theorem prop_2_9 {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hpos : 0 < F.Φ κ)
    (hmono : ∀ i, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    (hhom : ∀ t : ℝ, 0 < t → F.Φ (t • κ) = t * F.Φ κ)
    {g P Q : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1) (η : Matrix (Fin n) (Fin n) ℝ) :
    let W := P * Matrix.diagonal κ * Q
    (F.val W)⁻¹ * (fderiv ℝ F.val W η) ^ 2 ≤
      fderiv ℝ F.val W (g⁻¹ * ηᵀ * g * W⁻¹ * η) := by
  intro W
  let D := Matrix.diagonal κ
  let η' := Q * η * P
  have hD_mem : D ∈ F.Ω := F.diag_mem_Ω hκ
  have hD_inv : D⁻¹ = Matrix.diagonal (fun i => (κ i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hD_mul_inv : D * D⁻¹ = 1 := by
    rw [hD_inv]; ext i j
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hW_inv : W⁻¹ = P * D⁻¹ * Q := by
    refine Matrix.inv_eq_right_inv ?_
    calc W * (P * D⁻¹ * Q)
        = P * D * (Q * P) * D⁻¹ * Q := by simp only [W, D, Matrix.mul_assoc]
      _ = P * (D * D⁻¹) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul_inv, Matrix.mul_one, hPQ]
  have hg_eq : g = Qᵀ * Q := by
    calc g = 1 * g * 1 := by simp
      _ = (Qᵀ * Pᵀ) * g * (P * Q) := by
          have hQtPt : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
          rw [hQtPt, hPQ]
      _ = Qᵀ * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
  have hg_inv : g⁻¹ = P * Pᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have hPtQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    calc g * (P * Pᵀ) = Qᵀ * (Q * P) * Pᵀ := by rw [hg_eq]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * Pᵀ := by rw [hQP, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hη_conj : P * η' * Q = η := by
    calc P * (Q * η * P) * Q = (P * Q) * η * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = η := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  have hquad_conj : g⁻¹ * ηᵀ * g * W⁻¹ * η = P * (η'ᵀ * D⁻¹ * η') * Q := by
    have hη'T : η'ᵀ = Pᵀ * ηᵀ * Qᵀ := by
      simp only [η', Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hg_inv, hg_eq, hW_inv, hη'T]
    calc P * Pᵀ * ηᵀ * (Qᵀ * Q) * (P * D⁻¹ * Q) * η
        = P * Pᵀ * ηᵀ * Qᵀ * (Q * P) * D⁻¹ * Q * η * 1 := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * Pᵀ * ηᵀ * Qᵀ * D⁻¹ * Q * η * (P * Q) := by
          rw [hQP, hPQ]; simp only [Matrix.mul_one]
      _ = P * (Pᵀ * ηᵀ * Qᵀ * D⁻¹ * (Q * η * P)) * Q := by simp only [Matrix.mul_assoc]
  rw [F.val_conj P Q D hQP hPQ, ← hη_conj, F.fderiv_val_conj hD_mem hQP hPQ η',
    hη_conj, hquad_conj, F.fderiv_val_conj hD_mem hQP hPQ (η'ᵀ * D⁻¹ * η')]
  exact F.prop_2_9_diag hκ_pos hκ hpos hmono hhom η'

/-! ## 5. Dual Curvature Function $\tilde F(W) = 1/F(W^{-1})$ & Eq. (5.3) -/

/-- Dual symmetric function $\tilde\Phi(\kappa) = (\Phi(\kappa^{-1}))^{-1}$ (`Definition 2.5`). -/
def dualΦ (κ : Fin n → ℝ) : ℝ := (F.Φ (fun i => (κ i)⁻¹))⁻¹

/-- Dual operator function $\tilde F(W) = (F(W^{-1}))^{-1}$ (`Definition 2.5`). -/
def dualVal (W : Matrix (Fin n) (Fin n) ℝ) : ℝ := (F.val W⁻¹)⁻¹

/-- Resolvent derivative: for invertible `W` (`IsUnit W.det`) and ANY `B`,
`t ↦ (W + t • B)⁻¹` has derivative `-W⁻¹ * B * W⁻¹` at `t = 0`. -/
theorem hasDerivAt_matInv_add_smul {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W.det) (B : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (W + t • B)⁻¹) (-W⁻¹ * B * W⁻¹) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hdet_cont : Continuous (fun t : ℝ => (W + t • B).det) :=
    continuous_matDet.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (W + t • B).det ≠ 0 :=
    (isOpen_ne.preimage hdet_cont).mem_nhds (by simpa using hW.ne_zero)
  have hev : (fun t : ℝ => slope (fun s => (W + s • B)⁻¹) 0 t) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => -((W + t • B)⁻¹ * B * W⁻¹) := by
    filter_upwards [self_mem_nhdsWithin, hdet_ev.filter_mono nhdsWithin_le_nhds] with t ht0 htdet
    have hWWi : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW
    have hXtWi : (W + t • B)⁻¹ * (W + t • B) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr htdet)
    have hdiff : (W + t • B)⁻¹ - W⁻¹ = -(t • ((W + t • B)⁻¹ * B * W⁻¹)) := by
      calc (W + t • B)⁻¹ - W⁻¹
          = (W + t • B)⁻¹ * (W * W⁻¹) - ((W + t • B)⁻¹ * (W + t • B)) * W⁻¹ := by
            rw [hWWi, hXtWi, Matrix.mul_one, Matrix.one_mul]
        _ = (W + t • B)⁻¹ * (W - (W + t • B)) * W⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (W + t • B)⁻¹ * (-(t • B)) * W⁻¹ := by
            congr 2; abel
        _ = -(t • ((W + t • B)⁻¹ * B * W⁻¹)) := by
            simp
    simp only [slope_def_module, sub_zero, zero_smul, add_zero, hdiff, smul_neg, smul_smul,
      inv_mul_cancel₀ ht0, one_smul]
  have htend : Tendsto (fun t : ℝ => -((W + t • B)⁻¹ * B * W⁻¹)) (𝓝[≠] (0 : ℝ))
      (𝓝 (-W⁻¹ * B * W⁻¹)) := by
    have hinv_cont : ContinuousAt (fun t : ℝ => (W + t • B)⁻¹) 0 := by
      have hlin : ContinuousAt (fun t : ℝ => W + t • B) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact (continuousAt_matInv hW.ne_zero).comp_of_eq hlin (by simp)
    have hfull : ContinuousAt (fun t : ℝ => -((W + t • B)⁻¹ * B * W⁻¹)) 0 :=
      ((hinv_cont.mul continuousAt_const).mul continuousAt_const).neg
    have h0 : -((W + (0 : ℝ) • B)⁻¹ * B * W⁻¹) = -W⁻¹ * B * W⁻¹ := by simp
    rw [← h0]
    exact hfull.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' hev.symm

/-- Differentiability of `M ↦ M⁻¹` at any invertible matrix `M` (`M.det ≠ 0`). -/
private lemma hasFDerivAt_matInv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.det ≠ 0) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H => -(W⁻¹ * H * W⁻¹)
           map_add' := fun H₁ H₂ => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
           map_smul' := fun c H => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_neg] } :
          Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)) W := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun H => -(W⁻¹ * H * W⁻¹)
         map_add' := fun H₁ H₂ => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
         map_smul' := fun c H => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_neg] } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  have hdet_ev : ∀ᶠ H in 𝓝 (0 : Matrix (Fin n) (Fin n) ℝ), (W + H).det ≠ 0 :=
    (isOpen_ne.preimage (continuous_matDet.comp (continuous_const.add continuous_id))).mem_nhds
      (by simpa using hW)
  have hdiff_ev : ∀ᶠ H in 𝓝 (0 : Matrix (Fin n) (Fin n) ℝ),
      (W + H)⁻¹ - W⁻¹ - L H = -(((W + H)⁻¹ - W⁻¹) * H * W⁻¹) := by
    filter_upwards [hdet_ev] with H hH
    have hWWi : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW)
    have hXWi : (W + H)⁻¹ * (W + H) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH)
    have h1 : (W + H)⁻¹ - W⁻¹ = -((W + H)⁻¹ * H * W⁻¹) := by
      calc (W + H)⁻¹ - W⁻¹
          = (W + H)⁻¹ * (W * W⁻¹) - ((W + H)⁻¹ * (W + H)) * W⁻¹ := by
            rw [hWWi, hXWi, Matrix.mul_one, Matrix.one_mul]
        _ = (W + H)⁻¹ * (W - (W + H)) * W⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -((W + H)⁻¹ * H * W⁻¹) := by
            have : W - (W + H) = -H := by abel
            rw [this, Matrix.mul_neg, Matrix.neg_mul]
    change (W + H)⁻¹ - W⁻¹ - -(W⁻¹ * H * W⁻¹) = -(((W + H)⁻¹ - W⁻¹) * H * W⁻¹)
    conv_lhs => rw [h1]
    simp only [Matrix.sub_mul]
    abel
  -- Show `‖((W + H)⁻¹ - W⁻¹) * H * W⁻¹‖ = o(‖H‖)` as `H → 0`!
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fun H : Matrix (Fin n) (Fin n) ℝ => (W + H)⁻¹ - W⁻¹) 0 := by
    have h1 : ContinuousAt (fun H : Matrix (Fin n) (Fin n) ℝ => (W + H)⁻¹) 0 :=
      (continuousAt_matInv hW).comp_of_eq (continuous_const.add continuous_id).continuousAt (by simp)
    exact h1.sub continuousAt_const
  have h0_lim : Tendsto (fun H : Matrix (Fin n) (Fin n) ℝ => ‖(W + H)⁻¹ - W⁻¹‖) (𝓝 0) (𝓝 0) := by
    have h := hcont.norm.tendsto
    simpa using h
  let C : ℝ := ‖W⁻¹‖ + 1
  have hC_pos : 0 < C := by positivity
  have hsmall : ∀ᶠ H in 𝓝 (0 : Matrix (Fin n) (Fin n) ℝ), ‖(W + H)⁻¹ - W⁻¹‖ < c / C :=
    h0_lim.eventually (gt_mem_nhds (div_pos hc hC_pos))
  filter_upwards [hdiff_ev, hsmall] with H hHeq hHsm
  rw [hHeq, norm_neg]
  have hnorm1 : ‖((W + H)⁻¹ - W⁻¹) * H * W⁻¹‖ ≤ ‖(W + H)⁻¹ - W⁻¹‖ * ‖H‖ * ‖W⁻¹‖ :=
    le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hle_C : ‖W⁻¹‖ ≤ C := by linarith
  have hle1 : ‖(W + H)⁻¹ - W⁻¹‖ * ‖H‖ * ‖W⁻¹‖ ≤ (c / C) * ‖H‖ * C := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hHsm) (norm_nonneg H)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg W⁻¹)
    have h3 := mul_le_mul_of_nonneg_left hle_C (mul_nonneg (div_nonneg (le_of_lt hc) (le_of_lt hC_pos)) (norm_nonneg H))
    exact le_trans h2 h3
  have hsimp : (c / C) * ‖H‖ * C = c * ‖H‖ := by field_simp [ne_of_gt hC_pos]
  linarith

/-- **Eq. (5.3)** (second derivative identity for $\tilde F(W) = (F(W^{-1}))^{-1}$):
for invertible `W` with `W ∈ F.Ω`, `F(W) ≠ 0`, and ANY (possibly non-symmetric!) matrix `Y ∈ M_n(ℝ)`,
setting `B := W⁻¹ * Y * W⁻¹` (so `(W⁻¹)⁻¹ * B * (W⁻¹)⁻¹ = Y`), we have:
`d²(F̃)(W⁻¹)(B, B) = 2 F(W)⁻³ (dF(W)(Y))² - F(W)⁻² d²F(W)(Y, Y) - 2 F(W)⁻² dF(W)(Y * W⁻¹ * Y)`. -/
theorem eq_5_3_dual_secondDeriv {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_unit : IsUnit W.det) (hW_mem : W ∈ F.Ω) (hW_ne : F.val W ≠ 0)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    let Winv := W⁻¹
    let B := Winv * Y * Winv
    secondDirDeriv F.dualVal Winv B =
      2 * (F.val W)⁻¹ ^ 3 * (fderiv ℝ F.val W Y) ^ 2 -
        (F.val W)⁻¹ ^ 2 * secondDirDeriv F.val W Y -
        2 * (F.val W)⁻¹ ^ 2 * fderiv ℝ F.val W (Y * Winv * Y) := by
  intro Winv B
  have hWWi : W * Winv = 1 := Matrix.mul_nonsing_inv W hW_unit
  have hWiW : Winv * W = 1 := Matrix.nonsing_inv_mul W hW_unit
  have hWi_unit : IsUnit Winv.det := by
    rw [Matrix.det_nonsing_inv]
    exact hW_unit.ringInverse
  have hWi_inv : Winv⁻¹ = W := Matrix.inv_eq_right_inv hWiW
  -- Curve `X(t) := (Winv + t • B)⁻¹` satisfies `X(0) = W`, `X'(t) = -X(t) * B * X(t)`.
  let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (Winv + t • B)⁻¹
  let X' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => -(X t * B * X t)
  have hX0 : X 0 = W := by simp [X, hWi_inv]
  have hX'0 : X' 0 = -Y := by
    simp only [X', hX0, B]
    calc -(W * (Winv * Y * Winv) * W)
        = -((W * Winv) * Y * (Winv * W)) := by simp only [Matrix.mul_assoc]
      _ = -Y := by rw [hWWi, hWiW, Matrix.one_mul, Matrix.mul_one]
  -- Continuity & unit determinant near `t = 0`
  have hdet_cont : Continuous (fun t : ℝ => (Winv + t • B).det) :=
    continuous_matDet.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (Winv + t • B).det := by
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (Winv + t • B).det ≠ 0 :=
      (isOpen_ne.preimage hdet_cont).mem_nhds (by simpa using hWi_unit.ne_zero)
    exact hne.mono fun t ht => isUnit_iff_ne_zero.mpr ht
  have hX_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt X (X' t) t := by
    filter_upwards [hdet_ev] with t ht
    have hshift := hasDerivAt_matInv_add_smul ht B
    have hcomp : HasDerivAt (fun s : ℝ => ((Winv + t • B) + (s - t) • B)⁻¹)
        (-(X t) * B * X t) t := by
      have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have h := hshift.hasFDerivAt.comp_hasDerivAt_of_eq t hsub (sub_self t).symm
      exact h.congr_deriv (by simp [X])
    convert hcomp using 1
    · funext s
      have heq : (Winv + t • B) + (s - t) • B = Winv + s • B := by
        rw [sub_smul]; abel
      rw [heq]
    · simp only [X', Matrix.neg_mul]
  have hX_cont0 : ContinuousAt X 0 := hX_deriv_ev.self_of_nhds.continuousAt
  have hX_mem_ev : ∀ᶠ t in 𝓝 (0 : ℝ), X t ∈ F.Ω :=
    hX_cont0.preimage_mem_nhds (by rw [hX0]; exact F.isOpen_Ω.mem_nhds hW_mem)
  have hF_ne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), F.val (X t) ≠ 0 := by
    have hc : ContinuousAt (F.val ∘ X) 0 :=
      (F.contDiffAt_val hW_mem).continuousAt.comp_of_eq hX_cont0 hX0
    exact hc.preimage_mem_nhds (by rw [Function.comp_apply, hX0]; exact isOpen_ne.mem_nhds hW_ne)
  -- Express `fderiv ℝ F.dualVal (Winv + t • B) B` near `t = 0`!
  have hdual_fderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ F.dualVal (Winv + t • B) B =
        -((F.val (X t))⁻¹ ^ 2 * fderiv ℝ F.val (X t) (X' t)) := by
    filter_upwards [hdet_ev, hX_deriv_ev, hX_mem_ev, hF_ne_ev] with t ht hXt hXm hFne
    have hF_diff : DifferentiableAt ℝ F.val (X t) :=
      (F.contDiffAt_val hXm).differentiableAt (by simp)
    have hinv_diff : DifferentiableAt ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹) (Winv + t • B) :=
      (hasFDerivAt_matInv ht.ne_zero).differentiableAt
    have hdual_diff : DifferentiableAt ℝ F.dualVal (Winv + t • B) :=
      (hF_diff.comp (Winv + t • B) hinv_diff).inv (by simpa only [Function.comp_apply] using hFne)
    have hline : HasDerivAt (fun s : ℝ => Winv + s • B) B t := by
      have h1 : HasDerivAt (fun s : ℝ => s • B) B t :=
        ((hasDerivAt_id t).smul_const B).congr_deriv (one_smul ℝ B)
      exact h1.const_add Winv
    have hd1 : HasDerivAt (fun s : ℝ => F.dualVal (Winv + s • B))
        (fderiv ℝ F.dualVal (Winv + t • B) B) t := by
      change HasDerivAt (F.dualVal ∘ fun s => Winv + s • B) _ t
      exact hdual_diff.hasFDerivAt.comp_hasDerivAt t hline
    have hd2 : HasDerivAt (fun s : ℝ => (F.val (X s))⁻¹)
        (-((F.val (X t))⁻¹ ^ 2 * fderiv ℝ F.val (X t) (X' t))) t := by
      have hFX : HasDerivAt (fun s : ℝ => F.val (X s)) (fderiv ℝ F.val (X t) (X' t)) t :=
        hF_diff.hasFDerivAt.comp_hasDerivAt t hXt
      have hinv := hFX.inv hFne
      convert hinv using 1; field_simp [hFne]
    exact hd1.unique hd2
  -- Now differentiate `t ↦ -((F.val (X t))⁻¹ ^ 2 * fderiv ℝ F.val (X t) (X' t))` at `t = 0`!
  have hX0_d : HasDerivAt X (-Y) 0 := by simpa only [hX'0] using hX_deriv_ev.self_of_nhds
  have hX'0_d : HasDerivAt X' ((2 : ℝ) • (Y * Winv * Y)) 0 := by
    have h1 := ((hX0_d.mul_const B).fun_mul hX0_d).neg
    convert h1 using 1
    simp only [hX0, B]
    have hterm1 : -Y * (Winv * Y * Winv) * W = -(Y * Winv * Y) := by
      calc -Y * (Winv * Y * Winv) * W
          = -(Y * Winv * Y * (Winv * W)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Y * Winv * Y) := by rw [hWiW, Matrix.mul_one]
    have hterm2 : W * (Winv * Y * Winv) * -Y = -(Y * Winv * Y) := by
      calc W * (Winv * Y * Winv) * -Y
          = -((W * Winv) * Y * Winv * Y) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(Y * Winv * Y) := by rw [hWWi, Matrix.one_mul]
    rw [hterm1, hterm2, ← neg_add, neg_neg, two_smul ℝ]
  have hF2 : ContDiffAt ℝ 2 F.val W := (F.contDiffAt_val hW_mem).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F.val) W :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hFX0_d : HasDerivAt (fun t : ℝ => F.val (X t)) (-(fderiv ℝ F.val W Y)) 0 := by
    have h := (hF2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hX0_d hX0.symm
    exact h.congr_deriv (by simp)
  have hinvSq_d : HasDerivAt (fun t : ℝ => (F.val (X t))⁻¹ ^ 2)
      (2 * (F.val W)⁻¹ ^ 3 * fderiv ℝ F.val W Y) 0 := by
    have h1 := (hFX0_d.fun_inv (by rwa [hX0])).fun_pow 2
    exact h1.congr_deriv (by
      rw [hX0]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have hne : F.val W ≠ 0 := hW_ne
      field_simp [hne])
  have hdFX_d : HasDerivAt (fun t : ℝ => fderiv ℝ F.val (X t))
      (fderiv ℝ (fderiv ℝ F.val) W (-Y)) 0 :=
    hF1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hX0_d hX0.symm
  have hdFX_X'_d : HasDerivAt (fun t : ℝ => fderiv ℝ F.val (X t) (X' t))
      (fderiv ℝ (fderiv ℝ F.val) W (-Y) (-Y) + fderiv ℝ F.val W ((2 : ℝ) • (Y * Winv * Y))) 0 := by
    have h := hdFX_d.clm_apply hX'0_d
    simpa only [hX0, hX'0] using h
  have hprod_d := (hinvSq_d.fun_mul hdFX_X'_d).fun_neg
  have hsd_Y : fderiv ℝ (fderiv ℝ F.val) W (-Y) (-Y) = secondDirDeriv F.val W Y := by
    rw [secondDirDeriv_eq_fderiv2 hF2 Y, map_neg, map_neg]
    change - -((fderiv ℝ (fderiv ℝ F.val) W Y) Y) = _
    rw [neg_neg]
  conv_lhs => unfold secondDirDeriv
  rw [Filter.EventuallyEq.deriv_eq hdual_fderiv_ev, hprod_d.deriv, hsd_Y]
  simp only [hX0, hX'0, map_neg, map_smul, smul_eq_mul]
  ring

/-- **Off-diagonal coefficient for $\tilde F$ at `μ = κ⁻¹`**:
for `κ ∈ posCone n`, `κ ∈ Γ`, and `F.Φ κ ≠ 0`, define
`dualOffDiagCoeff F κ i j := -(F.Φ κ)⁻¹^2 * (F.offDiagCoeff κ i j * (κ i)^2 * (κ j)^2 + ∂_i Φ * (κ i)^2 * κ j + ∂_j Φ * κ i * (κ j)^2)`. -/
def dualOffDiagCoeff (κ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  -(F.Φ κ)⁻¹ ^ 2 *
    (F.offDiagCoeff κ i j * (κ i) ^ 2 * (κ j) ^ 2 +
      fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j +
      fderiv ℝ F.Φ κ (Pi.single j 1) * κ i * (κ j) ^ 2)

/-- At `μ = κ⁻¹` with `κ ∈ posCone n ∩ Γ`, the first partial derivative of `dualΦ` is
`∂_i dualΦ(μ) = (F.Φ κ)⁻¹^2 * ∂_i Φ(κ) * (κ i)^2`. -/
theorem fderiv_dualΦ_single {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hF_ne : F.Φ κ ≠ 0) (i : Fin n) :
    let μ : Fin n → ℝ := fun a => (κ a)⁻¹
    fderiv ℝ F.dualΦ μ (Pi.single i 1) =
      (F.Φ κ)⁻¹ ^ 2 * fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 := by
  intro μ
  have hinv_diff : HasFDerivAt (fun x : Fin n → ℝ => fun a => (x a)⁻¹)
      (ContinuousLinearMap.pi fun a =>
        (-((κ a) ^ 2) : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a) μ := by
    rw [hasFDerivAt_pi]
    intro a
    have hμa_ne : μ a ≠ 0 := inv_ne_zero (ne_of_gt (hκ_pos a))
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-((μ a) ^ 2)⁻¹) (μ a) := hasDerivAt_inv hμa_ne
    have h2 : HasFDerivAt (fun x : Fin n → ℝ => (x a)⁻¹)
        ((-((μ a) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a) μ :=
      h1.comp_hasFDerivAt μ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt
    convert h2 using 1
    congr 1
    simp only [μ, inv_pow, inv_inv]
  have hμ_inv : (fun a => (μ a)⁻¹) = κ := by ext a; simp [μ]
  have hΦ_diff : HasFDerivAt F.Φ (fderiv ℝ F.Φ κ) (fun a => (μ a)⁻¹) := by
    rw [hμ_inv]; exact ((F.contDiffAt_Φ hκ).differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (F.Φ ∘ fun x : Fin n → ℝ => fun a => (x a)⁻¹)
      ((fderiv ℝ F.Φ κ).comp (ContinuousLinearMap.pi fun a =>
        (-((κ a) ^ 2) : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a)) μ :=
    hΦ_diff.comp μ hinv_diff
  have hdual : HasFDerivAt F.dualΦ
      ((-((F.Φ κ) ^ 2)⁻¹ : ℝ) • ((fderiv ℝ F.Φ κ).comp (ContinuousLinearMap.pi fun a =>
        (-((κ a) ^ 2) : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a))) μ := by
    have hinv_d : HasDerivAt (fun t : ℝ => t⁻¹) (-((F.Φ κ) ^ 2)⁻¹)
        ((F.Φ ∘ fun x : Fin n → ℝ => fun a => (x a)⁻¹) μ) := by
      simpa only [Function.comp_apply, hμ_inv] using hasDerivAt_inv hF_ne
    exact hinv_d.comp_hasFDerivAt μ hcomp
  have hfd := congrArg (fun L => L (Pi.single i 1)) hdual.fderiv
  rw [hfd]
  have hvec : (ContinuousLinearMap.pi fun a =>
      (-((κ a) ^ 2) : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a)
      (Pi.single i 1) = (-((κ i) ^ 2)) • Pi.single i 1 := by
    ext a
    simp only [ContinuousLinearMap.pi_apply, hf_clm_smul_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai]
  simp only [hf_clm_smul_apply, ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul]
  field_simp [hF_ne]

/-- `dualΦ` is `C^2` at `μ = κ⁻¹` whenever `κ ∈ posCone n ∩ Γ` and `F.Φ κ ≠ 0`. -/
theorem contDiffAt_dualΦ {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hF_ne : F.Φ κ ≠ 0) :
    ContDiffAt ℝ 2 F.dualΦ (fun a => (κ a)⁻¹) := by
  let μ : Fin n → ℝ := fun a => (κ a)⁻¹
  have hμ_inv : (fun a => (μ a)⁻¹) = κ := by ext a; simp [μ]
  have hinv_sm : ContDiffAt ℝ 2 (fun x : Fin n → ℝ => fun a => (x a)⁻¹) μ := by
    rw [contDiffAt_pi]
    intro a
    have hμa_ne : μ a ≠ 0 := inv_ne_zero (ne_of_gt (hκ_pos a))
    exact (contDiffAt_inv ℝ hμa_ne).comp μ (contDiff_apply ℝ (fun _ : Fin n => ℝ) a).contDiffAt
  have hΦ_sm : ContDiffAt ℝ 2 F.Φ (fun a => (μ a)⁻¹) := by
    rw [hμ_inv]; exact (F.contDiffAt_Φ hκ).of_le (by simp)
  exact (hΦ_sm.comp μ hinv_sm).inv (by simp only [Function.comp_apply, hμ_inv]; exact hF_ne)

/-- Second directional derivative of `dualΦ` at `μ = κ⁻¹` in direction `v`:
`d²(dualΦ)(μ)(v, v) = 2 F(κ)⁻³ (dΦ(κ)(κ² v))² - F(κ)⁻² d²Φ(κ)(κ² v, κ² v) - 2 F(κ)⁻² ∑_i ∂_i Φ(κ) κ_i³ v_i²`. -/
theorem secondDirDeriv_dualΦ {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hF_ne : F.Φ κ ≠ 0) (v : Fin n → ℝ) :
    let μ : Fin n → ℝ := fun a => (κ a)⁻¹
    let w : Fin n → ℝ := fun a => (κ a) ^ 2 * v a
    secondDirDeriv F.dualΦ μ v =
      2 * (F.Φ κ)⁻¹ ^ 3 * (fderiv ℝ F.Φ κ w) ^ 2 -
        (F.Φ κ)⁻¹ ^ 2 * secondDirDeriv F.Φ κ w -
        2 * (F.Φ κ)⁻¹ ^ 2 * ∑ i : Fin n, fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 3 * (v i) ^ 2 := by
  intro μ w
  -- Use `eq_5_3_dual_secondDeriv` on diagonal matrix `B = diag v` and `Y = diag w`!
  let D := Matrix.diagonal κ
  let Dinv := D⁻¹
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hκ_pos i))
  have hD_inv : Dinv = Matrix.diagonal μ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D, μ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hB_eq : Dinv * Matrix.diagonal w * Dinv = Matrix.diagonal v := by
    rw [hD_inv]; ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, μ, w]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; field_simp [ne_of_gt (hκ_pos i)]
        · simp [hij]
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  -- Relate `secondDirDeriv F.dualVal (diag μ) (diag v)` to `secondDirDeriv F.dualΦ μ v` via `diagCLM`!
  let diagCLM : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.diagonal
        map_add' := fun x y => by ext i j; by_cases h : i = j <;> simp [h]
        map_smul' := fun c x => by ext i j; by_cases h : i = j <;> simp [h] }
  have hdiag_inv : ∀ x : Fin n → ℝ, (∀ i, x i ≠ 0) →
      (Matrix.diagonal x)⁻¹ = Matrix.diagonal (fun i => (x i)⁻¹) := fun x hx => by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hx i)]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hdiag_dual_eq : ∀ x : Fin n → ℝ, (∀ i, x i ≠ 0) →
      F.dualVal (diagCLM x) = F.dualΦ x := fun x hx => by
    change (F.val (Matrix.diagonal x)⁻¹)⁻¹ = (F.Φ (fun i => (x i)⁻¹))⁻¹
    rw [hdiag_inv x hx, F.val_diagonal]
  -- `dualVal` is `C^1` on a neighborhood of `Matrix.diagonal μ`!
  have hdualVal_diff_ev : ∀ᶠ M in 𝓝 (Matrix.diagonal μ), DifferentiableAt ℝ F.dualVal M := by
    have hdet_open : IsOpen {M : Matrix (Fin n) (Fin n) ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage continuous_matDet
    have hDinv_det : (Matrix.diagonal μ).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ne_of_gt (hκ_pos i))
    have hinv_at : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹) (Matrix.diagonal μ) :=
      continuousAt_matInv hDinv_det
    have hinv0 : (Matrix.diagonal μ)⁻¹ = D := by
      rw [← hD_inv]
      exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul D hD_unit)
    have hmem_Ω : ∀ᶠ M in 𝓝 (Matrix.diagonal μ), M⁻¹ ∈ F.Ω :=
      hinv_at.preimage_mem_nhds (by rw [hinv0]; exact F.isOpen_Ω.mem_nhds (F.diag_mem_Ω hκ))
    have hF_ne_ev : ∀ᶠ M in 𝓝 (Matrix.diagonal μ), F.val M⁻¹ ≠ 0 := by
      have hc : ContinuousAt (fun M => F.val M⁻¹) (Matrix.diagonal μ) :=
        ((F.contDiffAt_val (F.diag_mem_Ω hκ)).continuousAt).comp_of_eq hinv_at hinv0
      exact hc.preimage_mem_nhds (by
        rw [hinv0, F.val_diagonal]; exact isOpen_ne.mem_nhds hF_ne)
    filter_upwards [hdet_open.mem_nhds hDinv_det, hmem_Ω, hF_ne_ev] with M hMdet hMΩ hMne
    exact (((F.contDiffAt_val hMΩ).differentiableAt (by simp)).comp M
      (hasFDerivAt_matInv hMdet).differentiableAt).inv hMne
  have hdiag_dual : secondDirDeriv F.dualVal (Matrix.diagonal μ) (Matrix.diagonal v) =
      secondDirDeriv F.dualΦ μ v := by
    unfold secondDirDeriv
    have hev : (fun t : ℝ => fderiv ℝ F.dualVal (Matrix.diagonal μ + t • Matrix.diagonal v)
        (Matrix.diagonal v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => fderiv ℝ F.dualΦ (μ + t • v) v := by
      have hopen_nz : IsOpen {x : Fin n → ℝ | ∀ i, x i ≠ 0} := by
        have heq : {x : Fin n → ℝ | ∀ i, x i ≠ 0} = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' {0}ᶜ := by
          ext x; simp
        rw [heq]; exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_apply i)
      have hμ_nz : ∀ i, μ i ≠ 0 := fun i => inv_ne_zero (ne_of_gt (hκ_pos i))
      have hcont_t : Continuous (fun t : ℝ => μ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have ht_nz : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (μ + t • v) i ≠ 0 :=
        (hopen_nz.preimage hcont_t).mem_nhds (by simpa using hμ_nz)
      have hcont_M : Continuous (fun t : ℝ => diagCLM (μ + t • v)) :=
        diagCLM.continuous.comp hcont_t
      have ht_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F.dualVal (diagCLM (μ + t • v)) :=
        (hcont_M.continuousAt (x := (0 : ℝ))).eventually (by simpa [diagCLM] using hdualVal_diff_ev)
      filter_upwards [ht_nz, ht_diff] with t htnz htdiff
      have hagree : F.dualΦ =ᶠ[𝓝 (μ + t • v)] (F.dualVal ∘ diagCLM) := by
        filter_upwards [hopen_nz.mem_nhds htnz] with x hx
        exact (hdiag_dual_eq x hx).symm
      rw [hagree.fderiv_eq, fderiv_comp (μ + t • v) htdiff diagCLM.differentiableAt, diagCLM.fderiv]
      change fderiv ℝ F.dualVal (Matrix.diagonal μ + t • Matrix.diagonal v) (Matrix.diagonal v) =
        fderiv ℝ F.dualVal (diagCLM (μ + t • v)) (diagCLM v)
      have hlin : diagCLM (μ + t • v) = Matrix.diagonal μ + t • Matrix.diagonal v := by
        rw [map_add, map_smul]; rfl
      rw [hlin]; rfl
    exact hev.deriv_eq
  -- Now apply `eq_5_3_dual_secondDeriv` to `D = diag κ` and `Y = diag w`!
  have h53 := F.eq_5_3_dual_secondDeriv hD_unit (F.diag_mem_Ω hκ) (by rwa [F.val_diagonal])
    (Matrix.diagonal w)
  dsimp only at h53
  dsimp only [Dinv] at hD_inv hB_eq
  rw [hB_eq, hD_inv, hdiag_dual, F.val_diagonal] at h53
  -- Evaluate `fderiv F.val D (diag w)`, `secondDirDeriv F.val D (diag w)`, and `fderiv F.val D (diag w * diag μ * diag w)`!
  have hd_w : fderiv ℝ F.val D (Matrix.diagonal w) = fderiv ℝ F.Φ κ w := by
    rw [F.fderiv_val_apply (F.diag_mem_Ω hκ), F.gradOp_diagonal hκ, fderiv_pi_eq_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsd_w : secondDirDeriv F.val D (Matrix.diagonal w) = secondDirDeriv F.Φ κ w := by
    rw [F.secondDirDeriv_val_diagonal hκ (Matrix.diagonal w)]
    have hdiag_w : Matrix.diag (Matrix.diagonal w) = w := by ext i; simp
    have hoff_0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        F.offDiagCoeff κ i j * Matrix.diagonal w i j * Matrix.diagonal w j i = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Matrix.diagonal_apply, hji.symm]
    rw [hdiag_w, hoff_0, add_zero]
  have hd_quad : fderiv ℝ F.val D (Matrix.diagonal w * Matrix.diagonal μ * Matrix.diagonal w) =
      ∑ i : Fin n, fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 3 * (v i) ^ 2 := by
    rw [F.fderiv_val_apply (F.diag_mem_Ω hκ), F.gradOp_diagonal hκ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, μ, w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          have hki : κ i ≠ 0 := ne_of_gt (hκ_pos i)
          field_simp [hki]
        · intro k _ hki; simp [hki.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h53, hd_w, hsd_w, hd_quad]

/-- **Theorem 2.3 (ii) for the dual function $\tilde F(W) = (F(W^{-1}))^{-1}$**:
for `κ ∈ posCone n ∩ Γ` with `F.Φ κ ≠ 0` and ANY (possibly non-symmetric!) matrix `B ∈ M_n(ℝ)`,
putting `μ i := (κ i)⁻¹`, we have:
`d²(F̃)(diag μ)(B, B) = d²(Φ̃)(μ)(diag B, diag B) + ∑_{i ≠ j} dualOffDiagCoeff F κ i j * B i j * B j i`. -/
theorem secondDirDeriv_dualVal_diagonal {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hF_ne : F.Φ κ ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) :
    let μ : Fin n → ℝ := fun a => (κ a)⁻¹
    secondDirDeriv F.dualVal (Matrix.diagonal μ) B =
      secondDirDeriv F.dualΦ μ (Matrix.diag B) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F.dualOffDiagCoeff κ i j * B i j * B j i := by
  intro μ
  let D := Matrix.diagonal κ
  let Dinv := D⁻¹
  let Y : Matrix (Fin n) (Fin n) ℝ := D * B * D
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hκ_pos i))
  have hD_inv : Dinv = Matrix.diagonal μ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D, μ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hB_eq : Dinv * Y * Dinv = B := by
    have h1 : Dinv * D = 1 := Matrix.nonsing_inv_mul D hD_unit
    have h2 : D * Dinv = 1 := Matrix.mul_nonsing_inv D hD_unit
    calc Dinv * (D * B * D) * Dinv
        = (Dinv * D) * B * (D * Dinv) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hY_apply : ∀ i j : Fin n, Y i j = κ i * κ j * B i j := fun i j => by
    simp only [Y, D, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hY_diag : Matrix.diag Y = fun a => (κ a) ^ 2 * Matrix.diag B a := by
    ext a; simp only [Matrix.diag_apply, hY_apply]; ring
  have h53 := F.eq_5_3_dual_secondDeriv hD_unit (F.diag_mem_Ω hκ) (by rwa [F.val_diagonal]) Y
  dsimp only at h53
  change secondDirDeriv F.dualVal Dinv (Dinv * Y * Dinv) =
    2 * (F.val D)⁻¹ ^ 3 * fderiv ℝ F.val D Y ^ 2 -
      (F.val D)⁻¹ ^ 2 * secondDirDeriv F.val D Y -
      2 * (F.val D)⁻¹ ^ 2 * fderiv ℝ F.val D (Y * Dinv * Y) at h53
  rw [hB_eq, hD_inv, F.val_diagonal] at h53
  -- Evaluate each of the 3 terms on the RHS of `h53`:
  have hd_Y : fderiv ℝ F.val D Y = fderiv ℝ F.Φ κ (fun a => (κ a) ^ 2 * Matrix.diag B a) := by
    rw [F.fderiv_val_apply (F.diag_mem_Ω hκ), F.gradOp_diagonal hκ, fderiv_pi_eq_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, hY_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsd_Y := F.secondDirDeriv_val_diagonal hκ Y
  rw [hY_diag] at hsd_Y
  have hd_quad : fderiv ℝ F.val D (Y * Dinv * Y) =
      (∑ i : Fin n, fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 3 * (Matrix.diag B i) ^ 2) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i := by
    rw [hD_inv, F.fderiv_val_apply (F.diag_mem_Ω hκ), F.gradOp_diagonal hκ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, μ]
    have hrow : ∀ i : Fin n,
        ∑ x : Fin n, (if i = x then fderiv ℝ F.Φ κ (Pi.single i 1) else 0) *
          ∑ x_1 : Fin n, (∑ x_2 : Fin n, Y x x_2 * (if x_2 = x_1 then (κ x_2)⁻¹ else 0)) * Y x_1 i =
        fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 3 * (B i i) ^ 2 +
          ∑ j ∈ Finset.univ.erase i,
            fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Finset.mul_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, hY_apply]
            have hki : κ i ≠ 0 := ne_of_gt (hκ_pos i)
            field_simp [hki]
          · intro k _ hki; simp [hki]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, hY_apply]
            have hkj : κ j ≠ 0 := ne_of_gt (hκ_pos j)
            field_simp [hkj]
          · intro k _ hkj; simp [hkj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro x _ hxi; simp [hxi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hrow, Finset.sum_add_distrib]
  -- Symmetrize the off-diagonal term `2 * ∑_{i ≠ j} ∂_i Φ κ_i^2 κ_j B_{ij} B_{ji}`!
  have hsym_off : 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j +
          fderiv ℝ F.Φ κ (Pi.single j 1) * κ i * (κ j) ^ 2) * B i j * B j i := by
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          fderiv ℝ F.Φ κ (Pi.single j 1) * κ i * (κ j) ^ 2 * B i j * B j i := by
      have hite : ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := fun f => by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        congr 1; ext j; simp [Finset.mem_erase]
      rw [hite, hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]; ring
    calc 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i
        = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            fderiv ℝ F.Φ κ (Pi.single j 1) * κ i * (κ j) ^ 2 * B i j * B j i) := by
          conv_lhs => rw [two_mul]
          congr 1
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Combine everything with `secondDirDeriv_dualΦ`!
  have hsd_dual := F.secondDirDeriv_dualΦ hκ_pos hκ hF_ne (Matrix.diag B)
  dsimp only at hsd_dual
  rw [hD_inv] at hd_quad
  rw [h53, hd_Y, hsd_Y, hd_quad, hsd_dual]
  have h1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        F.offDiagCoeff κ i j * Y i j * Y j i =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (F.offDiagCoeff κ i j * (κ i) ^ 2 * (κ j) ^ 2) * B i j * B j i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [hY_apply]; ring
  rw [h1]
  have hcomb : -((F.Φ κ)⁻¹ ^ 2 *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (F.offDiagCoeff κ i j * (κ i) ^ 2 * (κ j) ^ 2) * B i j * B j i) -
      (F.Φ κ)⁻¹ ^ 2 * (2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j * B i j * B j i) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F.dualOffDiagCoeff κ i j * B i j * B j i := by
    rw [hsym_off]
    simp only [dualOffDiagCoeff, neg_mul, Finset.sum_neg_distrib]
    have hadd : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (F.offDiagCoeff κ i j * (κ i) ^ 2 * (κ j) ^ 2) * B i j * B j i +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j +
            fderiv ℝ F.Φ κ (Pi.single j 1) * κ i * (κ j) ^ 2) * B i j * B j i =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (F.offDiagCoeff κ i j * (κ i) ^ 2 * (κ j) ^ 2 +
            fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 2 * κ j +
            fderiv ℝ F.Φ κ (Pi.single j 1) * κ i * (κ j) ^ 2) * B i j * B j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hrew : ∀ (a b c : ℝ), -(a * b) - a * c = -(a * (b + c)) := fun a b c => by ring
    rw [hrew, hadd]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- For `κ i ≠ κ j`, `dualOffDiagCoeff F κ i j = (∂_i Φ̃(μ) - ∂_j Φ̃(μ)) / (μ i - μ j)`
where `μ a = (κ a)⁻¹`! -/
theorem dualOffDiagCoeff_eq_div {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hF_ne : F.Φ κ ≠ 0) {i j : Fin n} (hne : κ i ≠ κ j) :
    let μ : Fin n → ℝ := fun a => (κ a)⁻¹
    F.dualOffDiagCoeff κ i j =
      (fderiv ℝ F.dualΦ μ (Pi.single i 1) - fderiv ℝ F.dualΦ μ (Pi.single j 1)) / (μ i - μ j) := by
  intro μ
  have hki : κ i ≠ 0 := ne_of_gt (hκ_pos i)
  have hkj : κ j ≠ 0 := ne_of_gt (hκ_pos j)
  have hμne : μ i - μ j ≠ 0 := by
    intro h0
    have h1 : (κ i)⁻¹ = (κ j)⁻¹ := sub_eq_zero.mp h0
    exact hne (inv_injective h1)
  rw [F.fderiv_dualΦ_single hκ_pos hκ hF_ne i, F.fderiv_dualΦ_single hκ_pos hκ hF_ne j,
    dualOffDiagCoeff, F.offDiagCoeff_eq_div hκ hne]
  simp only [μ]
  have hsub : κ i - κ j ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hki, hkj, hsub, hμne, hF_ne]
  ring

/-- For repeated eigenvalue `κ i = κ j` (`i ≠ j`),
`dualOffDiagCoeff F κ i j = (1 / 2) * secondDirDeriv F.dualΦ μ (e_i - e_j)`! -/
theorem dualOffDiagCoeff_eq_half_secondDirDeriv_of_eq {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n)
    (hκ : κ ∈ Γ) (hF_ne : F.Φ κ ≠ 0) {i j : Fin n} (hij : i ≠ j) (heq : κ i = κ j) :
    let μ : Fin n → ℝ := fun a => (κ a)⁻¹
    F.dualOffDiagCoeff κ i j =
      (1 / 2 : ℝ) * secondDirDeriv F.dualΦ μ (Pi.single i 1 - Pi.single j 1) := by
  intro μ
  let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  let w : Fin n → ℝ := fun a => (κ a) ^ 2 * v a
  have hsd := F.secondDirDeriv_dualΦ hκ_pos hκ hF_ne v
  dsimp only at hsd
  -- Since `κ i = κ j`, `w = (κ i)^2 • v`!
  have hw_eq : w = (κ i) ^ 2 • v := by
    ext a
    simp only [w, v, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_apply]
    by_cases hai : a = i
    · subst hai; simp [hij]
    · by_cases haj : a = j
      · subst haj; simp [hij.symm, heq]
      · simp [hai, haj]
  -- By permutation symmetry of `Φ` and `κ i = κ j`, `∂_i Φ(κ) = ∂_j Φ(κ)`!
  have hdPhi_eq : fderiv ℝ F.Φ κ (Pi.single i 1) = fderiv ℝ F.Φ κ (Pi.single j 1) := by
    rw [F.fderiv_Φ_single hκ i, F.fderiv_Φ_single hκ j, heq]
  have hd_w0 : fderiv ℝ F.Φ κ w = 0 := by
    rw [hw_eq, map_smul, map_sub, hdPhi_eq, sub_self, smul_zero]
  have hsd_w : secondDirDeriv F.Φ κ w = (κ i) ^ 4 * secondDirDeriv F.Φ κ v := by
    rw [secondDirDeriv_eq_fderiv2 ((F.contDiffAt_Φ hκ).of_le (by simp)) w,
      secondDirDeriv_eq_fderiv2 ((F.contDiffAt_Φ hκ).of_le (by simp)) v,
      hw_eq, map_smul, map_smul, hf_clm_smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hsum_v : ∑ a : Fin n, fderiv ℝ F.Φ κ (Pi.single a 1) * (κ a) ^ 3 * (v a) ^ 2 =
      2 * fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 3 := by
    have hterm : ∀ a : Fin n, fderiv ℝ F.Φ κ (Pi.single a 1) * (κ a) ^ 3 * (v a) ^ 2 =
        (if a = i then fderiv ℝ F.Φ κ (Pi.single i 1) * (κ i) ^ 3 else 0) +
        (if a = j then fderiv ℝ F.Φ κ (Pi.single j 1) * (κ j) ^ 3 else 0) := by
      intro a
      simp only [v, Pi.sub_apply, Pi.single_apply]
      by_cases hai : a = i <;> by_cases haj : a = j
      · exact absurd (hai.symm.trans haj) hij
      · subst hai; simp [haj]
      · subst haj; simp [hai]
      · simp [hai, haj]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hdPhi_eq, heq]
    ring
  have hoff := F.offDiagCoeff_eq_half_secondDirDeriv_of_eq hκ hij heq
  rw [hsd, hd_w0, hsd_w, hsum_v, dualOffDiagCoeff, hoff, hdPhi_eq, heq]
  ring

/-- Sign of `dualOffDiagCoeff` when `F` is inverse-concave (`ConcaveOn ℝ (posCone n) F.dualΦ`):
`dualOffDiagCoeff F κ i j ≤ 0` for ALL `i ≠ j`! -/
theorem dualOffDiagCoeff_nonpos_of_invConcave (hconc : ConcaveOn ℝ (posCone n) F.dualΦ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hF_ne : F.Φ κ ≠ 0)
    {i j : Fin n} (hij : i ≠ j) :
    F.dualOffDiagCoeff κ i j ≤ 0 := by
  let μ : Fin n → ℝ := fun a => (κ a)⁻¹
  have hμ_pos : μ ∈ posCone n := fun a => inv_pos.mpr (hκ_pos a)
  by_cases heq : κ i = κ j
  · rw [F.dualOffDiagCoeff_eq_half_secondDirDeriv_of_eq hκ_pos hκ hF_ne hij heq]
    have hnp := secondDirDeriv_nonpos_of_concaveOn (isOpen_posCone n) hμ_pos
      (F.contDiffAt_dualΦ hκ_pos hκ hF_ne) hconc (Pi.single i 1 - Pi.single j 1)
    linarith
  · rw [F.dualOffDiagCoeff_eq_div hκ_pos hκ hF_ne heq]
    -- Apply concavity of `dualΦ` along the segment between `μ` and `μ ∘ swap i j`!
    let σ := Equiv.swap i j
    let μ' : Fin n → ℝ := μ ∘ σ
    have hμ'_pos : μ' ∈ posCone n := fun a => hμ_pos (σ a)
    have hdual_perm : F.dualΦ μ' = F.dualΦ μ := by
      simp only [dualΦ, μ', Function.comp_apply]
      congr 1
      have heq_inv : (fun a => (μ (σ a))⁻¹) = (fun a => (μ a)⁻¹) ∘ σ := rfl
      rw [heq_inv, F.Φ_perm]
    let g : ℝ → ℝ := fun t => -F.dualΦ ((1 - t) • μ + t • μ')
    have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
      refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
      have hm1 : (1 - t₁) • μ + t₁ • μ' ∈ posCone n :=
        convex_posCone n hμ_pos hμ'_pos (by linarith [ht₁.2]) ht₁.1 (by ring)
      have hm2 : (1 - t₂) • μ + t₂ • μ' ∈ posCone n :=
        convex_posCone n hμ_pos hμ'_pos (by linarith [ht₂.2]) ht₂.1 (by ring)
      have hcomb : (1 - (a * t₁ + b * t₂)) • μ + (a * t₁ + b * t₂) • μ' =
          a • ((1 - t₁) • μ + t₁ • μ') + b • ((1 - t₂) • μ + t₂ • μ') := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
          have : a + b = 1 := hab; nlinarith
        rw [h1]; ring
      simpa only [g, smul_eq_mul, hcomb, Pi.neg_apply] using hconc.neg.2 hm1 hm2 ha hb hab
    have hdiff0 : DifferentiableAt ℝ (fun x => -F.dualΦ x) μ :=
      (F.contDiffAt_dualΦ hκ_pos hκ hF_ne).neg.differentiableAt (by norm_num)
    have hline : HasDerivAt (fun t : ℝ => (1 - t) • μ + t • μ') (μ' - μ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) • μ) (-μ) 0 := by
        have ht : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
        simpa using ht.smul_const μ
      have h2 : HasDerivAt (fun t : ℝ => t • μ') μ' 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const μ'
      convert h1.fun_add h2 using 1; abel
    have hd0 : HasDerivAt g (fderiv ℝ (fun x => -F.dualΦ x) μ (μ' - μ)) 0 :=
      hdiff0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hle_slope := hg_conv.le_slope_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_lt_one hd0
    have hg1 : g 1 = g 0 := by simp [g, hdual_perm]
    rw [slope_def_field, hg1, sub_self, zero_div] at hle_slope
    have hdiff_vec : μ' - μ = (μ j - μ i) • (Pi.single i 1 - Pi.single j 1) := by
      ext a
      simp only [μ', Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, σ]
      by_cases hai : a = i
      · subst hai; simp [hij]
      · by_cases haj : a = j
        · subst haj; simp [hij.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
    have hfd_neg : fderiv ℝ (fun x => -F.dualΦ x) μ (μ' - μ) =
        -(fderiv ℝ F.dualΦ μ (μ' - μ)) := by rw [fderiv_fun_neg]; rfl
    rw [hfd_neg, hdiff_vec, map_smul, map_sub, smul_eq_mul] at hle_slope
    have hprod_np : (μ i - μ j) *
        (fderiv ℝ F.dualΦ μ (Pi.single i 1) - fderiv ℝ F.dualΦ μ (Pi.single j 1)) ≤ 0 := by
      linarith
    have hμne : μ i - μ j ≠ 0 := by
      intro h0; exact heq (inv_injective (sub_eq_zero.mp h0))
    have hsq_pos : 0 < (μ i - μ j) ^ 2 := sq_pos_of_ne_zero hμne
    have hdiv : (fderiv ℝ F.dualΦ μ (Pi.single i 1) - fderiv ℝ F.dualΦ μ (Pi.single j 1)) /
          (μ i - μ j) =
        ((μ i - μ j) * (fderiv ℝ F.dualΦ μ (Pi.single i 1) - fderiv ℝ F.dualΦ μ (Pi.single j 1))) /
          (μ i - μ j) ^ 2 := by
      field_simp [hμne]
    rw [hdiv]
    exact div_nonpos_of_nonpos_of_nonneg hprod_np (le_of_lt hsq_pos)

/-- Sign of `dualOffDiagCoeff` when `F` is inverse-convex (`ConvexOn ℝ (posCone n) F.dualΦ`):
`0 ≤ dualOffDiagCoeff F κ i j` for ALL `i ≠ j`! -/
theorem dualOffDiagCoeff_nonneg_of_invConvex (hconv : ConvexOn ℝ (posCone n) F.dualΦ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hF_ne : F.Φ κ ≠ 0)
    {i j : Fin n} (hij : i ≠ j) :
    0 ≤ F.dualOffDiagCoeff κ i j := by
  let Fneg : OperatorCurvatureFn n Γ :=
    { m := F.m
      ρ := fun y => -F.ρ y
      Ω_ρ := F.Ω_ρ
      isOpen_Ω_ρ := F.isOpen_Ω_ρ
      ρ_smooth := F.ρ_smooth.neg
      mem_Ω_ρ := F.mem_Ω_ρ }
  have hconc : ConcaveOn ℝ (posCone n) Fneg.dualΦ := by
    have heq : Fneg.dualΦ = fun x => -F.dualΦ x := by
      ext x; simp [dualΦ, Φ, Fneg]
    rw [heq]; exact hconv.neg
  have hnp := Fneg.dualOffDiagCoeff_nonpos_of_invConcave hconc hκ_pos hκ
    (by change -F.Φ κ ≠ 0; exact neg_ne_zero.mpr hF_ne) hij
  have heq_coeff : Fneg.dualOffDiagCoeff κ i j = -F.dualOffDiagCoeff κ i j := by
    have hfd_i : fderiv ℝ Fneg.Φ κ (Pi.single i 1) =
        -fderiv ℝ F.Φ κ (Pi.single i 1) := by
      change fderiv ℝ (fun y => -F.Φ y) κ (Pi.single i 1) = -fderiv ℝ F.Φ κ (Pi.single i 1)
      rw [fderiv_fun_neg]; rfl
    have hfd_j : fderiv ℝ Fneg.Φ κ (Pi.single j 1) =
        -fderiv ℝ F.Φ κ (Pi.single j 1) := by
      change fderiv ℝ (fun y => -F.Φ y) κ (Pi.single j 1) = -fderiv ℝ F.Φ κ (Pi.single j 1)
      rw [fderiv_fun_neg]; rfl
    have hoff : Fneg.offDiagCoeff κ i j = -F.offDiagCoeff κ i j := by
      simp only [offDiagCoeff, Fneg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfd : fderiv ℝ (fun y => -F.ρ y) (powerSumMap F.m κ) (Pi.single r 1) =
          -fderiv ℝ F.ρ (powerSumMap F.m κ) (Pi.single r 1) := by rw [fderiv_fun_neg]; rfl
      rw [hfd]; ring
    have hPhi_neg : Fneg.Φ κ = -F.Φ κ := rfl
    unfold dualOffDiagCoeff
    rw [hPhi_neg, inv_neg, neg_sq, hfd_i, hfd_j, hoff]; ring
  linarith

/-! ## 6. Lemma 5.1 & Remark 2.10 (All Speed Powers `f = sgn(p) * c * F^p`) -/

/-- Scaling chain rule for `f(W) = sgn(p) * c * (F(W))^p` (Eq. (5.2), `Remark 2.10`):
first and second directional derivatives of `f` in terms of `F`. -/
theorem fderiv_speed_apply {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω) (hFpos : 0 < F.val W)
    {p c : ℝ} (hp : p ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) :
    let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn p * c * (F.val X) ^ p
    fderiv ℝ f W B = |p| * c * (F.val W) ^ (p - 1) * fderiv ℝ F.val W B := by
  intro f
  have hF_diff : DifferentiableAt ℝ F.val W := (F.contDiffAt_val hW).differentiableAt (by simp)
  have hrpow : HasDerivAt (fun t : ℝ => t ^ p) (p * (F.val W) ^ (p - 1)) (F.val W) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hFpos))
  have hfd : HasFDerivAt f ((realSgn p * c * (p * (F.val W) ^ (p - 1))) • fderiv ℝ F.val W) W := by
    rw [← smul_smul]
    exact (hrpow.comp_hasFDerivAt W hF_diff.hasFDerivAt).const_mul (realSgn p * c)
  rw [hfd.fderiv]
  simp only [hf_clm_smul_apply, smul_eq_mul]
  have hsgn : realSgn p * p = |p| := realSgn_mul_self_of_ne_zero hp
  calc realSgn p * c * (p * F.val W ^ (p - 1)) * fderiv ℝ F.val W B
      = (realSgn p * p) * c * F.val W ^ (p - 1) * fderiv ℝ F.val W B := by ring
    _ = |p| * c * F.val W ^ (p - 1) * fderiv ℝ F.val W B := by rw [hsgn]

/-- **Eq. (5.2)**: second directional derivative of `f(W) = sgn(p) * c * (F(W))^p`. -/
theorem secondDirDeriv_speed_eq {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω)
    (hFpos : 0 < F.val W) {p c : ℝ} (hp : p ≠ 0) (hc : 0 < c) (Y : Matrix (Fin n) (Fin n) ℝ) :
    let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn p * c * (F.val X) ^ p
    secondDirDeriv f W Y =
      |p| * c * (F.val W) ^ (p - 1) * secondDirDeriv F.val W Y +
        ((p - 1) / (p * f W)) * (fderiv ℝ f W Y) ^ 2 := by
  intro f
  have hF2 : ContDiffAt ℝ 2 F.val W := (F.contDiffAt_val hW).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F.val) W :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => W + t • Y) Y 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • Y) Y 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const Y).congr_deriv (one_smul ℝ Y)
    exact h1.const_add W
  have hcont : Continuous (fun t : ℝ => W + t • Y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hΩ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), W + t • Y ∈ F.Ω :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using F.isOpen_Ω.mem_nhds hW)
  have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < F.val (W + t • Y) := by
    have hcomp : ContinuousAt (fun t : ℝ => F.val (W + t • Y)) 0 :=
      (F.contDiffAt_val hW).continuousAt.comp_of_eq (hcont.continuousAt (x := (0 : ℝ))) (by simp)
    exact hcomp.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by simpa using hFpos))
  have hev : (fun t : ℝ => fderiv ℝ f (W + t • Y) Y) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => |p| * c * (F.val (W + t • Y)) ^ (p - 1) * fderiv ℝ F.val (W + t • Y) Y := by
    filter_upwards [hΩ_ev, hpos_ev] with t htΩ htpos
    exact F.fderiv_speed_apply htΩ htpos hp Y
  have hFX_d : HasDerivAt (fun t : ℝ => F.val (W + t • Y)) (fderiv ℝ F.val W Y) 0 :=
    (hF2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hrpow_d : HasDerivAt (fun t : ℝ => (F.val (W + t • Y)) ^ (p - 1))
      ((p - 1) * (F.val W) ^ (p - 1 - 1) * fderiv ℝ F.val W Y) 0 := by
    have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt hFpos))).comp_of_eq
      0 hFX_d (by simp)
    exact h.congr_deriv (by ring)
  have hdF_d : HasDerivAt (fun t : ℝ => fderiv ℝ F.val (W + t • Y) Y) (secondDirDeriv F.val W Y) 0 := by
    rw [secondDirDeriv_eq_fderiv2 hF2 Y]
    let ev : (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Y
    exact ev.hasFDerivAt.comp_hasDerivAt 0 (hF1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))
  have hprod_d := (hrpow_d.const_mul (|p| * c)).fun_mul hdF_d
  conv_lhs => unfold secondDirDeriv
  rw [hev.deriv_eq, hprod_d.deriv]
  simp only [zero_smul, add_zero]
  rw [F.fderiv_speed_apply hW hFpos hp Y]
  -- Algebraic identity: `|p| c (p - 1) F^{p-2} (dF)² = ((p - 1) / (p * f)) * (|p| c F^{p-1} dF)²`!
  have hpf : p * f W = |p| * c * (F.val W) ^ p := by
    simp only [f]
    have hsgn : realSgn p * p = |p| := realSgn_mul_self_of_ne_zero hp
    calc p * (realSgn p * c * F.val W ^ p) = (realSgn p * p) * c * F.val W ^ p := by ring
      _ = |p| * c * F.val W ^ p := by rw [hsgn]
  have hpf_pos : 0 < p * f W := by
    rw [hpf]
    exact mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFpos p)
  have hFne : F.val W ≠ 0 := ne_of_gt hFpos
  have hrpow_sq : (F.val W ^ (p - 1)) ^ 2 = F.val W ^ p * F.val W ^ (p - 1 - 1) := by
    rw [sq, ← Real.rpow_add hFpos, ← Real.rpow_add hFpos]
    congr 1; ring
  have hterm : ((p - 1) / (p * f W)) * (|p| * c * F.val W ^ (p - 1) * fderiv ℝ F.val W Y) ^ 2 =
      |p| * c * ((p - 1) * F.val W ^ (p - 1 - 1) * fderiv ℝ F.val W Y) * fderiv ℝ F.val W Y := by
    rw [hpf]
    have hden : |p| * c * F.val W ^ p ≠ 0 := ne_of_gt (by rwa [← hpf])
    field_simp [hden]
    rw [hrpow_sq]
    ring
  rw [hterm]; ring

/-- **Remark 2.10**: for `f(W) = sgn(p) * c * (F(W))^p` (`p ≠ 0`, `c > 0`), Proposition 2.9 yields
`df(W)(ad_g(η) * W⁻¹ * η) ≥ (1 / p) * f(W)⁻¹ * (df(W)(η))²`. -/
theorem remark_2_10 {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ)
    (hpos : 0 < F.Φ κ)
    (hmono : ∀ i, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    (hhom : ∀ t : ℝ, 0 < t → F.Φ (t • κ) = t * F.Φ κ)
    {g P Q : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1) {p c : ℝ} (hp : p ≠ 0) (hc : 0 < c)
    (η : Matrix (Fin n) (Fin n) ℝ) :
    let W := P * Matrix.diagonal κ * Q
    let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn p * c * (F.val X) ^ p
    (1 / p) * (f W)⁻¹ * (fderiv ℝ f W η) ^ 2 ≤
      fderiv ℝ f W (g⁻¹ * ηᵀ * g * W⁻¹ * η) := by
  intro W f
  have hW_mem : W ∈ F.Ω := F.conj_mem_Ω (F.diag_mem_Ω hκ) hQP hPQ
  have hFpos : 0 < F.val W := by rw [F.val_conj P Q _ hQP hPQ, F.val_diagonal]; exact hpos
  have h29 := F.prop_2_9 hκ_pos hκ hpos hmono hhom hQP hPQ hPgP η
  dsimp only at h29
  rw [F.fderiv_speed_apply hW_mem hFpos hp η, F.fderiv_speed_apply hW_mem hFpos hp _]
  have hfac_pos : 0 < |p| * c * F.val W ^ (p - 1) :=
    mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFpos _)
  have hmul := mul_le_mul_of_nonneg_left h29 (le_of_lt hfac_pos)
  refine le_trans (le_of_eq ?_) hmul
  have hpf : p * f W = |p| * c * F.val W ^ p := by
    simp only [f]
    have hsgn : realSgn p * p = |p| := realSgn_mul_self_of_ne_zero hp
    calc p * (realSgn p * c * F.val W ^ p) = (realSgn p * p) * c * F.val W ^ p := by ring
      _ = |p| * c * F.val W ^ p := by rw [hsgn]
  have hpf_ne : p * f W ≠ 0 := ne_of_gt (by
    rw [hpf]; exact mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFpos p))
  have hf_ne : f W ≠ 0 := right_ne_zero_of_mul hpf_ne
  have hF_ne : F.val W ≠ 0 := ne_of_gt hFpos
  have hrpow : F.val W ^ (p - 1) = F.val W ^ p * (F.val W)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hFpos, Real.rpow_neg_one]
  calc (1 / p) * (f W)⁻¹ * (|p| * c * F.val W ^ (p - 1) * fderiv ℝ F.val W η) ^ 2
      = (p * f W)⁻¹ * (|p| * c * F.val W ^ (p - 1) * fderiv ℝ F.val W η) ^ 2 := by
        field_simp [hp, hf_ne]
    _ = (|p| * c * F.val W ^ p)⁻¹ *
          (|p| * c * (F.val W ^ p * (F.val W)⁻¹) * fderiv ℝ F.val W η) ^ 2 := by
        rw [hpf, hrpow]
    _ = |p| * c * (F.val W ^ p * (F.val W)⁻¹) * ((F.val W)⁻¹ * fderiv ℝ F.val W η ^ 2) := by
        have h1 : |p| * c * F.val W ^ p ≠ 0 := by rwa [← hpf]
        field_simp [h1, hF_ne]
    _ = |p| * c * F.val W ^ (p - 1) * ((F.val W)⁻¹ * fderiv ℝ F.val W η ^ 2) := by
        rw [← hrpow]

/-- Key algebraic sign lemma from Lemma 5.1 (p. 30):
if `W = P * diag(κ) * Q` (`κ_i > 0`), `h = g * W` where `Pᵀ * g * P = 1`, and `A` is
`h`-selfadjoint (`h * A = Aᵀ * h`), then for `Wdot = A * W + λ • 1`, the conjugated matrix
`Y' := Q * Wdot * P` satisfies `0 ≤ Y' i j * Y' j i` for all `i ≠ j`! -/
lemma lemma_5_1_offDiag_mul_nonneg {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n)
    {g P Q A : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1)
    (hA_selfadj : (g * (P * Matrix.diagonal κ * Q)) * A =
      Aᵀ * (g * (P * Matrix.diagonal κ * Q)))
    (lam : ℝ) {i j : Fin n} (hij : i ≠ j) :
    let W := P * Matrix.diagonal κ * Q
    let Wdot := A * W + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Y' := Q * Wdot * P
    0 ≤ Y' i j * Y' j i := by
  intro W Wdot Y'
  let A' : Matrix (Fin n) (Fin n) ℝ := Q * A * P
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
  -- Show `D * A' = A'ᵀ * D`!
  have hDA' : D * A' = A'ᵀ * D := by
    have hP_h : Pᵀ * (g * W) * P = D := by
      calc Pᵀ * (g * (P * D * Q)) * P
          = (Pᵀ * g * P) * D * (Q * P) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hPgP, hQP, Matrix.one_mul, Matrix.mul_one]
    have h1 : Pᵀ * ((g * W) * A) * P = D * A' := by
      calc Pᵀ * ((g * W) * A) * P
          = (Pᵀ * (g * W) * P) * (Q * A * P) := by
            calc Pᵀ * ((g * W) * A) * P
                = Pᵀ * (g * W) * (P * Q) * A * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (Pᵀ * (g * W) * P) * (Q * A * P) := by simp only [Matrix.mul_assoc]
        _ = D * A' := by rw [hP_h]
    have h2 : Pᵀ * (Aᵀ * (g * W)) * P = A'ᵀ * D := by
      have hA'T : A'ᵀ = Pᵀ * Aᵀ * Qᵀ := by simp only [A', Matrix.transpose_mul, Matrix.mul_assoc]
      have hQtPt : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
      calc Pᵀ * (Aᵀ * (g * W)) * P
          = (Pᵀ * Aᵀ * Qᵀ) * (Pᵀ * (g * W) * P) := by
            calc Pᵀ * (Aᵀ * (g * W)) * P
                = Pᵀ * Aᵀ * (Qᵀ * Pᵀ) * (g * W) * P := by rw [hQtPt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (Pᵀ * Aᵀ * Qᵀ) * (Pᵀ * (g * W) * P) := by simp only [Matrix.mul_assoc]
        _ = A'ᵀ * D := by rw [← hA'T, hP_h]
    rw [← h1, hA_selfadj, h2]
  have hκA : κ i * A' i j = κ j * A' j i := by
    have h := congrFun (congrFun hDA' i) j
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply] at h
    rw [Finset.sum_eq_single i] at h
    · rw [Finset.sum_eq_single j] at h
      · simpa only [↓reduceIte, mul_comm (A' j i) (κ j)] using h
      · intro k _ hkj; simp [hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hY'_eq : Y' = A' * D + lam • 1 := by
    calc Q * (A * (P * D * Q) + lam • 1) * P
        = (Q * A * P) * D * (Q * P) + lam • (Q * P) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = A' * D + lam • 1 := by rw [hQP, Matrix.mul_one]
  have hY'ij : Y' i j = A' i j * κ j := by
    rw [hY'_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hij,
      ↓reduceIte, smul_zero, add_zero, D, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hY'ji : Y' j i = A' j i * κ i := by
    rw [hY'_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hij.symm,
      ↓reduceIte, smul_zero, add_zero, D, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hY'ij, hY'ji]
  have hprod : (A' i j * κ j) * (A' j i * κ i) = (κ i * A' i j) ^ 2 := by
    have hkj : κ j ≠ 0 := ne_of_gt (hκ_pos j)
    have hAji : A' j i = (κ i / κ j) * A' i j := by
      field_simp [hkj]; linarith [hκA]
    rw [hAji]
    field_simp [hkj]
  rw [hprod]
  exact sq_nonneg _

/-- **Lemma 5.1 (convex case)**:
for convex `F` (`ConvexOn ℝ (posCone n) F.Φ`), strictly convex `W = P * diag(κ) * Q`, `h`-selfadjoint
`A`, `Wdot = A * W + lam • 1`, and `f(X) = sgn(p) * c * F(X)^p` (`p ≠ 0`, `c > 0`):
`d²f(W)(Wdot, Wdot) ≥ ((p - 1) / p) * f(W)⁻¹ * (df(W)(Wdot))²`. -/
theorem lemma_5_1_convex (hconv : ConvexOn ℝ (posCone n) F.Φ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hFpos : 0 < F.Φ κ)
    {g P Q A : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1)
    (hA_selfadj : (g * (P * Matrix.diagonal κ * Q)) * A =
      Aᵀ * (g * (P * Matrix.diagonal κ * Q)))
    (lam : ℝ) {p c : ℝ} (hp : p ≠ 0) (hc : 0 < c) :
    let W := P * Matrix.diagonal κ * Q
    let Wdot := A * W + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn p * c * (F.val X) ^ p
    ((p - 1) / p) * (f W)⁻¹ * (fderiv ℝ f W Wdot) ^ 2 ≤ secondDirDeriv f W Wdot := by
  intro W Wdot f
  have hD_mem : Matrix.diagonal κ ∈ F.Ω := F.diag_mem_Ω hκ
  have hW_mem : W ∈ F.Ω := F.conj_mem_Ω hD_mem hQP hPQ
  have hFW_pos : 0 < F.val W := by rw [F.val_conj P Q _ hQP hPQ, F.val_diagonal]; exact hFpos
  rw [F.secondDirDeriv_speed_eq hW_mem hFW_pos hp hc Wdot]
  have hfac_pos : 0 < |p| * c * F.val W ^ (p - 1) :=
    mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFW_pos _)
  -- Show `0 ≤ secondDirDeriv F.val W Wdot` via conjugation + Theorem 2.3 (ii)!
  let Y' := Q * Wdot * P
  have hWdot_conj : P * Y' * Q = Wdot := by
    calc P * (Q * Wdot * P) * Q = (P * Q) * Wdot * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = Wdot := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  have hsd_F : 0 ≤ secondDirDeriv F.val W Wdot := by
    rw [← hWdot_conj, F.secondDirDeriv_val_conj hD_mem hQP hPQ Y',
      F.secondDirDeriv_val_diagonal hκ Y']
    have h1 : 0 ≤ secondDirDeriv F.Φ κ (Matrix.diag Y') :=
      secondDirDeriv_nonneg_of_convexOn (isOpen_posCone n) hκ_pos
        ((F.contDiffAt_Φ hκ).of_le (by simp)) hconv (Matrix.diag Y')
    have h2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        F.offDiagCoeff κ i j * Y' i j * Y' j i := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hq : 0 ≤ F.offDiagCoeff κ i j :=
        F.offDiagCoeff_nonneg_of_convexOn (isOpen_posCone n) (convex_posCone n)
          (fun x hx σ a => hx (σ a)) hconv hκ_pos hκ hij
      have hY : 0 ≤ Y' i j * Y' j i :=
        lemma_5_1_offDiag_mul_nonneg hκ_pos hQP hPQ hPgP hA_selfadj lam hij
      calc 0 ≤ F.offDiagCoeff κ i j * (Y' i j * Y' j i) := mul_nonneg hq hY
        _ = F.offDiagCoeff κ i j * Y' i j * Y' j i := by ring
    linarith
  have h1 : ((p - 1) / p) * (f W)⁻¹ * (fderiv ℝ f W Wdot) ^ 2 =
      ((p - 1) / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 := by ring
  rw [h1]
  nlinarith

/-- **Lemma 5.1 (inverse-concave case, `p = 1`)**:
for inverse-concave `F` (`ConcaveOn ℝ (posCone n) F.dualΦ`), strictly convex `W = P * diag(κ) * Q`,
`h`-selfadjoint `A`, and `Wdot = A * W + lam • 1`:
`d²F(W)(Wdot, Wdot) + 2 dF(W)(Wdot * W⁻¹ * Wdot) ≥ 2 F(W)⁻¹ (dF(W)(Wdot))²`. -/
theorem lemma_5_1_invConcave_one (hconc : ConcaveOn ℝ (posCone n) F.dualΦ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hFpos : 0 < F.Φ κ)
    {g P Q A : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1)
    (hA_selfadj : (g * (P * Matrix.diagonal κ * Q)) * A =
      Aᵀ * (g * (P * Matrix.diagonal κ * Q)))
    (lam : ℝ) :
    let W := P * Matrix.diagonal κ * Q
    let Wdot := A * W + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    2 * (F.val W)⁻¹ * (fderiv ℝ F.val W Wdot) ^ 2 ≤
      secondDirDeriv F.val W Wdot + 2 * fderiv ℝ F.val W (Wdot * W⁻¹ * Wdot) := by
  intro W Wdot
  let D := Matrix.diagonal κ
  let μ : Fin n → ℝ := fun a => (κ a)⁻¹
  let Y' := Q * Wdot * P
  let B' := D⁻¹ * Y' * D⁻¹
  have hD_mem : D ∈ F.Ω := F.diag_mem_Ω hκ
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hκ_pos i))
  have hD_inv : D⁻¹ = Matrix.diagonal μ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D, μ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hW_inv : W⁻¹ = P * D⁻¹ * Q := by
    refine Matrix.inv_eq_right_inv ?_
    calc W * (P * D⁻¹ * Q)
        = P * D * (Q * P) * D⁻¹ * Q := by simp only [W, D, Matrix.mul_assoc]
      _ = P * (D * D⁻¹) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv D hD_unit, Matrix.mul_one, hPQ]
  have hWdot_conj : P * Y' * Q = Wdot := by
    calc P * (Q * Wdot * P) * Q = (P * Q) * Wdot * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = Wdot := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  have hquad_conj : P * (Y' * D⁻¹ * Y') * Q = Wdot * W⁻¹ * Wdot := by
    rw [hW_inv]
    calc P * (Y' * D⁻¹ * Y') * Q
        = (P * Y' * Q) * (P * D⁻¹ * Q) * (P * Y' * Q) := by
          simp only [Matrix.mul_assoc]
          have h1 : Q * P = 1 := hQP
          calc P * (Y' * (D⁻¹ * (Y' * Q)))
              = P * (Y' * ((Q * P) * (D⁻¹ * ((Q * P) * (Y' * Q))))) := by
                rw [h1, Matrix.one_mul, Matrix.one_mul]
            _ = P * (Y' * (Q * (P * (D⁻¹ * (Q * (P * (Y' * Q))))))) := by
                simp only [Matrix.mul_assoc]
      _ = Wdot * (P * D⁻¹ * Q) * Wdot := by rw [hWdot_conj]
  -- Reduce to diagonal `D` and `Y'`!
  rw [F.val_conj P Q D hQP hPQ, ← hWdot_conj, F.fderiv_val_conj hD_mem hQP hPQ Y',
    F.secondDirDeriv_val_conj hD_mem hQP hPQ Y', hWdot_conj, ← hquad_conj,
    F.fderiv_val_conj hD_mem hQP hPQ (Y' * D⁻¹ * Y')]
  -- Apply Eq. (5.3) to `D` and `Y'`!
  have h53 := F.eq_5_3_dual_secondDeriv hD_unit hD_mem
    (by rw [F.val_diagonal]; exact ne_of_gt hFpos) Y'
  dsimp only at h53
  -- Show `secondDirDeriv F.dualVal D⁻¹ B' ≤ 0` via `secondDirDeriv_dualVal_diagonal`!
  have hdual_np : secondDirDeriv F.dualVal D⁻¹ B' ≤ 0 := by
    rw [hD_inv, F.secondDirDeriv_dualVal_diagonal hκ_pos hκ (ne_of_gt hFpos) B']
    have hμ_pos : μ ∈ posCone n := fun a => inv_pos.mpr (hκ_pos a)
    have h1 : secondDirDeriv F.dualΦ μ (Matrix.diag B') ≤ 0 :=
      secondDirDeriv_nonpos_of_concaveOn (isOpen_posCone n) hμ_pos
        (F.contDiffAt_dualΦ hκ_pos hκ (ne_of_gt hFpos)) hconc (Matrix.diag B')
    have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        F.dualOffDiagCoeff κ i j * B' i j * B' j i ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hq : F.dualOffDiagCoeff κ i j ≤ 0 :=
        F.dualOffDiagCoeff_nonpos_of_invConcave hconc hκ_pos hκ (ne_of_gt hFpos) hij
      have hB'ij : ∀ a b : Fin n, B' a b = (κ a)⁻¹ * (κ b)⁻¹ * Y' a b := fun a b => by
        simp only [B', hD_inv, μ, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp; ring
          · intro k _ hka; simp [hka.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        · intro k _ hkb; simp [hkb]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      have hB'prod : B' i j * B' j i = ((κ i)⁻¹ * (κ j)⁻¹) ^ 2 * (Y' i j * Y' j i) := by
        rw [hB'ij i j, hB'ij j i]; ring
      have hB'nn : 0 ≤ B' i j * B' j i := by
        rw [hB'prod]
        exact mul_nonneg (sq_nonneg _)
          (lemma_5_1_offDiag_mul_nonneg hκ_pos hQP hPQ hPgP hA_selfadj lam hij)
      calc F.dualOffDiagCoeff κ i j * B' i j * B' j i
          = F.dualOffDiagCoeff κ i j * (B' i j * B' j i) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq hB'nn
    linarith
  have hFD_pos : 0 < F.val D := by rw [F.val_diagonal]; exact hFpos
  have hsq_pos : 0 < (F.val D)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hFD_pos)
  have hineq : (F.val D)⁻¹ ^ 2 * (2 * (F.val D)⁻¹ * (fderiv ℝ F.val D Y') ^ 2 -
      secondDirDeriv F.val D Y' - 2 * fderiv ℝ F.val D (Y' * D⁻¹ * Y')) ≤ 0 := by
    have heq : (F.val D)⁻¹ ^ 2 * (2 * (F.val D)⁻¹ * (fderiv ℝ F.val D Y') ^ 2 -
        secondDirDeriv F.val D Y' - 2 * fderiv ℝ F.val D (Y' * D⁻¹ * Y')) =
        secondDirDeriv F.dualVal D⁻¹ B' := by
      rw [h53]; ring
    rwa [heq]
  nlinarith

/-- **Lemma 5.1 (inverse-convex case, `p = 1`)**: reversed inequality when `F.dualΦ` is convex. -/
theorem lemma_5_1_invConvex_one (hconv : ConvexOn ℝ (posCone n) F.dualΦ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hFpos : 0 < F.Φ κ)
    {g P Q A : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1)
    (hA_selfadj : (g * (P * Matrix.diagonal κ * Q)) * A =
      Aᵀ * (g * (P * Matrix.diagonal κ * Q)))
    (lam : ℝ) :
    let W := P * Matrix.diagonal κ * Q
    let Wdot := A * W + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    secondDirDeriv F.val W Wdot + 2 * fderiv ℝ F.val W (Wdot * W⁻¹ * Wdot) ≤
      2 * (F.val W)⁻¹ * (fderiv ℝ F.val W Wdot) ^ 2 := by
  intro W Wdot
  let D := Matrix.diagonal κ
  let μ : Fin n → ℝ := fun a => (κ a)⁻¹
  let Y' := Q * Wdot * P
  let B' := D⁻¹ * Y' * D⁻¹
  have hD_mem : D ∈ F.Ω := F.diag_mem_Ω hκ
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hκ_pos i))
  have hD_inv : D⁻¹ = Matrix.diagonal μ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D, μ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hκ_pos i))]
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hW_inv : W⁻¹ = P * D⁻¹ * Q := by
    refine Matrix.inv_eq_right_inv ?_
    calc W * (P * D⁻¹ * Q)
        = P * D * (Q * P) * D⁻¹ * Q := by simp only [W, D, Matrix.mul_assoc]
      _ = P * (D * D⁻¹) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv D hD_unit, Matrix.mul_one, hPQ]
  have hWdot_conj : P * Y' * Q = Wdot := by
    calc P * (Q * Wdot * P) * Q = (P * Q) * Wdot * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = Wdot := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  have hquad_conj : P * (Y' * D⁻¹ * Y') * Q = Wdot * W⁻¹ * Wdot := by
    rw [hW_inv]
    calc P * (Y' * D⁻¹ * Y') * Q
        = (P * Y' * Q) * (P * D⁻¹ * Q) * (P * Y' * Q) := by
          simp only [Matrix.mul_assoc]
          have h1 : Q * P = 1 := hQP
          calc P * (Y' * (D⁻¹ * (Y' * Q)))
              = P * (Y' * ((Q * P) * (D⁻¹ * ((Q * P) * (Y' * Q))))) := by
                rw [h1, Matrix.one_mul, Matrix.one_mul]
            _ = P * (Y' * (Q * (P * (D⁻¹ * (Q * (P * (Y' * Q))))))) := by
                simp only [Matrix.mul_assoc]
      _ = Wdot * (P * D⁻¹ * Q) * Wdot := by rw [hWdot_conj]
  rw [F.val_conj P Q D hQP hPQ, ← hWdot_conj, F.fderiv_val_conj hD_mem hQP hPQ Y',
    F.secondDirDeriv_val_conj hD_mem hQP hPQ Y', hWdot_conj, ← hquad_conj,
    F.fderiv_val_conj hD_mem hQP hPQ (Y' * D⁻¹ * Y')]
  have h53 := F.eq_5_3_dual_secondDeriv hD_unit hD_mem
    (by rw [F.val_diagonal]; exact ne_of_gt hFpos) Y'
  dsimp only at h53
  have hdual_nn : 0 ≤ secondDirDeriv F.dualVal D⁻¹ B' := by
    rw [hD_inv, F.secondDirDeriv_dualVal_diagonal hκ_pos hκ (ne_of_gt hFpos) B']
    have hμ_pos : μ ∈ posCone n := fun a => inv_pos.mpr (hκ_pos a)
    have h1 : 0 ≤ secondDirDeriv F.dualΦ μ (Matrix.diag B') :=
      secondDirDeriv_nonneg_of_convexOn (isOpen_posCone n) hμ_pos
        (F.contDiffAt_dualΦ hκ_pos hκ (ne_of_gt hFpos)) hconv (Matrix.diag B')
    have h2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        F.dualOffDiagCoeff κ i j * B' i j * B' j i := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hq : 0 ≤ F.dualOffDiagCoeff κ i j :=
        F.dualOffDiagCoeff_nonneg_of_invConvex hconv hκ_pos hκ (ne_of_gt hFpos) hij
      have hB'ij : ∀ a b : Fin n, B' a b = (κ a)⁻¹ * (κ b)⁻¹ * Y' a b := fun a b => by
        simp only [B', hD_inv, μ, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp; ring
          · intro k _ hka; simp [hka.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        · intro k _ hkb; simp [hkb]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      have hB'prod : B' i j * B' j i = ((κ i)⁻¹ * (κ j)⁻¹) ^ 2 * (Y' i j * Y' j i) := by
        rw [hB'ij i j, hB'ij j i]; ring
      have hB'nn : 0 ≤ B' i j * B' j i := by
        rw [hB'prod]
        exact mul_nonneg (sq_nonneg _)
          (lemma_5_1_offDiag_mul_nonneg hκ_pos hQP hPQ hPgP hA_selfadj lam hij)
      calc 0 ≤ F.dualOffDiagCoeff κ i j * (B' i j * B' j i) := mul_nonneg hq hB'nn
        _ = F.dualOffDiagCoeff κ i j * B' i j * B' j i := by ring
    linarith
  have hFD_pos : 0 < F.val D := by rw [F.val_diagonal]; exact hFpos
  have hsq_pos : 0 < (F.val D)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hFD_pos)
  have hineq : 0 ≤ (F.val D)⁻¹ ^ 2 * (2 * (F.val D)⁻¹ * (fderiv ℝ F.val D Y') ^ 2 -
      secondDirDeriv F.val D Y' - 2 * fderiv ℝ F.val D (Y' * D⁻¹ * Y')) := by
    have heq : (F.val D)⁻¹ ^ 2 * (2 * (F.val D)⁻¹ * (fderiv ℝ F.val D Y') ^ 2 -
        secondDirDeriv F.val D Y' - 2 * fderiv ℝ F.val D (Y' * D⁻¹ * Y')) =
        secondDirDeriv F.dualVal D⁻¹ B' := by
      rw [h53]; ring
    rwa [heq]
  nlinarith

/-- **Lemma 5.1 (inverse-concave case, arbitrary `p ≠ 0`)**:
for `f(X) = sgn(p) * c * F(X)^p` (`p ≠ 0`, `c > 0`) and inverse-concave `F`:
`d²f(W)(Wdot, Wdot) + 2 df(W)(Wdot * W⁻¹ * Wdot) ≥ ((p + 1) / p) * f(W)⁻¹ * (df(W)(Wdot))²`. -/
theorem lemma_5_1_invConcave (hconc : ConcaveOn ℝ (posCone n) F.dualΦ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hFpos : 0 < F.Φ κ)
    {g P Q A : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1)
    (hA_selfadj : (g * (P * Matrix.diagonal κ * Q)) * A =
      Aᵀ * (g * (P * Matrix.diagonal κ * Q)))
    (lam : ℝ) {p c : ℝ} (hp : p ≠ 0) (hc : 0 < c) :
    let W := P * Matrix.diagonal κ * Q
    let Wdot := A * W + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn p * c * (F.val X) ^ p
    ((p + 1) / p) * (f W)⁻¹ * (fderiv ℝ f W Wdot) ^ 2 ≤
      secondDirDeriv f W Wdot + 2 * fderiv ℝ f W (Wdot * W⁻¹ * Wdot) := by
  intro W Wdot f
  have hD_mem : Matrix.diagonal κ ∈ F.Ω := F.diag_mem_Ω hκ
  have hW_mem : W ∈ F.Ω := F.conj_mem_Ω hD_mem hQP hPQ
  have hFW_pos : 0 < F.val W := by rw [F.val_conj P Q _ hQP hPQ, F.val_diagonal]; exact hFpos
  have h1 := F.lemma_5_1_invConcave_one hconc hκ_pos hκ hFpos hQP hPQ hPgP hA_selfadj lam
  dsimp only at h1
  rw [F.secondDirDeriv_speed_eq hW_mem hFW_pos hp hc Wdot,
    F.fderiv_speed_apply hW_mem hFW_pos hp (Wdot * W⁻¹ * Wdot)]
  have hfac_pos : 0 < |p| * c * F.val W ^ (p - 1) :=
    mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFW_pos _)
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hfac_pos)
  have hpf : p * f W = |p| * c * F.val W ^ p := by
    simp only [f]
    have hsgn : realSgn p * p = |p| := realSgn_mul_self_of_ne_zero hp
    calc p * (realSgn p * c * F.val W ^ p) = (realSgn p * p) * c * F.val W ^ p := by ring
      _ = |p| * c * F.val W ^ p := by rw [hsgn]
  have hpf_ne : p * f W ≠ 0 := ne_of_gt (by
    rw [hpf]; exact mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFW_pos p))
  have hf_ne : f W ≠ 0 := right_ne_zero_of_mul hpf_ne
  have hF_ne : F.val W ≠ 0 := ne_of_gt hFW_pos
  have hrpow : F.val W ^ (p - 1) = F.val W ^ p * (F.val W)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hFW_pos, Real.rpow_neg_one]
  have h2term : |p| * c * F.val W ^ (p - 1) * (2 * (F.val W)⁻¹ * fderiv ℝ F.val W Wdot ^ 2) =
      (2 / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 := by
    rw [F.fderiv_speed_apply hW_mem hFW_pos hp Wdot, hpf, hrpow]
    have hden : |p| * c * F.val W ^ p ≠ 0 := by rwa [← hpf]
    field_simp [hden, hF_ne]
  have hcombine : ((p + 1) / p) * (f W)⁻¹ * (fderiv ℝ f W Wdot) ^ 2 =
      (2 / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 +
        ((p - 1) / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 := by
    field_simp [hp, hf_ne]; ring
  rw [hcombine, ← h2term]
  linarith

/-- **Lemma 5.1 (inverse-convex case, arbitrary `p ≠ 0`)**: reversed inequality when `F` is
inverse-convex (`ConvexOn ℝ (posCone n) F.dualΦ`). -/
theorem lemma_5_1_invConvex (hconv : ConvexOn ℝ (posCone n) F.dualΦ)
    {κ : Fin n → ℝ} (hκ_pos : κ ∈ posCone n) (hκ : κ ∈ Γ) (hFpos : 0 < F.Φ κ)
    {g P Q A : Matrix (Fin n) (Fin n) ℝ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hPgP : Pᵀ * g * P = 1)
    (hA_selfadj : (g * (P * Matrix.diagonal κ * Q)) * A =
      Aᵀ * (g * (P * Matrix.diagonal κ * Q)))
    (lam : ℝ) {p c : ℝ} (hp : p ≠ 0) (hc : 0 < c) :
    let W := P * Matrix.diagonal κ * Q
    let Wdot := A * W + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn p * c * (F.val X) ^ p
    secondDirDeriv f W Wdot + 2 * fderiv ℝ f W (Wdot * W⁻¹ * Wdot) ≤
      ((p + 1) / p) * (f W)⁻¹ * (fderiv ℝ f W Wdot) ^ 2 := by
  intro W Wdot f
  have hD_mem : Matrix.diagonal κ ∈ F.Ω := F.diag_mem_Ω hκ
  have hW_mem : W ∈ F.Ω := F.conj_mem_Ω hD_mem hQP hPQ
  have hFW_pos : 0 < F.val W := by rw [F.val_conj P Q _ hQP hPQ, F.val_diagonal]; exact hFpos
  have h1 := F.lemma_5_1_invConvex_one hconv hκ_pos hκ hFpos hQP hPQ hPgP hA_selfadj lam
  dsimp only at h1
  rw [F.secondDirDeriv_speed_eq hW_mem hFW_pos hp hc Wdot,
    F.fderiv_speed_apply hW_mem hFW_pos hp (Wdot * W⁻¹ * Wdot)]
  have hfac_pos : 0 < |p| * c * F.val W ^ (p - 1) :=
    mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFW_pos _)
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hfac_pos)
  have hpf : p * f W = |p| * c * F.val W ^ p := by
    simp only [f]
    have hsgn : realSgn p * p = |p| := realSgn_mul_self_of_ne_zero hp
    calc p * (realSgn p * c * F.val W ^ p) = (realSgn p * p) * c * F.val W ^ p := by ring
      _ = |p| * c * F.val W ^ p := by rw [hsgn]
  have hpf_ne : p * f W ≠ 0 := ne_of_gt (by
    rw [hpf]; exact mul_pos (mul_pos (abs_pos.mpr hp) hc) (Real.rpow_pos_of_pos hFW_pos p))
  have hf_ne : f W ≠ 0 := right_ne_zero_of_mul hpf_ne
  have hF_ne : F.val W ≠ 0 := ne_of_gt hFW_pos
  have hrpow : F.val W ^ (p - 1) = F.val W ^ p * (F.val W)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hFW_pos, Real.rpow_neg_one]
  have h2term : |p| * c * F.val W ^ (p - 1) * (2 * (F.val W)⁻¹ * fderiv ℝ F.val W Wdot ^ 2) =
      (2 / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 := by
    rw [F.fderiv_speed_apply hW_mem hFW_pos hp Wdot, hpf, hrpow]
    have hden : |p| * c * F.val W ^ p ≠ 0 := by rwa [← hpf]
    field_simp [hden, hF_ne]
  have hcombine : ((p + 1) / p) * (f W)⁻¹ * (fderiv ℝ f W Wdot) ^ 2 =
      (2 / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 +
        ((p - 1) / (p * f W)) * (fderiv ℝ f W Wdot) ^ 2 := by
    field_simp [hp, hf_ne]; ring
  rw [hcombine, ← h2term]
  linarith

end OperatorCurvatureFn

/-! ## 7. Concrete Examples (`Example 2.11`: Mean Curvature `H = Tr` & 3D Gauss Curvature `K^{1/3}`) -/

/-- **Example 2.11 (i)**: Mean curvature `H(W) = Tr(W) = P_1(W)` as an `OperatorCurvatureFn`
on `posCone n`. -/
def meanCurvatureOp (n : ℕ) : OperatorCurvatureFn n (posCone n) where
  m := 1
  ρ := fun v => v 0
  Ω_ρ := Set.univ
  isOpen_Ω_ρ := isOpen_univ
  ρ_smooth := (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiffOn
  mem_Ω_ρ := fun _ _ => Set.mem_univ _

theorem meanCurvatureOp_val {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (meanCurvatureOp n).val W = W.trace := by
  simp [meanCurvatureOp, OperatorCurvatureFn.val, powerSumMatMap, powerSumMat]

theorem meanCurvatureOp_Φ {n : ℕ} (κ : Fin n → ℝ) :
    (meanCurvatureOp n).Φ κ = ∑ i : Fin n, κ i := by
  simp [meanCurvatureOp, OperatorCurvatureFn.Φ, powerSumMap, powerSumVec]

theorem meanCurvatureOp_gradOp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (meanCurvatureOp n).gradOp W = 1 := by
  dsimp only [OperatorCurvatureFn.gradOp, meanCurvatureOp]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.zero_add, Nat.cast_one, pow_zero, one_mul]
  have hproj : fderiv ℝ (fun v : Fin 1 → ℝ => v 0) (powerSumMatMap 1 W) (Pi.single 0 1) = 1 := by
    let P0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)
    have h := (P0.hasFDerivAt (x := powerSumMatMap 1 W)).fderiv
    change fderiv ℝ P0 (powerSumMatMap 1 W) (Pi.single 0 1) = 1
    rw [h]; simp [P0]
  rw [hproj, one_smul]

theorem meanCurvatureOp_pos {n : ℕ} (hn : 1 ≤ n) {κ : Fin n → ℝ} (hκ : κ ∈ posCone n) :
    0 < (meanCurvatureOp n).Φ κ := by
  rw [meanCurvatureOp_Φ]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ => hκ i) Finset.univ_nonempty

theorem meanCurvatureOp_convex {n : ℕ} :
    ConvexOn ℝ (posCone n) (meanCurvatureOp n).Φ := by
  refine ⟨convex_posCone n, fun x _ y _ a b _ _ _ => ?_⟩
  simp only [meanCurvatureOp_Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact le_rfl

/-- Harmonic-sum concavity: `x ↦ (∑_i x_i⁻¹)⁻¹` is concave on `posCone n` (so `H = Tr` is
inverse-concave!). -/
theorem meanCurvatureOp_invConcave {n : ℕ} (hn : 1 ≤ n) :
    ConcaveOn ℝ (posCone n) (meanCurvatureOp n).dualΦ := by
  refine ⟨convex_posCone n, fun x hx y hy a b ha hb hab => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [OperatorCurvatureFn.dualΦ, meanCurvatureOp_Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- By Cauchy–Schwarz on each coordinate: `1 / (a x_i + b y_i) ≤ ?` No! Prove
  -- `a / S_x + b / S_y ≤ 1 / S_{ax+by}` where `S_z = ∑_i z_i⁻¹`, i.e.
  -- `(a S_y + b S_x) S_{ax+by} ≤ S_x S_y`, or directly:
  -- `a (∑ x_i⁻¹)⁻¹ + b (∑ y_i⁻¹)⁻¹ ≤ (∑ (a x_i + b y_i)⁻¹)⁻¹`!
  -- Using `(a A + b B) * (a/A + b/B) ≥ (a + b)^2 = 1`? Better:
  -- For each `i`: `((a x_i + b y_i)⁻¹) * (a x_i / S_x + b y_i / S_y)...`
  -- Super clean Cauchy–Schwarz: let `α = a / S_x`, `β = b / S_y`!
  -- Wait: for each `i`, `(a / S_x + b / S_y)² / (a x_i + b y_i) ≤ (a / S_x)² / (a x_i) + (b / S_y)² / (b y_i)`!
  -- Wait: `((α + β)² / (a x_i + b y_i)) ≤ α² / (a x_i) + β² / (b y_i)`!
  -- Sum over `i`: `(α + β)² S_{ax+by} ≤ (α² / a) S_x + (β² / b) S_y = a / S_x + b / S_y = α + β`!
  -- Divide by `α + β > 0`: `(α + β) S_{ax+by} ≤ 1`, i.e. `α + β ≤ S_{ax+by}⁻¹`!!
  let Sx : ℝ := ∑ i : Fin n, (x i)⁻¹
  let Sy : ℝ := ∑ i : Fin n, (y i)⁻¹
  let Sxy : ℝ := ∑ i : Fin n, (a * x i + b * y i)⁻¹
  have hSx : 0 < Sx := Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) Finset.univ_nonempty
  have hSy : 0 < Sy := Finset.sum_pos (fun i _ => inv_pos.mpr (hy i)) Finset.univ_nonempty
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hxy_pos : ∀ i : Fin n, 0 < a * x i + b * y i := fun i =>
    add_pos (mul_pos ha' (hx i)) (mul_pos hb' (hy i))
  have hSxy : 0 < Sxy := Finset.sum_pos (fun i _ => inv_pos.mpr (hxy_pos i)) Finset.univ_nonempty
  let α : ℝ := a * Sx⁻¹
  let β : ℝ := b * Sy⁻¹
  have hαβ_pos : 0 < α + β := add_pos (mul_pos ha' (inv_pos.mpr hSx)) (mul_pos hb' (inv_pos.mpr hSy))
  -- Pointwise Sedrakyan inequality: `(α + β)² / (a x_i + b y_i) ≤ α² / (a x_i) + β² / (b y_i)`!
  have hpt : ∀ i : Fin n,
      (α + β) ^ 2 * (a * x i + b * y i)⁻¹ ≤
        (α ^ 2 / a) * (x i)⁻¹ + (β ^ 2 / b) * (y i)⁻¹ := fun i => by
    have h1 : 0 < a * x i := mul_pos ha' (hx i)
    have h2 : 0 < b * y i := mul_pos hb' (hy i)
    have h3 : 0 < a * x i + b * y i := add_pos h1 h2
    have hsed : (α + β) ^ 2 / (a * x i + b * y i) ≤ α ^ 2 / (a * x i) + β ^ 2 / (b * y i) := by
      rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2),
        div_le_div_iff₀ h3 (mul_pos h1 h2)]
      nlinarith [sq_nonneg (α * (b * y i) - β * (a * x i))]
    convert hsed using 1 <;> ring
  have hsum : (α + β) ^ 2 * Sxy ≤ (α ^ 2 / a) * Sx + (β ^ 2 / b) * Sy := by
    simp only [Sxy, Sx, Sy, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hpt i
  have hrhs : (α ^ 2 / a) * Sx + (β ^ 2 / b) * Sy = α + β := by
    simp only [α, β]
    have ha0 : a ≠ 0 := ne_of_gt ha'
    have hb0 : b ≠ 0 := ne_of_gt hb'
    have hSx0 : Sx ≠ 0 := ne_of_gt hSx
    have hSy0 : Sy ≠ 0 := ne_of_gt hSy
    field_simp [ha0, hb0, hSx0, hSy0]
  rw [hrhs] at hsum
  have hle1 : (α + β) * Sxy ≤ 1 := by nlinarith
  have hfinal : α + β ≤ Sxy⁻¹ :=
    le_of_mul_le_mul_right (by rwa [inv_mul_cancel₀ (ne_of_gt hSxy)]) hSxy
  simpa only [α, β, Sx, Sy, Sxy] using hfinal

/-- **3D Gauss curvature root** `K^{1/3}(W) = ((1/6)(P_1(W)^3 - 3 P_1(W) P_2(W) + 2 P_3(W)))^{1/3}`
as a genuine `OperatorCurvatureFn 3 (posCone 3)` (for Section 6 Cross Curvature Flow!). -/
def gaussCurv3DRootOp : OperatorCurvatureFn 3 (posCone 3) where
  m := 3
  ρ := fun v => ((1 / 6 : ℝ) * (v 0 ^ 3 - 3 * v 0 * v 1 + 2 * v 2)) ^ ((1 / 3 : ℝ))
  Ω_ρ := {v : Fin 3 → ℝ | 0 < (1 / 6 : ℝ) * (v 0 ^ 3 - 3 * v 0 * v 1 + 2 * v 2)}
  isOpen_Ω_ρ := by
    refine (isOpen_Ioi (a := (0 : ℝ))).preimage
      (f := fun v : Fin 3 → ℝ => (1 / 6 : ℝ) * (v 0 ^ 3 - 3 * v 0 * v 1 + 2 * v 2)) ?_
    have hc0 : Continuous (fun v : Fin 3 → ℝ => v 0) := continuous_apply (0 : Fin 3)
    have hc1 : Continuous (fun v : Fin 3 → ℝ => v 1) := continuous_apply (1 : Fin 3)
    have hc2 : Continuous (fun v : Fin 3 → ℝ => v 2) := continuous_apply (2 : Fin 3)
    exact continuous_const.mul (((hc0.pow 3).sub ((continuous_const.mul hc0).mul hc1)).add
      (continuous_const.mul hc2))
  ρ_smooth := by
    intro v hv
    have hpoly : ContDiffAt ℝ ∞
        (fun w : Fin 3 → ℝ => (1 / 6 : ℝ) * (w 0 ^ 3 - 3 * w 0 * w 1 + 2 * w 2)) v := by
      have h0 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w 0) v :=
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiffAt
      have h1 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w 1) v :=
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w 2) v :=
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiffAt
      exact contDiffAt_const.mul (((h0.pow 3).sub ((contDiffAt_const.mul h0).mul h1)).add
        (contDiffAt_const.mul h2))
    exact ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hv)).comp v hpoly).contDiffWithinAt
  mem_Ω_ρ := fun κ hκ => by
    change 0 < (1 / 6 : ℝ) * ((powerSumVec 1 κ) ^ 3 - 3 * powerSumVec 1 κ * powerSumVec 2 κ +
      2 * powerSumVec 3 κ)
    have hnewt : (1 / 6 : ℝ) * ((powerSumVec 1 κ) ^ 3 - 3 * powerSumVec 1 κ * powerSumVec 2 κ +
        2 * powerSumVec 3 κ) = κ 0 * κ 1 * κ 2 := by
      simp only [powerSumVec, Fin.sum_univ_three]; ring
    rw [hnewt]
    exact mul_pos (mul_pos (hκ 0) (hκ 1)) (hκ 2)

theorem gaussCurv3DRootOp_Φ (κ : Fin 3 → ℝ) :
    gaussCurv3DRootOp.Φ κ = (κ 0 * κ 1 * κ 2) ^ ((1 / 3 : ℝ)) := by
  simp only [OperatorCurvatureFn.Φ, gaussCurv3DRootOp, powerSumMap, powerSumVec, Fin.sum_univ_three]
  congr 1; norm_num; ring

theorem gaussCurv3DRootOp_val_eq_det (W : Matrix (Fin 3) (Fin 3) ℝ) :
    gaussCurv3DRootOp.val W = W.det ^ ((1 / 3 : ℝ)) := by
  simp only [OperatorCurvatureFn.val, gaussCurv3DRootOp, powerSumMatMap, powerSumMat]
  congr 1
  have hp1 : W ^ 1 = W := pow_one W
  have hp2 : W ^ 2 = W * W := sq W
  have hp3 : W ^ 3 = W * W * W := by rw [pow_succ, sq]
  change (1 / 6 : ℝ) * ((W ^ 1).trace ^ 3 - 3 * (W ^ 1).trace * (W ^ 2).trace +
      2 * (W ^ 3).trace) = W.det
  rw [hp1, hp2, hp3]
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    Matrix.mul_apply]
  ring

theorem gaussCurv3DRootOp_invConcave :
    ConcaveOn ℝ (posCone 3) gaussCurv3DRootOp.dualΦ := by
  -- `dualΦ(x) = ((x₀⁻¹ x₁⁻¹ x₂⁻¹)^(1/3))⁻¹ = (x₀ x₁ x₂)^(1/3)`, concave by weighted AM-GM!
  have hdual_eq : ∀ x ∈ posCone 3, gaussCurv3DRootOp.dualΦ x = (x 0 * x 1 * x 2) ^ ((1 / 3 : ℝ)) := by
    intro x hx
    simp only [OperatorCurvatureFn.dualΦ, gaussCurv3DRootOp_Φ]
    have h0 : 0 < x 0 := hx 0
    have h1 : 0 < x 1 := hx 1
    have h2 : 0 < x 2 := hx 2
    have hprod : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos h0 h1) h2
    have hinv : (x 0)⁻¹ * (x 1)⁻¹ * (x 2)⁻¹ = (x 0 * x 1 * x 2)⁻¹ := by
      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2]
    rw [hinv, Real.inv_rpow (le_of_lt hprod), inv_inv]
  refine ⟨convex_posCone 3, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ posCone 3 := convex_posCone 3 hx hy ha hb hab
  rw [hdual_eq x hx, hdual_eq y hy, hdual_eq _ hxy]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Cube both sides! It suffices to show `(a g_x + b g_y)^3 ≤ (a x_0 + b y_0)(a x_1 + b y_1)(a x_2 + b y_2)`
  -- where `g_x = (x_0 x_1 x_2)^{1/3}`, `g_y = (y_0 y_1 y_2)^{1/3}`!
  let gx : ℝ := (x 0 * x 1 * x 2) ^ ((1 / 3 : ℝ))
  let gy : ℝ := (y 0 * y 1 * y 2) ^ ((1 / 3 : ℝ))
  have hgx_pos : 0 < gx := Real.rpow_pos_of_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)) _
  have hgy_pos : 0 < gy := Real.rpow_pos_of_pos (mul_pos (mul_pos (hy 0) (hy 1)) (hy 2)) _
  have hgx3 : gx ^ 3 = x 0 * x 1 * x 2 := by
    rw [← Real.rpow_natCast gx 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)))]
    norm_num
  have hgy3 : gy ^ 3 = y 0 * y 1 * y 2 := by
    rw [← Real.rpow_natCast gy 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hy 0) (hy 1)) (hy 2)))]
    norm_num
  -- AM-GM on 3 positive reals: `3 u v w ≤ u^3 + v^3 + w^3`!
  have hamgm3 : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → 3 * u * v * w ≤ u ^ 3 + v ^ 3 + w ^ 3 :=
    fun u v w hu hv hw => by
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
  have hcross1 : 3 * gx ^ 2 * gy ≤
      x 0 * x 1 * y 2 + x 0 * y 1 * x 2 + y 0 * x 1 * x 2 := by
    let u := (x 0 * x 1 * y 2) ^ ((1 / 3 : ℝ))
    let v := (x 0 * y 1 * x 2) ^ ((1 / 3 : ℝ))
    let w := (y 0 * x 1 * x 2) ^ ((1 / 3 : ℝ))
    have hu : 0 ≤ u := le_of_lt (Real.rpow_pos_of_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hy 2)) _)
    have hv : 0 ≤ v := le_of_lt (Real.rpow_pos_of_pos (mul_pos (mul_pos (hx 0) (hy 1)) (hx 2)) _)
    have hw : 0 ≤ w := le_of_lt (Real.rpow_pos_of_pos (mul_pos (mul_pos (hy 0) (hx 1)) (hx 2)) _)
    have hu3 : u ^ 3 = x 0 * x 1 * y 2 := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hx 0) (hx 1)) (hy 2)))]; norm_num
    have hv3 : v ^ 3 = x 0 * y 1 * x 2 := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hx 0) (hy 1)) (hx 2)))]; norm_num
    have hw3 : w ^ 3 = y 0 * x 1 * x 2 := by
      rw [← Real.rpow_natCast w 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hy 0) (hx 1)) (hx 2)))]; norm_num
    have huvw : u * v * w = gx ^ 2 * gy := by
      have h1 : (u * v * w) ^ 3 = (gx ^ 2 * gy) ^ 3 := by
        calc (u * v * w) ^ 3 = u ^ 3 * v ^ 3 * w ^ 3 := by ring
          _ = (x 0 * x 1 * x 2) ^ 2 * (y 0 * y 1 * y 2) := by rw [hu3, hv3, hw3]; ring
          _ = (gx ^ 3) ^ 2 * gy ^ 3 := by rw [hgx3, hgy3]
          _ = (gx ^ 2 * gy) ^ 3 := by ring
      have hnn1 : 0 ≤ u * v * w := mul_nonneg (mul_nonneg hu hv) hw
      have hnn2 : 0 ≤ gx ^ 2 * gy := mul_nonneg (sq_nonneg _) (le_of_lt hgy_pos)
      have hpow_inj : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r ^ 3 = s ^ 3 → r = s := fun r s hr hs heq => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (pow_lt_pow_left₀ hlt hr (by norm_num)) heq
        · exact ne_of_gt (pow_lt_pow_left₀ hgt hs (by norm_num)) heq
      exact hpow_inj _ _ hnn1 hnn2 h1
    have h := hamgm3 u v w hu hv hw
    rw [hu3, hv3, hw3] at h
    linarith [show 3 * u * v * w = 3 * gx ^ 2 * gy by linarith [huvw]]
  have hcross2 : 3 * gx * gy ^ 2 ≤
      x 0 * y 1 * y 2 + y 0 * x 1 * y 2 + y 0 * y 1 * x 2 := by
    let u := (x 0 * y 1 * y 2) ^ ((1 / 3 : ℝ))
    let v := (y 0 * x 1 * y 2) ^ ((1 / 3 : ℝ))
    let w := (y 0 * y 1 * x 2) ^ ((1 / 3 : ℝ))
    have hu : 0 ≤ u := le_of_lt (Real.rpow_pos_of_pos (mul_pos (mul_pos (hx 0) (hy 1)) (hy 2)) _)
    have hv : 0 ≤ v := le_of_lt (Real.rpow_pos_of_pos (mul_pos (mul_pos (hy 0) (hx 1)) (hy 2)) _)
    have hw : 0 ≤ w := le_of_lt (Real.rpow_pos_of_pos (mul_pos (mul_pos (hy 0) (hy 1)) (hx 2)) _)
    have hu3 : u ^ 3 = x 0 * y 1 * y 2 := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hx 0) (hy 1)) (hy 2)))]; norm_num
    have hv3 : v ^ 3 = y 0 * x 1 * y 2 := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hy 0) (hx 1)) (hy 2)))]; norm_num
    have hw3 : w ^ 3 = y 0 * y 1 * x 2 := by
      rw [← Real.rpow_natCast w 3, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos (hy 0) (hy 1)) (hx 2)))]; norm_num
    have huvw : u * v * w = gx * gy ^ 2 := by
      have h1 : (u * v * w) ^ 3 = (gx * gy ^ 2) ^ 3 := by
        calc (u * v * w) ^ 3 = u ^ 3 * v ^ 3 * w ^ 3 := by ring
          _ = (x 0 * x 1 * x 2) * (y 0 * y 1 * y 2) ^ 2 := by rw [hu3, hv3, hw3]; ring
          _ = gx ^ 3 * (gy ^ 3) ^ 2 := by rw [hgx3, hgy3]
          _ = (gx * gy ^ 2) ^ 3 := by ring
      have hnn1 : 0 ≤ u * v * w := mul_nonneg (mul_nonneg hu hv) hw
      have hnn2 : 0 ≤ gx * gy ^ 2 := mul_nonneg (le_of_lt hgx_pos) (sq_nonneg _)
      have hpow_inj : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r ^ 3 = s ^ 3 → r = s := fun r s hr hs heq => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (pow_lt_pow_left₀ hlt hr (by norm_num)) heq
        · exact ne_of_gt (pow_lt_pow_left₀ hgt hs (by norm_num)) heq
      exact hpow_inj _ _ hnn1 hnn2 h1
    have h := hamgm3 u v w hu hv hw
    rw [hu3, hv3, hw3] at h
    linarith [show 3 * u * v * w = 3 * gx * gy ^ 2 by linarith [huvw]]
  have hcube : (a * gx + b * gy) ^ 3 ≤
      (a * x 0 + b * y 0) * (a * x 1 + b * y 1) * (a * x 2 + b * y 2) := by
    have hexp1 : (a * gx + b * gy) ^ 3 =
        a ^ 3 * gx ^ 3 + a ^ 2 * b * (3 * gx ^ 2 * gy) +
          a * b ^ 2 * (3 * gx * gy ^ 2) + b ^ 3 * gy ^ 3 := by ring
    have hexp2 : (a * x 0 + b * y 0) * (a * x 1 + b * y 1) * (a * x 2 + b * y 2) =
        a ^ 3 * (x 0 * x 1 * x 2) +
          a ^ 2 * b * (x 0 * x 1 * y 2 + x 0 * y 1 * x 2 + y 0 * x 1 * x 2) +
          a * b ^ 2 * (x 0 * y 1 * y 2 + y 0 * x 1 * y 2 + y 0 * y 1 * x 2) +
          b ^ 3 * (y 0 * y 1 * y 2) := by ring
    rw [hexp1, hexp2, hgx3, hgy3]
    have ha2b : 0 ≤ a ^ 2 * b := mul_nonneg (sq_nonneg _) hb
    have hab2 : 0 ≤ a * b ^ 2 := mul_nonneg ha (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hcross1 ha2b, mul_le_mul_of_nonneg_left hcross2 hab2]
  have hnn_lhs : 0 ≤ a * gx + b * gy := add_nonneg (mul_nonneg ha (le_of_lt hgx_pos))
    (mul_nonneg hb (le_of_lt hgy_pos))
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg hnn_lhs 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (a * gx + b * gy) 3, ← Real.rpow_mul hnn_lhs] at hrpow_le
  simpa [gx, gy] using hrpow_le

end HarnackFlows


