import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pairing
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Intrinsic Flow Calculus in Riemannian and Lorentzian Manifolds (Sections 2 & 3.1–3.2)

This module establishes the genuine intrinsic differential geometry of a hypersurface curvature
flow `x : M × (0, T) → N` into an arbitrary smooth Riemannian or Lorentzian manifold `(N, gN)`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`):

1. **Semi-Riemannian curvature symmetries & differentiation along a map**:
   - `nondegRm`, `nondegDRm`, skew-symmetry in the first and last pairs, first Bianchi identity,
     pair-interchange symmetry, and the covariant product rules along any smooth map `f : P → N`
     for both `gN` and `nondegRm gN`.
2. **Product-manifold `M × ℝ` pullback calculus**:
   - Lifting `∂_t` and spatial fields `X` to `M × ℝ` via `TauCeti.Manifold.prodVectorField`,
     with `[∂_t, lift X] = 0` and `[lift X, lift Y] = lift [X, Y]`, mixed partial symmetry,
     pulled-back torsion (`D_t (x_* X) = D_X ẋ`), pulled-back curvature commutators, slice/fiber
     invariance of `Dx` and `Dt`, and Cramer-rule smoothness of musical isomorphisms / tangential
     projections.
3. **`NormalStaticFlow` structure** for the normal-static curvature flow (Eq. (1.1)/(3.1))
   `ẋ = -σ f ν - x_* V` (`V = grad_h f`, `gN(ν, ν) = σ ∈ {-1, 1}`):
   - **Proved** Weingarten formula (2.2), symmetry of `h`, Gauss formula (2.1) (both static and
     time-dependent), and Codazzi (2.4);
   - **Proved** Eq. (3.2)–(3.3) (`D_X ẋ = -x_* (A X)` with `A X = σ f W X + ∇_X V`),
   - **Proved** `Dt_dx_timeField` (`D_t (x_* Z) = x_* (Ż - A Z)`),
   - **Proved** Lemma 3.1 (`B(X, Y) = B(Y, X) + f⁻¹ Rm(ẋ, ν, X, Y) = B(Y, X) + f⁻¹ Λ(X, Y) - f⁻¹ Λ(Y, X)`),
   - **Proved** Lemma 3.2 (all 7 equations (3.4)–(3.10)), including **`D_t ν = 0`**,
   - Constructed the affine connection `∇̂_X Y = ∇_X Y + g̃(X, Y) V` (with proved `affine_gauss`)
     and symmetric difference tensor `D = ∇̂ - ∇̃` (`diffTensor_symm`).
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-! ## 1. Semi-Riemannian Curvature Symmetries & Product Rules Along a Map -/

section SemiRiemannianCurvature

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  (gN : ContMDiffNondegenerateMetric (I := IN) (M := N))

omit [T2Space N] in
/-- Smoothness instance for the Levi-Civita connection of a smooth nondegenerate metric `gN`. -/
lemma nondegLCContMDiff :
    CovariantDerivative.ContMDiffCovariantDerivative gN.leviCivitaConnection ∞ :=
  gN.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The `(0, 4)` Riemann curvature tensor `Rm(u, v, w, z) = gN(R(u, v) w, z)` of a smooth
semi-Riemannian manifold `(N, gN)` (Riemannian or Lorentzian, matching Eq. (2.3)). -/
def nondegRm (y : N) (u v w z : TangentSpace IN y) : ℝ :=
  letI := nondegLCContMDiff gN
  gN y (gN.leviCivitaConnection.curvatureTensor y u v w) z

/-- The `(0, 5)` covariant derivative `(∇̄_dir Rm)(u, v, w, z) = gN((∇̄_dir R)(u, v) w, z)` of a
smooth semi-Riemannian manifold `(N, gN)`. -/
def nondegDRm (y : N) (dir u v w z : TangentSpace IN y) : ℝ :=
  letI := nondegLCContMDiff gN
  gN y (gN.leviCivitaConnection.derivCurvatureTensor gN.leviCivitaConnection y dir u v w) z

section
omit [FiniteDimensional ℝ EN] [T2Space N]

/-- Metric symmetry `gN y u v = gN y v u`. -/
lemma nondeg_symm (y : N) (u v : TangentSpace IN y) : gN y u v = gN y v u :=
  gN.apply_comm y u v

/-- Pairing two smooth vector fields on `N` with `gN` is smooth. -/
lemma nondeg_contMDiff_apply {U V : ∀ q : N, TangentSpace IN q}
    (hU : ContMDiff IN IN.tangent ∞ (fun q => TotalSpace.mk' EN q (U q)))
    (hV : ContMDiff IN IN.tangent ∞ (fun q => TotalSpace.mk' EN q (V q))) :
    ContMDiff IN 𝓘(ℝ) ∞ (fun q => gN q (U q) (V q)) := fun q =>
  ((gN.contMDiff q).contMDiffWithinAt.clm_bundle_apply₂_trivial
    (hU q).contMDiffWithinAt (hV q).contMDiffWithinAt).contMDiffAt Filter.univ_mem

/-- Pairing two sections along a smooth map `f : P → N` with `gN` is smooth at `p`. -/
lemma nondeg_contMDiffAt_alongMap
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {f : P → N} {p : P} (hf : ContMDiffAt IP IN ∞ f p)
    {V W : ∀ q : P, TangentSpace IN (f q)}
    (hV : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (V q)) p)
    (hW : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (W q)) p) :
    ContMDiffAt IP 𝓘(ℝ) ∞ (fun q => gN (f q) (V q) (W q)) p :=
  (((gN.contMDiff (f p)).comp p hf).contMDiffWithinAt.clm_bundle_apply₂_trivial
    hV.contMDiffWithinAt hW.contMDiffWithinAt).contMDiffAt Filter.univ_mem

end

omit [T2Space N] in
/-- Pairing two differentiable sections along a differentiable map `f : P → N` with `gN` is
differentiable at `p`. -/
lemma nondeg_mdifferentiableAt_alongMap
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {f : P → N} {p : P} (hf : MDifferentiableAt IP IN f p)
    {V W : ∀ q : P, TangentSpace IN (f q)}
    (hV : MDifferentiableAt IP IN.tangent (fun q => TotalSpace.mk' EN (f q) (V q)) p)
    (hW : MDifferentiableAt IP IN.tangent (fun q => TotalSpace.mk' EN (f q) (W q)) p) :
    MDifferentiableAt IP 𝓘(ℝ) (fun q => gN (f q) (V q) (W q)) p := by
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (f p)
  exact TauCeti.Manifold.mdifferentiableAt_apply_of_mdifferentiableAt_sectionCoord
    (b := fun z => gN z) (fun Y Z hY hZ => gN.mdifferentiableAt_apply (by simp) hY hZ)
    hf (mdifferentiableAt_sectionCoord f V hV he) (mdifferentiableAt_sectionCoord f W hW he)

/-- Antisymmetry in the first two slots: `Rm(u, v, w, z) = -Rm(v, u, w, z)`. -/
theorem nondegRm_skew_first (y : N) (u v w z : TangentSpace IN y) :
    nondegRm gN y u v w z = -nondegRm gN y v u w z := by
  have := nondegLCContMDiff gN
  unfold nondegRm
  have h := congrArg (fun L => L w) (gN.leviCivitaConnection.curvatureTensor_antisymm y u v)
  change gN.leviCivitaConnection.curvatureTensor y u v w =
    -(gN.leviCivitaConnection.curvatureTensor y v u w) at h
  rw [h, map_neg]
  rfl

/-- Diagonal vanishing in the first two slots: `Rm(u, u, w, z) = 0`. -/
theorem nondegRm_self_first (y : N) (u w z : TangentSpace IN y) :
    nondegRm gN y u u w z = 0 := by
  have h := nondegRm_skew_first gN y u u w z
  linarith

/-- First Bianchi identity for any smooth semi-Riemannian manifold `(N, gN)`:
`Rm(u, v, w, z) + Rm(v, w, u, z) + Rm(w, u, v, z) = 0`. -/
theorem nondegRm_firstBianchi (y : N) (u v w z : TangentSpace IN y) :
    nondegRm gN y u v w z + nondegRm gN y v w u z + nondegRm gN y w u v z = 0 := by
  have := nondegLCContMDiff gN
  have hcyc : gN.leviCivitaConnection.curvatureTensor y u v w +
      gN.leviCivitaConnection.curvatureTensor y v w u +
      gN.leviCivitaConnection.curvatureTensor y w u v = 0 :=
    gN.leviCivitaConnection.curvatureTensor_cyclic_eq_zero
      gN.isLeviCivitaConnection_leviCivitaConnection.torsion y u v w
  unfold nondegRm
  have h0 : gN y (gN.leviCivitaConnection.curvatureTensor y u v w +
      gN.leviCivitaConnection.curvatureTensor y v w u +
      gN.leviCivitaConnection.curvatureTensor y w u v) z = 0 := by
    rw [hcyc]; exact congrArg (fun L => L z) (map_zero (gN y))
  simpa only [map_add, FunLike.coe_add, Pi.add_apply] using h0

/-- Antisymmetry in the last two slots: `Rm(u, v, w, z) = -Rm(u, v, z, w)` for ANY smooth
semi-Riemannian manifold `(N, gN)`. -/
theorem nondegRm_skew_last (y : N) (u v w z : TangentSpace IN y) :
    nondegRm gN y u v w z = -nondegRm gN y u v z w := by
  have := nondegLCContMDiff gN
  have : IsManifold IN (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have hcompat := gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let cov := gN.leviCivitaConnection
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq IN EN ∞ u
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq IN EN ∞ v
  obtain ⟨S, hS, hsS⟩ := exists_contMDiff_section_eq IN EN ∞ w
  obtain ⟨T, hT, htT⟩ := exists_contMDiff_section_eq IN EN ∞ z
  have hcov_sm {U V : ∀ q : N, TangentSpace IN q}
      (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
      CMDiff ∞ (T% (fun q => cov V q (U q))) :=
    cov.contMDiff_apply (n := ∞) hU (by simpa using hV)
  have hpair_sm {U V : ∀ q : N, TangentSpace IN q}
      (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
      ContMDiff IN 𝓘(ℝ) ∞ (fun q => gN q (U q) (V q)) :=
    nondeg_contMDiff_apply gN hU hV
  have hXY : ∀ q : N, mvfderiv IN (fun p => gN p (S p) (T p)) q (Y q) =
      gN q (cov S q (Y q)) (T q) + gN q (S q) (cov T q (Y q)) := fun q =>
    hcompat.mvfderiv_eq (hS.mdifferentiable (by simp) q) (hT.mdifferentiable (by simp) q) (Y q)
  have hYX : ∀ q : N, mvfderiv IN (fun p => gN p (S p) (T p)) q (X q) =
      gN q (cov S q (X q)) (T q) + gN q (S q) (cov T q (X q)) := fun q =>
    hcompat.mvfderiv_eq (hS.mdifferentiable (by simp) q) (hT.mdifferentiable (by simp) q) (X q)
  have hbr : mvfderiv IN (fun p => gN p (S p) (T p)) y (mlieBracket IN X Y y) =
      gN y (cov S y (mlieBracket IN X Y y)) (T y) +
        gN y (S y) (cov T y (mlieBracket IN X Y y)) :=
    hcompat.mvfderiv_eq (hS.mdifferentiable (by simp) y) (hT.mdifferentiable (by simp) y)
      (mlieBracket IN X Y y)
  have hcomm := mvfderiv_mlieBracket ((hpair_sm hS hT y).of_le (by simp : minSmoothness ℝ 2 ≤ ∞))
    le_rfl (hX.mdifferentiable (by simp) y) (hY.mdifferentiable (by simp) y)
  have h1 : mvfderiv IN (fun q => mvfderiv IN (fun p => gN p (S p) (T p)) q (Y q)) y (X y) =
      gN y (cov (fun q => cov S q (Y q)) y (X y)) (T y) +
        gN y (cov S y (Y y)) (cov T y (X y)) +
      (gN y (cov S y (X y)) (cov T y (Y y)) +
        gN y (S y) (cov (fun q => cov T q (Y q)) y (X y))) := by
    have hfun : (fun q => mvfderiv IN (fun p => gN p (S p) (T p)) q (Y q)) =
        fun q => gN q (cov S q (Y q)) (T q) + gN q (S q) (cov T q (Y q)) := funext hXY
    rw [hfun, mvfderiv_fun_add
      ((hpair_sm (hcov_sm hY hS) hT).mdifferentiable (by simp) y)
      ((hpair_sm hS (hcov_sm hY hT)).mdifferentiable (by simp) y)]
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [hcompat.mvfderiv_eq ((hcov_sm hY hS).mdifferentiable (by simp) y) (hT.mdifferentiable (by simp) y) (X y),
      hcompat.mvfderiv_eq (hS.mdifferentiable (by simp) y) ((hcov_sm hY hT).mdifferentiable (by simp) y) (X y)]
  have h2 : mvfderiv IN (fun q => mvfderiv IN (fun p => gN p (S p) (T p)) q (X q)) y (Y y) =
      gN y (cov (fun q => cov S q (X q)) y (Y y)) (T y) +
        gN y (cov S y (X y)) (cov T y (Y y)) +
      (gN y (cov S y (Y y)) (cov T y (X y)) +
        gN y (S y) (cov (fun q => cov T q (X q)) y (Y y))) := by
    have hfun : (fun q => mvfderiv IN (fun p => gN p (S p) (T p)) q (X q)) =
        fun q => gN q (cov S q (X q)) (T q) + gN q (S q) (cov T q (X q)) := funext hYX
    rw [hfun, mvfderiv_fun_add
      ((hpair_sm (hcov_sm hX hS) hT).mdifferentiable (by simp) y)
      ((hpair_sm hS (hcov_sm hX hT)).mdifferentiable (by simp) y)]
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [hcompat.mvfderiv_eq ((hcov_sm hX hS).mdifferentiable (by simp) y) (hT.mdifferentiable (by simp) y) (Y y),
      hcompat.mvfderiv_eq (hS.mdifferentiable (by simp) y) ((hcov_sm hX hT).mdifferentiable (by simp) y) (Y y)]
  have hsum : gN y (cov.curvatureOperator X Y S y) (T y) +
      gN y (S y) (cov.curvatureOperator X Y T y) = 0 := by
    simp only [CovariantDerivative.curvatureOperator_apply, map_sub, FunLike.coe_sub, Pi.sub_apply]
    linarith
  rw [← cov.curvatureTensor_apply y hX hY hS, ← cov.curvatureTensor_apply y hX hY hT,
    hxX, hyY, hsS, htT] at hsum
  unfold nondegRm
  rw [nondeg_symm gN y w] at hsum
  linarith

/-- Diagonal vanishing in the last two slots: `Rm(u, v, w, w) = 0`. -/
theorem nondegRm_self_last (y : N) (u v w : TangentSpace IN y) :
    nondegRm gN y u v w w = 0 := by
  have h := nondegRm_skew_last gN y u v w w
  linarith

/-- Pair-interchange symmetry `Rm(u, v, w, z) = Rm(w, z, u, v)`. -/
theorem nondegRm_pair_symm (y : N) (u v w z : TangentSpace IN y) :
    nondegRm gN y u v w z = nondegRm gN y w z u v := by
  have b1 := nondegRm_firstBianchi gN y u v w z
  have b2 := nondegRm_firstBianchi gN y v w z u
  have b3 := nondegRm_firstBianchi gN y w z u v
  have b4 := nondegRm_firstBianchi gN y z u v w
  have s1 := nondegRm_skew_last gN y v w u z
  have s2 := nondegRm_skew_last gN y z u w v
  have s3 := nondegRm_skew_first gN y w u v z
  have s4 := nondegRm_skew_last gN y u w v z
  have s5 := nondegRm_skew_first gN y z v w u
  have s6 := nondegRm_skew_last gN y v z w u
  have s7 := nondegRm_skew_last gN y w z v u
  have s8 := nondegRm_skew_last gN y u v z w
  linarith

omit [T2Space N] in
/-- Metric product rule along any smooth map `f : P → N` for any smooth nondegenerate metric `gN`. -/
theorem nondeg_mvfderiv_alongMap
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
    {f : P → N} {p : P} (hf : MDifferentiableAt IP IN f p)
    {V W : ∀ q : P, TangentSpace IN (f q)}
    (hV : MDifferentiableAt IP IN.tangent (fun q => TotalSpace.mk' EN (f q) (V q)) p)
    (hW : MDifferentiableAt IP IN.tangent (fun q => TotalSpace.mk' EN (f q) (W q)) p)
    (v : TangentSpace IP p) :
    mvfderiv IP (fun q => gN (f q) (V q) (W q)) p v =
      gN (f p) (gN.leviCivitaConnection.alongMap IP f V p v) (W p) +
        gN (f p) (V p) (gN.leviCivitaConnection.alongMap IP f W p v) := by
  have hcompat := gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (f p)
  have hVc := mdifferentiableAt_sectionCoord f V hV he
  have hWc := mdifferentiableAt_sectionCoord f W hW he
  exact gN.leviCivitaConnection.mvfderiv_apply_alongMap (b := fun z => gN z)
    (fun Y Z hY hZ => gN.mdifferentiableAt_apply (by simp) hY hZ)
    (fun Y Z hY hZ u => hcompat.mvfderiv_eq hY hZ u) hf hVc hWc v

/-- Curvature product rule along any smooth map `f : P → N` for any smooth semi-Riemannian
manifold `(N, gN)`. -/
theorem nondeg_mvfderiv_Rm_alongMap
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {f : P → N} {p : P} (hf : ContMDiffAt IP IN ∞ f p)
    {S₁ S₂ S₃ S₄ : ∀ q : P, TangentSpace IN (f q)}
    (hS₁ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₁ q)) p)
    (hS₂ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₂ q)) p)
    (hS₃ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₃ q)) p)
    (hS₄ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₄ q)) p)
    (v : TangentSpace IP p) :
    let cov := gN.leviCivitaConnection
    mvfderiv IP (fun q => nondegRm gN (f q) (S₁ q) (S₂ q) (S₃ q) (S₄ q)) p v =
      nondegDRm gN (f p) (mfderiv IP IN f p v) (S₁ p) (S₂ p) (S₃ p) (S₄ p) +
        nondegRm gN (f p) (cov.alongMap IP f S₁ p v) (S₂ p) (S₃ p) (S₄ p) +
        nondegRm gN (f p) (S₁ p) (cov.alongMap IP f S₂ p v) (S₃ p) (S₄ p) +
        nondegRm gN (f p) (S₁ p) (S₂ p) (cov.alongMap IP f S₃ p v) (S₄ p) +
        nondegRm gN (f p) (S₁ p) (S₂ p) (S₃ p) (cov.alongMap IP f S₄ p v) := by
  intro cov
  have := nondegLCContMDiff gN
  let e := trivializationAt EN (TangentSpace IN) (f p)
  let β := Module.finBasis ℝ EN
  have he : f p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (f p)
  let F : Fin (Module.finrank ℝ EN) → ∀ z : N, TangentSpace IN z :=
    fun i => FiberBundle.contMDiffExtend IN EN (e.symmL ℝ (f p) (β i))
  have hF_sm : ∀ i, CMDiff ∞ (T% (F i)) := fun i =>
    FiberBundle.contMDiff_contMDiffExtend IN EN _
  have hF_ev : ∀ i, F i =ᶠ[𝓝 (f p)] e.localFrame β i := by
    intro i
    have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend IN EN (e.symmL ℝ (f p) (β i))
    filter_upwards [h1, e.open_baseSet.mem_nhds he] with z hz hzb
    change FiberBundle.contMDiffExtend IN EN (e.symmL ℝ (f p) (β i)) z = _
    rw [hz]
    simp only [FiberBundle.extend, Trivialization.localFrame, hzb, dite_true, e]
    congr 1
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ he]
    exact e.continuousLinearMapAt_symmL (R := ℝ) he (β i)
  have hglobal : ∀ {Y₁ Y₂ Y₃ Y₄ : ∀ z : N, TangentSpace IN z},
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      mvfderiv IP (fun q => nondegRm gN (f q) (Y₁ (f q)) (Y₂ (f q)) (Y₃ (f q)) (Y₄ (f q))) p v =
        nondegDRm gN (f p) (mfderiv IP IN f p v) (Y₁ (f p)) (Y₂ (f p)) (Y₃ (f p)) (Y₄ (f p)) +
          nondegRm gN (f p) (cov Y₁ (f p) (mfderiv IP IN f p v)) (Y₂ (f p)) (Y₃ (f p)) (Y₄ (f p)) +
          nondegRm gN (f p) (Y₁ (f p)) (cov Y₂ (f p) (mfderiv IP IN f p v)) (Y₃ (f p)) (Y₄ (f p)) +
          nondegRm gN (f p) (Y₁ (f p)) (Y₂ (f p)) (cov Y₃ (f p) (mfderiv IP IN f p v)) (Y₄ (f p)) +
          nondegRm gN (f p) (Y₁ (f p)) (Y₂ (f p)) (Y₃ (f p)) (cov Y₄ (f p) (mfderiv IP IN f p v)) := by
    intro Y₁ Y₂ Y₃ Y₄ hY₁ hY₂ hY₃ hY₄
    have hR_sm : CMDiff ∞ (T% (cov.curvatureOperator Y₁ Y₂ Y₃)) :=
      cov.contMDiff_curvatureOperator hY₁ hY₂ hY₃
    have hphi_sm : ContMDiff IN 𝓘(ℝ) ∞
        (fun z => gN z (cov.curvatureOperator Y₁ Y₂ Y₃ z) (Y₄ z)) :=
      nondeg_contMDiff_apply gN hR_sm hY₄
    have hfun : (fun q => nondegRm gN (f q) (Y₁ (f q)) (Y₂ (f q)) (Y₃ (f q)) (Y₄ (f q))) =
        (fun z => gN z (cov.curvatureOperator Y₁ Y₂ Y₃ z) (Y₄ z)) ∘ f := by
      funext q
      exact congrArg (fun ξ => gN (f q) ξ (Y₄ (f q))) (cov.curvatureTensor_apply (f q) hY₁ hY₂ hY₃)
    rw [hfun, mvfderiv_comp_apply p (hphi_sm.mdifferentiable (by simp) (f p))
      (hf.mdifferentiableAt (by simp))]
    have hcompat := gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    rw [hcompat.mvfderiv_eq (hR_sm.mdifferentiable (by simp) (f p))
      (hY₄.mdifferentiable (by simp) (f p)) (mfderiv IP IN f p v)]
    have hdR := cov.derivCurvatureTensor_apply cov (f p) (mfderiv IP IN f p v) hY₁ hY₂ hY₃
    have hcovR : cov (cov.curvatureOperator Y₁ Y₂ Y₃) (f p) (mfderiv IP IN f p v) =
        cov.derivCurvatureTensor cov (f p) (mfderiv IP IN f p v) (Y₁ (f p)) (Y₂ (f p)) (Y₃ (f p)) +
          cov.curvatureTensor (f p) (cov Y₁ (f p) (mfderiv IP IN f p v)) (Y₂ (f p)) (Y₃ (f p)) +
          cov.curvatureTensor (f p) (Y₁ (f p)) (cov Y₂ (f p) (mfderiv IP IN f p v)) (Y₃ (f p)) +
          cov.curvatureTensor (f p) (Y₁ (f p)) (Y₂ (f p)) (cov Y₃ (f p) (mfderiv IP IN f p v)) := by
      rw [hdR]; abel
    rw [hcovR, ← cov.curvatureTensor_apply (f p) hY₁ hY₂ hY₃]
    simp only [nondegDRm, nondegRm, map_add, FunLike.coe_add, Pi.add_apply]
    ring
  have hF_pull : ∀ i, (fun q => F i (f q)) =ᶠ[𝓝 p] (fun q => e.localFrame β i (f q)) := fun i =>
    hf.continuousAt.eventually (hF_ev i)
  let c : ∀ (S : ∀ q : P, TangentSpace IN (f q)), Fin (Module.finrank ℝ EN) → P → ℝ :=
    fun S i q => β.repr (sectionCoord ℝ (F := EN) f S (f p) q) i
  have hc_md : ∀ {S : ∀ q : P, TangentSpace IN (f q)},
      ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S q)) p →
      ∀ i, MDifferentiableAt IP 𝓘(ℝ) (c S i) p := fun {S} hS i =>
    mdifferentiableAt_repr_sectionCoord f S β
      (mdifferentiableAt_sectionCoord f S (hS.mdifferentiableAt (by simp)) he) i
  have hexp : ∀ (S : ∀ q : P, TangentSpace IN (f q)),
      (fun q => ∑ i, c S i q • F i (f q)) =ᶠ[𝓝 p] S := by
    intro S
    have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame f S β hf.continuousAt he
    have hall : ∀ᶠ q in 𝓝 p, ∀ i : Fin (Module.finrank ℝ EN), F i (f q) = e.localFrame β i (f q) :=
      Filter.eventually_all.mpr hF_pull
    filter_upwards [h1, hall] with q hq1 hqF
    rw [hq1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hqF i]
  have halong_exp : ∀ {S : ∀ q : P, TangentSpace IN (f q)},
      ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S q)) p →
      cov.alongMap IP f S p v =
        ∑ i, (mvfderiv IP (c S i) p v • F i (f p) +
          c S i p • cov (F i) (f p) (mfderiv IP IN f p v)) := by
    intro S hS
    have hF_sc : ∀ i, MDifferentiableAt IP 𝓘(ℝ, EN)
        (sectionCoord ℝ (F := EN) f (fun q => F i (f q)) (f p)) p := fun i =>
      mdifferentiableAt_sectionCoord f (fun q => F i (f q))
        (((hF_sm i).mdifferentiable (by simp) (f p)).comp p (hf.mdifferentiableAt (by simp))) he
    rw [cov.alongMap_congr f S (hexp S).symm,
      cov.alongMap_fun_sum f _ _ fun i _ => by
        rw [sectionCoord_fun_smul]
        exact (hc_md hS i).smul (hF_sc i)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cov.alongMap_fun_smul f (fun q => F i (f q)) (c S i) (hc_md hS i) (hF_sc i),
      cov.alongMap_pullback f (hf.mdifferentiableAt (by simp)) ((hF_sm i).mdifferentiable (by simp) (f p))]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    rw [add_comm]
  have hRm_sum : ∀ y (v₁ v₂ v₃ v₄ : Fin (Module.finrank ℝ EN) → TangentSpace IN y),
      nondegRm gN y (∑ i, v₁ i) (∑ j, v₂ j) (∑ k, v₃ k) (∑ l, v₄ l) =
        ∑ i, ∑ j, ∑ k, ∑ l, nondegRm gN y (v₁ i) (v₂ j) (v₃ k) (v₄ l) := by
    intro y v₁ v₂ v₃ v₄
    have h1 : ∀ (a : Fin (Module.finrank ℝ EN) → TangentSpace IN y) b c d,
        nondegRm gN y (∑ i, a i) b c d = ∑ i, nondegRm gN y (a i) b c d := fun a b c d => by
      simp only [nondegRm, map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum]
    have h2 : ∀ a (b : Fin (Module.finrank ℝ EN) → TangentSpace IN y) c d,
        nondegRm gN y a (∑ j, b j) c d = ∑ j, nondegRm gN y a (b j) c d := fun a b c d => by
      simp only [nondegRm, map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum]
    have h3 : ∀ a b (c : Fin (Module.finrank ℝ EN) → TangentSpace IN y) d,
        nondegRm gN y a b (∑ k, c k) d = ∑ k, nondegRm gN y a b (c k) d := fun a b c d => by
      simp only [nondegRm, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have h4 : ∀ a b c (d : Fin (Module.finrank ℝ EN) → TangentSpace IN y),
        nondegRm gN y a b c (∑ l, d l) = ∑ l, nondegRm gN y a b c (d l) := fun a b c d => by
      simp only [nondegRm, map_sum]
    rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3]; refine Finset.sum_congr rfl fun k _ => ?_
    exact h4 _ _ _ _
  have hDRm_sum : ∀ y dir (v₁ v₂ v₃ v₄ : Fin (Module.finrank ℝ EN) → TangentSpace IN y),
      nondegDRm gN y dir (∑ i, v₁ i) (∑ j, v₂ j) (∑ k, v₃ k) (∑ l, v₄ l) =
        ∑ i, ∑ j, ∑ k, ∑ l, nondegDRm gN y dir (v₁ i) (v₂ j) (v₃ k) (v₄ l) := by
    intro y dir v₁ v₂ v₃ v₄
    have h1 : ∀ (a : Fin (Module.finrank ℝ EN) → TangentSpace IN y) b c d,
        nondegDRm gN y dir (∑ i, a i) b c d = ∑ i, nondegDRm gN y dir (a i) b c d := fun a b c d => by
      simp only [nondegDRm, map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum]
    have h2 : ∀ a (b : Fin (Module.finrank ℝ EN) → TangentSpace IN y) c d,
        nondegDRm gN y dir a (∑ j, b j) c d = ∑ j, nondegDRm gN y dir a (b j) c d := fun a b c d => by
      simp only [nondegDRm, map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum]
    have h3 : ∀ a b (c : Fin (Module.finrank ℝ EN) → TangentSpace IN y) d,
        nondegDRm gN y dir a b (∑ k, c k) d = ∑ k, nondegDRm gN y dir a b (c k) d := fun a b c d => by
      simp only [nondegDRm, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have h4 : ∀ a b c (d : Fin (Module.finrank ℝ EN) → TangentSpace IN y),
        nondegDRm gN y dir a b c (∑ l, d l) = ∑ l, nondegDRm gN y dir a b c (d l) := fun a b c d => by
      simp only [nondegDRm, map_sum]
    rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3]; refine Finset.sum_congr rfl fun k _ => ?_
    exact h4 _ _ _ _
  have hRm_ev : (fun q => nondegRm gN (f q) (S₁ q) (S₂ q) (S₃ q) (S₄ q)) =ᶠ[𝓝 p]
      fun q => ∑ i, ∑ j, ∑ k, ∑ l,
        c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q)) := by
    filter_upwards [hexp S₁, hexp S₂, hexp S₃, hexp S₄] with q h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4, hRm_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [nondegRm, map_smul, FunLike.coe_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hRijkl_md : ∀ i j k l, MDifferentiableAt IP 𝓘(ℝ)
      (fun q => nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p := by
    intro i j k l
    have hR_sm : CMDiff ∞ (T% (cov.curvatureOperator (F i) (F j) (F k))) :=
      cov.contMDiff_curvatureOperator (hF_sm i) (hF_sm j) (hF_sm k)
    have hphi := (nondeg_contMDiff_apply gN hR_sm (hF_sm l)).mdifferentiable (by simp) (f p)
    have hfun : (fun q => nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) =
        (fun z => gN z (cov.curvatureOperator (F i) (F j) (F k) z) (F l z)) ∘ f := by
      funext q
      exact congrArg (fun ξ => gN (f q) ξ (F l (f q)))
        (cov.curvatureTensor_apply (f q) (hF_sm i) (hF_sm j) (hF_sm k))
    rw [hfun]
    exact hphi.comp p (hf.mdifferentiableAt (by simp))
  rw [hRm_ev.mvfderiv_eq]
  have hsum_d : mvfderiv IP (fun q => ∑ i, ∑ j, ∑ k, ∑ l,
        c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p v =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (mvfderiv IP (c S₁ i) p v * c S₂ j p * c S₃ k p * c S₄ l p *
          nondegRm gN (f p) (F i (f p)) (F j (f p)) (F k (f p)) (F l (f p)) +
         c S₁ i p * mvfderiv IP (c S₂ j) p v * c S₃ k p * c S₄ l p *
          nondegRm gN (f p) (F i (f p)) (F j (f p)) (F k (f p)) (F l (f p)) +
         c S₁ i p * c S₂ j p * mvfderiv IP (c S₃ k) p v * c S₄ l p *
          nondegRm gN (f p) (F i (f p)) (F j (f p)) (F k (f p)) (F l (f p)) +
         c S₁ i p * c S₂ j p * c S₃ k p * mvfderiv IP (c S₄ l) p v *
          nondegRm gN (f p) (F i (f p)) (F j (f p)) (F k (f p)) (F l (f p)) +
         c S₁ i p * c S₂ j p * c S₃ k p * c S₄ l p *
          mvfderiv IP (fun q => nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p v) := by
    have hmd_term : ∀ i j k l, MDifferentiableAt IP 𝓘(ℝ)
        (fun q => c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p := fun i j k l =>
      ((((hc_md hS₁ i).mul (hc_md hS₂ j)).mul (hc_md hS₃ k)).mul (hc_md hS₄ l)).mul (hRijkl_md i j k l)
    have hmd_k : ∀ i j k, MDifferentiableAt IP 𝓘(ℝ)
        (fun q => ∑ l, c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p := fun i j k => by
      have hs := MDifferentiableAt.sum (t := Finset.univ)
        (f := fun l q => c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q)))
        fun l _ => hmd_term i j k l
      convert hs using 1; ext q; simp only [Finset.sum_apply]
    have hmd_j : ∀ i j, MDifferentiableAt IP 𝓘(ℝ)
        (fun q => ∑ k, ∑ l, c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p := fun i j => by
      have hs := MDifferentiableAt.sum (t := Finset.univ)
        (f := fun k q => ∑ l, c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q)))
        fun k _ => hmd_k i j k
      convert hs using 1; ext q; simp only [Finset.sum_apply]
    have hmd_i : ∀ i, MDifferentiableAt IP 𝓘(ℝ)
        (fun q => ∑ j, ∑ k, ∑ l, c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p := fun i => by
      have hs := MDifferentiableAt.sum (t := Finset.univ)
        (f := fun j q => ∑ k, ∑ l, c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q)))
        fun j _ => hmd_j i j
      convert hs using 1; ext q; simp only [Finset.sum_apply]
    rw [TauCeti.mvfderiv_fun_sum fun i _ => hmd_i i]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TauCeti.mvfderiv_fun_sum fun j _ => hmd_j i j]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TauCeti.mvfderiv_fun_sum fun k _ => hmd_k i j k]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TauCeti.mvfderiv_fun_sum fun l _ => hmd_term i j k l]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := hc_md hS₁ i; have h2 := hc_md hS₂ j; have h3 := hc_md hS₃ k; have h4 := hc_md hS₄ l
    have h5 := hRijkl_md i j k l
    have h12 : MDifferentiableAt IP 𝓘(ℝ) (fun q => c S₁ i q * c S₂ j q) p := h1.mul h2
    have h123 : MDifferentiableAt IP 𝓘(ℝ) (fun q => c S₁ i q * c S₂ j q * c S₃ k q) p := h12.mul h3
    have h1234 : MDifferentiableAt IP 𝓘(ℝ) (fun q => c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q) p := h123.mul h4
    rw [mvfderiv_fun_mul h1234 h5, mvfderiv_fun_mul h123 h4, mvfderiv_fun_mul h12 h3, mvfderiv_fun_mul h1 h2]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum_d]
  have hS1p : S₁ p = ∑ i, c S₁ i p • F i (f p) := (hexp S₁).self_of_nhds.symm
  have hS2p : S₂ p = ∑ j, c S₂ j p • F j (f p) := (hexp S₂).self_of_nhds.symm
  have hS3p : S₃ p = ∑ k, c S₃ k p • F k (f p) := (hexp S₃).self_of_nhds.symm
  have hS4p : S₄ p = ∑ l, c S₄ l p • F l (f p) := (hexp S₄).self_of_nhds.symm
  rw [halong_exp hS₁, halong_exp hS₂, halong_exp hS₃, halong_exp hS₄]
  conv_rhs => rw [hS1p, hS2p, hS3p, hS4p]
  rw [hDRm_sum, hRm_sum, hRm_sum, hRm_sum, hRm_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hglobal (hF_sm i) (hF_sm j) (hF_sm k) (hF_sm l)]
  simp only [nondegDRm, nondegRm, map_add, map_smul, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Smoothness of `nondegRm gN (f q) (S₁ q) (S₂ q) (S₃ q) (S₄ q)` along a smooth map `f : P → N`. -/
theorem nondeg_contMDiffAt_Rm_alongMap
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {f : P → N} {p : P} (hf : ContMDiffAt IP IN ∞ f p)
    {S₁ S₂ S₃ S₄ : ∀ q : P, TangentSpace IN (f q)}
    (hS₁ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₁ q)) p)
    (hS₂ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₂ q)) p)
    (hS₃ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₃ q)) p)
    (hS₄ : ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S₄ q)) p) :
    ContMDiffAt IP 𝓘(ℝ) ∞ (fun q => nondegRm gN (f q) (S₁ q) (S₂ q) (S₃ q) (S₄ q)) p := by
  have := nondegLCContMDiff gN
  let cov := gN.leviCivitaConnection
  let e := trivializationAt EN (TangentSpace IN) (f p)
  let β := Module.finBasis ℝ EN
  have he : f p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (f p)
  let F : Fin (Module.finrank ℝ EN) → ∀ z : N, TangentSpace IN z :=
    fun i => FiberBundle.contMDiffExtend IN EN (e.symmL ℝ (f p) (β i))
  have hF_sm : ∀ i, CMDiff ∞ (T% (F i)) := fun i =>
    FiberBundle.contMDiff_contMDiffExtend IN EN _
  have hF_ev : ∀ i, F i =ᶠ[𝓝 (f p)] e.localFrame β i := by
    intro i
    have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend IN EN (e.symmL ℝ (f p) (β i))
    filter_upwards [h1, e.open_baseSet.mem_nhds he] with z hz hzb
    change FiberBundle.contMDiffExtend IN EN (e.symmL ℝ (f p) (β i)) z = _
    rw [hz]
    simp only [FiberBundle.extend, Trivialization.localFrame, hzb, dite_true, e]
    congr 1; rw [← e.continuousLinearMapAt_apply_of_mem ℝ he]
    exact e.continuousLinearMapAt_symmL (R := ℝ) he (β i)
  let c : ∀ (S : ∀ q : P, TangentSpace IN (f q)), Fin (Module.finrank ℝ EN) → P → ℝ :=
    fun S i q => β.repr (sectionCoord ℝ (F := EN) f S (f p) q) i
  have hc_sm : ∀ {S : ∀ q : P, TangentSpace IN (f q)},
      ContMDiffAt IP IN.tangent ∞ (fun q => TotalSpace.mk' EN (f q) (S q)) p →
      ∀ i, ContMDiffAt IP 𝓘(ℝ) ∞ (c S i) p := fun {S} hS i =>
    ((β.coord i).toContinuousLinearMap.contMDiff.contMDiffAt).comp p
      (contMDiffAt_sectionCoord f S hS he)
  have hexp : ∀ (S : ∀ q : P, TangentSpace IN (f q)),
      (fun q => ∑ i, c S i q • F i (f q)) =ᶠ[𝓝 p] S := by
    intro S
    have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame f S β hf.continuousAt he
    have hall : ∀ᶠ q in 𝓝 p, ∀ i : Fin (Module.finrank ℝ EN), F i (f q) = e.localFrame β i (f q) :=
      Filter.eventually_all.mpr fun i => hf.continuousAt.eventually (hF_ev i)
    filter_upwards [h1, hall] with q hq1 hqF
    rw [hq1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hqF i]
  have hRijkl_sm : ∀ i j k l, ContMDiffAt IP 𝓘(ℝ) ∞
      (fun q => nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p := by
    intro i j k l
    have hR_sm : CMDiff ∞ (T% (cov.curvatureOperator (F i) (F j) (F k))) :=
      cov.contMDiff_curvatureOperator (hF_sm i) (hF_sm j) (hF_sm k)
    have hphi := (nondeg_contMDiff_apply gN hR_sm (hF_sm l)) (f p)
    have hfun : (fun q => nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) =
        (fun z => gN z (cov.curvatureOperator (F i) (F j) (F k) z) (F l z)) ∘ f := by
      funext q
      exact congrArg (fun ξ => gN (f q) ξ (F l (f q)))
        (cov.curvatureTensor_apply (f q) (hF_sm i) (hF_sm j) (hF_sm k))
    rw [hfun]
    exact hphi.comp p hf
  have hsum_sm : ContMDiffAt IP 𝓘(ℝ) ∞
      (fun q => ∑ i, ∑ j, ∑ k, ∑ l,
        c S₁ i q * c S₂ j q * c S₃ k q * c S₄ l q *
          nondegRm gN (f q) (F i (f q)) (F j (f q)) (F k (f q)) (F l (f q))) p :=
    ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ContMDiffAt.sum fun k _ =>
      ContMDiffAt.sum fun l _ =>
        ((((hc_sm hS₁ i).mul (hc_sm hS₂ j)).mul (hc_sm hS₃ k)).mul (hc_sm hS₄ l)).mul
          (hRijkl_sm i j k l)
  refine hsum_sm.congr_of_eventuallyEq ?_
  filter_upwards [hexp S₁, hexp S₂, hexp S₃, hexp S₄] with q h1 h2 h3 h4
  rw [← h1, ← h2, ← h3, ← h4]
  have hRm_sum : ∀ y (v₁ v₂ v₃ v₄ : Fin (Module.finrank ℝ EN) → TangentSpace IN y),
      nondegRm gN y (∑ i, v₁ i) (∑ j, v₂ j) (∑ k, v₃ k) (∑ l, v₄ l) =
        ∑ i, ∑ j, ∑ k, ∑ l, nondegRm gN y (v₁ i) (v₂ j) (v₃ k) (v₄ l) := by
    intro y v₁ v₂ v₃ v₄
    have h1 : ∀ (a : Fin (Module.finrank ℝ EN) → TangentSpace IN y) b c d,
        nondegRm gN y (∑ i, a i) b c d = ∑ i, nondegRm gN y (a i) b c d := fun a b c d => by
      simp only [nondegRm, map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum]
    have h2 : ∀ a (b : Fin (Module.finrank ℝ EN) → TangentSpace IN y) c d,
        nondegRm gN y a (∑ j, b j) c d = ∑ j, nondegRm gN y a (b j) c d := fun a b c d => by
      simp only [nondegRm, map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum]
    have h3 : ∀ a b (c : Fin (Module.finrank ℝ EN) → TangentSpace IN y) d,
        nondegRm gN y a b (∑ k, c k) d = ∑ k, nondegRm gN y a b (c k) d := fun a b c d => by
      simp only [nondegRm, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have h4 : ∀ a b c (d : Fin (Module.finrank ℝ EN) → TangentSpace IN y),
        nondegRm gN y a b c (∑ l, d l) = ∑ l, nondegRm gN y a b c (d l) := fun a b c d => by
      simp only [nondegRm, map_sum]
    rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3]; refine Finset.sum_congr rfl fun k _ => ?_
    exact h4 _ _ _ _
  rw [hRm_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [nondegRm, map_smul, FunLike.coe_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

end SemiRiemannianCurvature

/-! ## 2. Product Manifold `M × ℝ` Lifting & Smooth Local-Frame Inversion -/

section ProductManifoldLifting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Constant unit vector field `t ↦ 1` on `ℝ`. -/
def oneField : ∀ t : ℝ, TangentSpace 𝓘(ℝ) t := fun _ => (1 : ℝ)

/-- The unit time vector field `∂_t = (0, 1)` on `M × ℝ`, defined via `prodVectorField`. -/
def dtField : ∀ p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p :=
  prodVectorField (I := I) (J := 𝓘(ℝ)) (0 : ∀ y : M, TangentSpace I y) oneField

/-- Horizontal lift of a spatial vector field `X` on `M` to `M × ℝ`. -/
def liftField (X : ∀ y : M, TangentSpace I y) : ∀ p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ)) p :=
  prodVectorField (I := I) (J := 𝓘(ℝ)) X (0 : ∀ t : ℝ, TangentSpace 𝓘(ℝ) t)

lemma contMDiff_oneField :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t : ℝ => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) t (oneField t)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

lemma contMDiff_zeroField_real :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t : ℝ => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) t ((0 : ∀ s : ℝ, TangentSpace 𝓘(ℝ) s) t)) :=
  contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma contMDiff_dtField :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun p : M × ℝ => TotalSpace.mk' (E × ℝ) p (dtField I p)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace I)) contMDiff_oneField

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma contMDiff_liftField {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun p : M × ℝ => TotalSpace.mk' (E × ℝ) p (liftField I X p)) :=
  contMDiff_prodVectorField hX contMDiff_zeroField_real

omit [T2Space M] in
/-- `[∂_t, lift X] = 0` on `M × ℝ`! -/
theorem mlieBracket_dtField_liftField {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))) (p : M × ℝ) :
    mlieBracket (I.prod 𝓘(ℝ)) (dtField I) (liftField I X) p = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [mlieBracket_swap_apply]
  have h := mlieBracket_prodVectorField_horizontal_vertical
    (I := I) (J := 𝓘(ℝ)) (p := p)
    (hX.mdifferentiable (by simp) p.1) (contMDiff_oneField.mdifferentiable (by simp) p.2)
  change -(mlieBracket (I.prod 𝓘(ℝ)) (prodVectorField X 0) (prodVectorField 0 oneField) p) = 0
  rw [h, neg_zero]

omit [T2Space M] in
/-- `[lift X, lift Y] = lift [X, Y]` on `M × ℝ`! -/
theorem mlieBracket_liftField_liftField {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) (p : M × ℝ) :
    mlieBracket (I.prod 𝓘(ℝ)) (liftField I X) (liftField I Y) p =
      liftField I (mlieBracket I X Y) p := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have h0 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun t : ℝ => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) t ((0 : ∀ s : ℝ, TangentSpace 𝓘(ℝ) s) t)) p.2 :=
    contMDiff_zeroField_real.mdifferentiable (by simp) p.2
  unfold liftField
  rw [mlieBracket_prodVectorField (hX.mdifferentiable (by simp) p.1)
    (hY.mdifferentiable (by simp) p.1) h0 h0, mlieBracket_self]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Evaluating `mvfderiv` on `M × ℝ` along `dtField` gives `deriv` in `t`. -/
lemma mvfderiv_prod_dtField {φ : M × ℝ → ℝ} {p : M × ℝ}
    (hφ : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) φ p) :
    mvfderiv (I.prod 𝓘(ℝ)) φ p (dtField I p) = deriv (fun t => φ (p.1, t)) p.2 := by
  have hid_vel : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) p.2
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2)) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.2).congr_mfderiv (by ext; exact (mul_one (1 : ℝ)).symm)
  have htime : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p.1, s)) p.2
      ((1 : ℝ →L[ℝ] ℝ).smulRight (dtField I p)) :=
    ((hasMFDerivAt_const p.1 p.2).prodMk hid_vel).congr_mfderiv (by
      ext
      · change (0 : TangentSpace I p.1) = (1 : ℝ) • (0 : TangentSpace I p.1); rw [smul_zero]
      · change (1 : ℝ) • (1 : ℝ) = (1 : ℝ) • (1 : ℝ); rfl)
  exact (TauCeti.Manifold.hasDerivAt_comp_curve (γ := fun s : ℝ => (p.1, s))
    (g := φ) hφ htime).deriv.symm

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Evaluating `mvfderiv` on `M × ℝ` along `(v, 0)` gives the spatial derivative. -/
lemma mvfderiv_prod_liftField {φ : M × ℝ → ℝ} {p : M × ℝ}
    (hφ : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) φ p) (v : TangentSpace I p.1) :
    mvfderiv (I.prod 𝓘(ℝ)) φ p (v, (0 : ℝ)) = mvfderiv I (fun y => φ (y, p.2)) p.1 v := by
  have hspace : HasMFDerivAt I (I.prod 𝓘(ℝ, ℝ)) (fun y : M => (y, p.2)) p.1
      ((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
        (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) p.2)) :=
    (hasMFDerivAt_id (I := I) p.1).prodMk (hasMFDerivAt_const p.2 p.1)
  have hcs := (HasMFDerivAt.comp (f := fun y : M => (y, p.2))
    (g := φ) p.1 hφ.hasMFDerivAt hspace).mfderiv
  exact (congrArg (fun L => L v) hcs).symm

/-- Mixed partial symmetry on `M × ℝ`: `∂_t (v(φ(·, t))) = v(∂_t φ(·, t))` for smooth `φ : M × ℝ → ℝ`! -/
theorem deriv_mvfderiv_eq_mvfderiv_deriv {φ : M × ℝ → ℝ}
    (hφ : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ φ) (p : M × ℝ) (v : TangentSpace I p.1) :
    deriv (fun t => mvfderiv I (fun y => φ (y, t)) p.1 v) p.2 =
      mvfderiv I (fun y => deriv (fun t => φ (y, t)) p.2) p.1 v := by
  have : IsManifold (I.prod 𝓘(ℝ)) (minSmoothness ℝ 2) (M × ℝ) := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  have hbr := mvfderiv_mlieBracket ((hφ p).of_le (by simp : minSmoothness ℝ 2 ≤ ∞)) le_rfl
    ((contMDiff_dtField I).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
  rw [mlieBracket_dtField_liftField I hX p, map_zero] at hbr
  have h1p : ∀ q : M × ℝ, mvfderiv (I.prod 𝓘(ℝ)) φ q (liftField I X q) =
      mvfderiv I (fun y => φ (y, q.2)) q.1 (X q.1) := fun q =>
    mvfderiv_prod_liftField I (hφ.mdifferentiable (by simp) q) (X q.1)
  have h2p : ∀ q : M × ℝ, mvfderiv (I.prod 𝓘(ℝ)) φ q (dtField I q) =
      deriv (fun t => φ (q.1, t)) q.2 := fun q =>
    mvfderiv_prod_dtField I (hφ.mdifferentiable (by simp) q)
  have h1_sm : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => mvfderiv (I.prod 𝓘(ℝ)) φ q (liftField I X q)) :=
    (hφ.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (contMDiff_liftField I hX)
  have h2_sm : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => mvfderiv (I.prod 𝓘(ℝ)) φ q (dtField I q)) :=
    (hφ.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (contMDiff_dtField I)
  have hLHS := mvfderiv_prod_dtField I (h1_sm.mdifferentiable (by simp) p)
  have hRHS := mvfderiv_prod_liftField I (h2_sm.mdifferentiable (by simp) p) (X p.1)
  change 0 = mvfderiv (I.prod 𝓘(ℝ)) (fun q => mvfderiv (I.prod 𝓘(ℝ)) φ q (liftField I X q)) p (dtField I p) -
    mvfderiv (I.prod 𝓘(ℝ)) (fun q => mvfderiv (I.prod 𝓘(ℝ)) φ q (dtField I q)) p (X p.1, (0 : ℝ)) at hbr
  rw [hLHS, hRHS] at hbr
  simp only [h1p, h2p, hxX] at hbr
  linarith

/-- Time derivative `∂_t Z(p.1, p.2) ∈ T_{p.1} M` of a time-dependent spatial vector field `Z`
along the fixed tangent fiber `T_{p.1} M ≃ E`. -/
def timeDerivVec (Z : ∀ q : M × ℝ, TangentSpace I q.1) (p : M × ℝ) : TangentSpace I p.1 :=
  deriv (fun s : ℝ => (Z (p.1, s) : E)) p.2

section
omit [T2Space M]

/-- Smoothness of `t ↦ (Z (p.1, t) : E)` for a smooth time-dependent spatial vector field `Z`. -/
lemma contDiffAt_timeFiber {Z : ∀ q : M × ℝ, TangentSpace I q.1} {p : M × ℝ}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (Z q)) p) :
    ContDiffAt ℝ ∞ (fun s : ℝ => (Z (p.1, s) : E)) p.2 := by
  let e := trivializationAt E (TangentSpace I) p.1
  have he : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  have hcurve : ContMDiffAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ (fun s : ℝ => (p.1, s)) p.2 :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hcomp : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s : ℝ => TotalSpace.mk' E p.1 (Z (p.1, s))) p.2 :=
    ContMDiffAt.comp (g := fun q : M × ℝ => TotalSpace.mk' E q.1 (Z q))
      (f := fun s : ℝ => (p.1, s)) p.2 hZ hcurve
  have hsc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞
      (sectionCoord ℝ (F := E) (fun _ : ℝ => p.1) (fun s => Z (p.1, s)) p.1) p.2 :=
    contMDiffAt_sectionCoord (fun _ : ℝ => p.1) (fun s => Z (p.1, s)) hcomp he
  have hcd : ContDiffAt ℝ ∞
      (fun s : ℝ => e.continuousLinearMapAt ℝ p.1 (Z (p.1, s))) p.2 :=
    contMDiffAt_iff_contDiffAt.mp hsc
  have hsymm : (fun s : ℝ => (Z (p.1, s) : E)) =
      fun s : ℝ => (e.symmL ℝ p.1 (e.continuousLinearMapAt ℝ p.1 (Z (p.1, s))) : E) := by
    funext s
    exact (e.symmL_continuousLinearMapAt he (Z (p.1, s))).symm
  rw [hsymm]
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symmL ℝ p.1).toLinearMap
  exact (L.contDiff.contDiffAt).comp p.2 hcd

lemma differentiableAt_timeFiber {Z : ∀ q : M × ℝ, TangentSpace I q.1} {p : M × ℝ}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (Z q)) p) :
    DifferentiableAt ℝ (fun s : ℝ => (Z (p.1, s) : E)) p.2 :=
  (contDiffAt_timeFiber I hZ).differentiableAt (by simp)

section
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Smoothness of a finite product of smooth scalar functions at a point. -/
lemma contMDiffAt_finset_prod {ι : Type*} (S : Finset ι) {p : M × ℝ} {g : ι → M × ℝ → ℝ}
    (hg : ∀ i ∈ S, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g i) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => ∏ i ∈ S, g i q) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using contMDiffAt_const (c := (1 : ℝ))
  | @insert a S ha ih =>
    have hfun : (fun q => ∏ i ∈ insert a S, g i q) = fun q => g a q * ∏ i ∈ S, g i q :=
      funext fun q => Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a S)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Smoothness of a matrix determinant from entrywise `ContMDiffAt`. -/
lemma contMDiffAt_matrix_det {n : ℕ} {p : M × ℝ}
    {G : (M × ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => G q i j) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => (G q).det) p := by
  have hfun : (fun q => (G q).det) =
      fun q => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G q (σ i) i := by
    funext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (contMDiffAt_finset_prod I Finset.univ fun i _ => hG (σ i) i)

end

/-- **Cramer-rule smoothness of a vector field defined implicitly by a smooth symmetric nondegenerate
pairing on `M × ℝ`**: if `b q` is symmetric nondegenerate near `p`, its local-frame Gram matrix
`q ↦ b q (E_i q.1) (E_j q.1)` is smooth at `p`, and `q ↦ b q (Z q) (E_i q.1)` is smooth at `p`,
then `q ↦ TotalSpace.mk' E q.1 (Z q)` is `ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞` at `p`! -/
theorem contMDiffAt_of_nondeg_pairing
    {p : M × ℝ}
    {b : ∀ q : M × ℝ, TangentSpace I q.1 → TangentSpace I q.1 → ℝ}
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hb_symm : ∀ᶠ q in 𝓝 p, ∀ u w : TangentSpace I q.1, b q u w = b q w u)
    (hb_lin : ∀ᶠ q in 𝓝 p, ∀ w : TangentSpace I q.1,
      (∀ u₁ u₂, b q (u₁ + u₂) w = b q u₁ w + b q u₂ w) ∧
      (∀ (c : ℝ) u, b q (c • u) w = c * b q u w))
    (hb_nd : ∀ᶠ q in 𝓝 p, ∀ u : TangentSpace I q.1, (∀ w, b q u w = 0) → u = 0)
    (hb_sm : ∀ (U V : ∀ y : M, TangentSpace I y),
      ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (U y)) p.1 →
      ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (V y)) p.1 →
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => b q (U q.1) (V q.1)) p)
    (hZ_sm : ∀ (W : ∀ y : M, TangentSpace I y),
      ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (W y)) p.1 →
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => b q (Z q) (W q.1)) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (Z q)) p := by
  let e := trivializationAt E (TangentSpace I) p.1
  let β := Module.finBasis ℝ E
  let n := Module.finrank ℝ E
  have he : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  let F : Fin n → ∀ y : M, TangentSpace I y := fun i => e.localFrame β i
  have hF_sm : ∀ i, ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (F i y)) p.1 := fun i =>
    contMDiffAt_localFrame_of_mem ∞ e β i he
  let G : (M × ℝ) → Matrix (Fin n) (Fin n) ℝ := fun q i j => b q (F j q.1) (F i q.1)
  let r : (M × ℝ) → Fin n → ℝ := fun q i => b q (Z q) (F i q.1)
  have hG_sm : ∀ i j, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => G q i j) p := fun i j =>
    hb_sm (F j) (F i) (hF_sm j) (hF_sm i)
  have hr_sm : ∀ i, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => r q i) p := fun i =>
    hZ_sm (F i) (hF_sm i)
  -- Helper: finite-sum linearity of `b q` in the first slot
  have hlin_sum : ∀ {q : M × ℝ},
      (∀ w : TangentSpace I q.1,
        (∀ u₁ u₂, b q (u₁ + u₂) w = b q u₁ w + b q u₂ w) ∧
        (∀ (c : ℝ) u, b q (c • u) w = c * b q u w)) →
      ∀ (c : Fin n → ℝ) (v : Fin n → TangentSpace I q.1) (w : TangentSpace I q.1),
      b q (∑ j : Fin n, c j • v j) w = ∑ j : Fin n, c j * b q (v j) w := by
    intro q hlin c v w
    have hrec : ∀ (S : Finset (Fin n)),
        b q (∑ j ∈ S, c j • v j) w = ∑ j ∈ S, c j * b q (v j) w := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        have h0 := (hlin w).2 0 0
        simp only [zero_smul, zero_mul] at h0
        simpa using h0
      | @insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, (hlin w).1, (hlin w).2, ih]
    exact hrec Finset.univ
  -- Helper: expanding any `w ∈ T_{q.1} M` in `{F i q.1}` when `q.1 ∈ e.baseSet`
  have hexp_w : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet → ∀ w : TangentSpace I q.1,
      w = ∑ i : Fin n, β.repr (e.continuousLinearMapAt ℝ q.1 w) i • F i q.1 := by
    intro q hqb w
    have h1 : e.continuousLinearMapAt ℝ q.1 w =
        ∑ i : Fin n, β.repr (e.continuousLinearMapAt ℝ q.1 w) i • β i := (β.sum_repr _).symm
    have h2 := congrArg (e.symmL ℝ q.1) h1
    rw [e.symmL_continuousLinearMapAt hqb, map_sum] at h2
    calc w = ∑ i : Fin n, e.symmL ℝ q.1 (β.repr (e.continuousLinearMapAt ℝ q.1 w) i • β i) := h2
      _ = ∑ i : Fin n, β.repr (e.continuousLinearMapAt ℝ q.1 w) i • F i q.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          congr 1
          change e.symmL ℝ q.1 (β i) = e.localFrame β i q.1
          rw [e.localFrame_apply_of_mem_baseSet β hqb, e.symmL_apply hqb]
          simp [Trivialization.basisAt]
  -- Pointwise invertibility of `G q` near `p`:
  have hG_det_ne : ∀ᶠ q in 𝓝 p, (G q).det ≠ 0 := by
    filter_upwards [hb_symm, hb_lin, hb_nd, continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds he)]
      with q hsymm hlin hnd hqb
    intro hdet
    obtain ⟨c, hc_ne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum_zero : ∑ j : Fin n, c j • F j q.1 = 0 := by
      apply hnd
      intro w
      have hbi : ∀ i : Fin n, b q (∑ j : Fin n, c j • F j q.1) (F i q.1) = 0 := by
        intro i
        rw [hlin_sum hlin]
        have hrow := congrFun hGc i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G] at hrow
        simpa only [mul_comm] using hrow
      rw [hsymm, hexp_w hqb w, hlin_sum hlin]
      exact Finset.sum_eq_zero fun i _ => by rw [hsymm, hbi i, mul_zero]
    have hcoord := congrArg (e.continuousLinearMapAt ℝ q.1) hsum_zero
    rw [map_zero, map_sum] at hcoord
    have hcoord' : ∑ j : Fin n, c j • β j = 0 := by
      rw [← hcoord]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      have hFj : e.continuousLinearMapAt ℝ q.1 (F j q.1) = β j := by
        have hFeq : F j q.1 = e.symmL ℝ q.1 (β j) := by
          change e.localFrame β j q.1 = _
          rw [e.localFrame_apply_of_mem_baseSet β hqb, e.symmL_apply hqb]
          simp [Trivialization.basisAt]
        rw [hFeq]
        exact e.continuousLinearMapAt_symmL (R := ℝ) hqb (β j)
      rw [hFj]
    apply hc_ne
    ext j
    have hj := congrArg (fun x => β.repr x j) hcoord'
    rw [map_zero, map_sum] at hj
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    exact hj
  -- Explicit Cramer coordinates `c q j = (G q).det⁻¹ * ∑ k, (G q).adjugate j k * r q k`!
  let c : (M × ℝ) → Fin n → ℝ := fun q j =>
    (G q).det⁻¹ * ∑ k : Fin n, (G q).adjugate j k * r q k
  have hdet_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => (G q).det) p :=
    contMDiffAt_matrix_det I hG_sm
  have hadj_sm : ∀ j k, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => (G q).adjugate j k) p := by
    intro j k
    have hfun : (fun q => (G q).adjugate j k) =
        fun q => ((G q).updateRow k (Pi.single j (1 : ℝ))).det := by
      funext q; exact Matrix.adjugate_apply (G q) j k
    rw [hfun]
    apply contMDiffAt_matrix_det I
    intro a b
    by_cases ha : a = k
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contMDiffAt_const
    · simp only [Matrix.updateRow_ne ha]
      exact hG_sm a b
  have hinv_det_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => (G q).det⁻¹) p :=
    (contDiffAt_inv (𝕜 := ℝ) (x := (G p).det) hG_det_ne.self_of_nhds).contMDiffAt.comp p hdet_sm
  have hc_sm : ∀ j, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q => c q j) p := fun j =>
    hinv_det_sm.mul (ContMDiffAt.sum fun k _ => (hadj_sm j k).mul (hr_sm k))
  -- Near `p`, `Z q = ∑ j, c q j • F j q.1`!
  have hZ_eq : ∀ᶠ q in 𝓝 p, Z q = ∑ j : Fin n, c q j • F j q.1 := by
    filter_upwards [hb_symm, hb_lin, hb_nd, hG_det_ne,
      continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with q hsymm hlin hnd hdet hqb
    have hdiff_zero : Z q + (-1 : ℝ) • ∑ j : Fin n, c q j • F j q.1 = 0 := by
      apply hnd
      intro w
      have hbi : ∀ i : Fin n,
          b q (Z q + (-1 : ℝ) • ∑ j : Fin n, c q j • F j q.1) (F i q.1) = 0 := by
        intro i
        rw [(hlin _).1, (hlin _).2, hlin_sum hlin]
        -- Compute `∑ j, c q j * G q i j = r q i` via `Matrix.mul_adjugate`!
        have hmul : ∑ j : Fin n, c q j * G q i j = r q i := by
          have hma := congrFun (congrFun (Matrix.mul_adjugate (G q)) i)
          have hsum_eq : ∑ j : Fin n, c q j * G q i j =
              (G q).det⁻¹ * ∑ k : Fin n, ((G q * (G q).adjugate) i k) * r q k := by
            simp only [c, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hsum_eq]
          have hkr : ∑ k : Fin n, ((G q * (G q).adjugate) i k) * r q k = (G q).det * r q i := by
            have h1 : ∀ k, (G q * (G q).adjugate) i k = if i = k then (G q).det else 0 := by
              intro k
              have hk := hma k
              simpa [Matrix.one_apply] using hk
            simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hkr, inv_mul_cancel_left₀ hdet]
        change r q i + (-1) * ∑ j : Fin n, c q j * G q i j = 0
        rw [hmul]; ring
      rw [hsymm, hexp_w hqb w, hlin_sum hlin]
      exact Finset.sum_eq_zero fun i _ => by rw [hsymm, hbi i, mul_zero]
    have hsub : Z q - ∑ j : Fin n, c q j • F j q.1 = 0 := by
      simpa [sub_eq_add_neg] using hdiff_zero
    exact sub_eq_zero.mp hsub
  -- Conclude `ContMDiffAt` via `Bundle.contMDiffAt_totalSpace_iff`!
  rw [Bundle.contMDiffAt_totalSpace_iff (IB := I) (F := E) (E := TangentSpace I)]
  refine ⟨contMDiffAt_fst, ?_⟩
  have htriv_ev : (fun q : M × ℝ =>
      (e (TotalSpace.mk' E q.1 (Z q))).2) =ᶠ[𝓝 p] fun q : M × ℝ => ∑ j : Fin n, c q j • β j := by
    filter_upwards [hZ_eq, continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds he)]
      with q hZq hqb
    change (e ⟨q.1, Z q⟩).2 = _
    rw [hZq, ← e.continuousLinearMapAt_apply_of_mem ℝ hqb, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hFj : e.continuousLinearMapAt ℝ q.1 (F j q.1) = β j := by
      have hFeq : F j q.1 = e.symmL ℝ q.1 (β j) := by
        change e.localFrame β j q.1 = _
        rw [e.localFrame_apply_of_mem_baseSet β hqb, e.symmL_apply hqb]
        simp [Trivialization.basisAt]
      rw [hFeq]
      exact e.continuousLinearMapAt_symmL (R := ℝ) hqb (β j)
    rw [hFj]
  have hsum_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun q : M × ℝ => ∑ j : Fin n, c q j • β j) p :=
    ContMDiffAt.sum fun j _ => (hc_sm j).smul contMDiffAt_const
  exact hsum_sm.congr_of_eventuallyEq htriv_ev

end

end ProductManifoldLifting

/-! ## 3. `NormalStaticFlow`: Intrinsic Hypersurface Flow in Riemannian & Lorentzian Manifolds -/

section NormalStaticFlowSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- A smooth family of strictly convex spacelike immersions, a speed and its
gradient with respect to the second fundamental form. No velocity is prescribed. -/
structure SpacelikeFamily (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) where
  /-- Time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Causal sign `σ = gN(ν, ν) ∈ {-1, 1}` (`+1` Riemannian, `-1` Lorentzian). -/
  σ : ℝ
  hσ : σ ^ 2 = 1
  /-- Smooth 1-parameter family of hypersurface immersions `x : M × ℝ → N`. -/
  x : M × ℝ → N
  hx_sm : ContMDiff (I.prod 𝓘(ℝ)) IN ∞ x
  /-- Smooth unit normal field `ν` along `x`. -/
  ν : ∀ p : M × ℝ, TangentSpace IN (x p)
  hν_sm : ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (x p) (ν p))
  hν_unit : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → gN (x p) (ν p) (ν p) = σ
  hν_orth : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    gN (x p) (ν p) (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) = 0
  /-- Codimension-1 orthogonal tangential projection `tanProj p : T_{x p} N →L[ℝ] T_{p.1} M`. -/
  tanProj : ∀ p : M × ℝ, TangentSpace IN (x p) →L[ℝ] TangentSpace I p.1
  htanProj_decomp : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ ξ : TangentSpace IN (x p),
    ξ = mfderiv (I.prod 𝓘(ℝ)) IN x p (tanProj p ξ, (0 : ℝ)) + (σ * gN (x p) ξ (ν p)) • ν p
  htanProj_dx : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    tanProj p (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) = v
  /-- Induced spacelike Riemannian metric `g_t = x_t^* gN` for each `t ∈ (0, T)`. -/
  gMetric : ∀ t ∈ Set.Ioo 0 T, ContMDiffNondegenerateMetric (I := I) (M := M)
  hgMetric_eq : ∀ t (ht : t ∈ Set.Ioo 0 T) (y : M) (v w : TangentSpace I y),
    gMetric t ht y v w =
      gN (x (y, t)) (mfderiv (I.prod 𝓘(ℝ)) IN x (y, t) (v, (0 : ℝ)))
        (mfderiv (I.prod 𝓘(ℝ)) IN x (y, t) (w, (0 : ℝ)))
  hg_pos : ∀ t (ht : t ∈ Set.Ioo 0 T) (y : M) (v : TangentSpace I y),
    v ≠ 0 → 0 < gMetric t ht y v v
  /-- Smooth nowhere-vanishing speed function `f : M → ℝ → ℝ` on `M × (0, T)`. -/
  f : M → ℝ → ℝ
  hf_sm : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => f p.1 p.2)
  hf_ne : ∀ y : M, ∀ t ∈ Set.Ioo 0 T, f y t ≠ 0
  /-- Strict convexity: `h(v, v) > 0` for all nonzero `v ∈ T_y M`, `t ∈ (0, T)`. -/
  hh_pos : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1, v ≠ 0 →
    0 < gN (x p) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν p (v, (0 : ℝ)))
          (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ)))
  /-- Smooth nondegenerate affine fundamental form `g̃_t = h_t / f_t` for each `t ∈ (0, T)`
  (positive definite when `f > 0`, negative definite when `f < 0`). -/
  gTildeMetric : ∀ t ∈ Set.Ioo 0 T, ContMDiffNondegenerateMetric (I := I) (M := M)
  hgTilde_eq : ∀ t (ht : t ∈ Set.Ioo 0 T) (y : M) (v w : TangentSpace I y),
    gTildeMetric t ht y v w =
      (f y t)⁻¹ * gN (x (y, t))
        (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν (y, t) (v, (0 : ℝ)))
        (mfderiv (I.prod 𝓘(ℝ)) IN x (y, t) (w, (0 : ℝ)))
  /-- Smooth spatial `h`-gradient `V = grad_h f` satisfying `h(V, X) = X(f)`. -/
  V_field : ∀ (y : M) (_t : ℝ), TangentSpace I y
  hV_sm : ContMDiff (I.prod 𝓘(ℝ)) I.tangent ∞ (fun p : M × ℝ => TotalSpace.mk' E p.1 (V_field p.1 p.2))
  hV_grad : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → ∀ v : TangentSpace I p.1,
    gN (x p) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) x ν p (V_field p.1 p.2, (0 : ℝ)))
      (mfderiv (I.prod 𝓘(ℝ)) IN x p (v, (0 : ℝ))) =
      mvfderiv I (fun y => f y p.2) p.1 v

/-- A family with the velocity in (1.1). -/
structure NormalStaticFlow (gN : ContMDiffNondegenerateMetric (I := IN) (M := N))
    extends SpacelikeFamily I M gN where
  /-- **Normal-static flow equation (1.1) / (3.1)**: `ẋ = -σ f ν - x_* V` on `M × (0, T)`. -/
  hflow : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T →
    mfderiv (I.prod 𝓘(ℝ)) IN x p (dtField I p) =
      (-σ * f p.1 p.2) • ν p - mfderiv (I.prod 𝓘(ℝ)) IN x p (V_field p.1 p.2, (0 : ℝ))

namespace NormalStaticFlow

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (fl : NormalStaticFlow I M gN)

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

/-- Induced Weingarten operator `W(v) := (∇̄_v ν)^⊤`. -/
def W (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace I p.1 :=
  fl.tanProj p (fl.Dx fl.ν p v)

/-- Induced Levi-Civita connection `∇` of `g_t` at time `t ∈ (0, T)`. -/
def cov (t : ℝ) (ht : t ∈ Set.Ioo 0 fl.T) : CovariantDerivative I E (fun y : M => TangentSpace I y) :=
  (fl.gMetric t ht).leviCivitaConnection

/-- Levi-Civita connection `∇̃` of the nondegenerate metric `g̃_t = h_t / f_t` at time `t ∈ (0, T)`. -/
def covTilde (t : ℝ) (ht : t ∈ Set.Ioo 0 fl.T) :
    CovariantDerivative I E (fun y : M => TangentSpace I y) :=
  (fl.gTildeMetric t ht).leviCivitaConnection

/-- Harnack quantity `u(y, t) := ∂_t f(y, t) / f(y, t)`. -/
def u (y : M) (t : ℝ) : ℝ := deriv (fl.f y) t / fl.f y t

/-- Affine fundamental form `g̃(v, w) = h(v, w) / f`. -/
def gTilde (p : M × ℝ) (v w : TangentSpace I p.1) : ℝ :=
  (fl.f p.1 p.2)⁻¹ * fl.h p v w

/-- Ambient normal curvature bilinear form `Λ(v, w) := Rm(ẋ, x_* v, ν, x_* w)`. -/
def Lambda (p : M × ℝ) (v w : TangentSpace I p.1) : ℝ :=
  nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p v) (fl.ν p) (fl.dx p w)

/-- Linear operator `A(v) := -tanProj (D_v ẋ) = σ f W(v) + ∇_v V` (Eq. (3.3)). -/
def A (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace I p.1 :=
  -fl.tanProj p (fl.Dx fl.xdot p v)

/-- Bilinear form `B(v, w) := g̃(v, A w)` (Section 3, p. 18). -/
def B (p : M × ℝ) (v w : TangentSpace I p.1) : ℝ :=
  fl.gTilde p v (fl.A p w)

/-- `g_t`-musical sharp isomorphism `φ ↦ φ^♯`. -/
def gSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (φ : TangentSpace I p.1 →L[ℝ] ℝ) : TangentSpace I p.1 :=
  (fl.gMetric p.2 hp p.1).inverse φ

/-- `g̃_t`-musical sharp isomorphism `φ ↦ φ^{g̃♯}`. -/
def gTildeSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (φ : TangentSpace I p.1 →L[ℝ] ℝ) : TangentSpace I p.1 :=
  (fl.gTildeMetric p.2 hp p.1).inverse φ

/-- `g̃_t`-gradient `grad_{g̃} φ` at `p = (y, t)`. -/
def gradGTilde {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (φ : M → ℝ) : TangentSpace I p.1 :=
  fl.gTildeSharp hp (mvfderiv I φ p.1)

/-- `dx p` as a continuous linear map `T_{p.1} M →L[ℝ] T_{x p} N`. -/
def dxCLM (p : M × ℝ) : TangentSpace I p.1 →L[ℝ] TangentSpace IN (fl.x p) :=
  (mfderiv (I.prod 𝓘(ℝ)) IN fl.x p).comp
    ((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
      (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2))

/-- `Lambda p v` as a continuous covector `w ↦ Λ(v, w)`. -/
def LambdaCLM (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace I p.1 →L[ℝ] ℝ :=
  letI := nondegLCContMDiff gN
  ((gN (fl.x p) (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (fl.dx p v) (fl.ν p)))).comp
    (fl.dxCLM p)

/-- Transposed `Lambda` covector `w ↦ Λ(w, v)`. -/
def LambdaTransCLM (p : M × ℝ) (v : TangentSpace I p.1) : TangentSpace I p.1 →L[ℝ] ℝ :=
  letI := nondegLCContMDiff gN
  ((gN (fl.x p) (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.ν p) (fl.dx p v) (fl.xdot p)))).comp
    (fl.dxCLM p)

/-- Endomorphism `Λ^♯` characterized by `g(Λ^♯ v, w) = Λ(v, w)`. -/
def LambdaSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    TangentSpace I p.1 :=
  fl.gSharp hp (fl.LambdaCLM p v)

/-- Endomorphism `(Λ^t)^{g̃♯}` characterized by `g̃((Λ^t)^{g̃♯} v, w) = Λ(w, v)`. -/
def LambdaTildeSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    TangentSpace I p.1 :=
  fl.gTildeSharp hp (fl.LambdaTransCLM p v)

/-- Inverse Weingarten operator `W⁻¹` characterized by `h(W⁻¹ v, w) = g(v, w)`. -/
def WInv {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    TangentSpace I p.1 :=
  (fl.f p.1 p.2)⁻¹ • fl.gTildeSharp hp (fl.gMetric p.2 hp p.1 v)

/-- Affine connection `∇̂_v Y := ∇_v Y + g̃(v, Y) V` (Section 3, p. 20 footnote 6). -/
def affineConn {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (Y : ∀ y : M, TangentSpace I y) (v : TangentSpace I p.1) : TangentSpace I p.1 :=
  fl.cov p.2 hp Y p.1 v + fl.gTilde p v (Y p.1) • fl.V_field p.1 p.2

/-- Difference tensor `D(v, Y) := ∇̂_v Y - ∇̃_v Y` (Section 3, p. 20). -/
def diffTensor {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (Y : ∀ y : M, TangentSpace I y) (v : TangentSpace I p.1) : TangentSpace I p.1 :=
  fl.affineConn hp Y v - fl.covTilde p.2 hp Y p.1 v

/-! ### Basic Algebra, Musical Identities, & Smoothness Along `x` -/

section
omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N]

lemma dx_add (p : M × ℝ) (v w : TangentSpace I p.1) :
    fl.dx p (v + w) = fl.dx p v + fl.dx p w := by
  unfold dx
  have h : ((v + w, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) +
      ((w, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext rfl (add_zero (0 : ℝ)).symm
  rw [h]
  exact (mfderiv (I.prod 𝓘(ℝ)) IN fl.x p).map_add (v, (0 : ℝ)) (w, (0 : ℝ))

lemma dx_smul (p : M × ℝ) (c : ℝ) (v : TangentSpace I p.1) :
    fl.dx p (c • v) = c • fl.dx p v := by
  unfold dx
  have h : ((c • v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      c • ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext rfl (smul_zero c).symm
  rw [h]
  exact (mfderiv (I.prod 𝓘(ℝ)) IN fl.x p).map_smul c (v, (0 : ℝ))

lemma dx_neg (p : M × ℝ) (v : TangentSpace I p.1) :
    fl.dx p (-v) = -fl.dx p v := by
  simpa using fl.dx_smul p (-1) v

lemma dx_sub (p : M × ℝ) (v w : TangentSpace I p.1) :
    fl.dx p (v - w) = fl.dx p v - fl.dx p w := by
  rw [sub_eq_add_neg, fl.dx_add, fl.dx_neg, ← sub_eq_add_neg]

lemma dx_zero (p : M × ℝ) : fl.dx p 0 = 0 := by
  simpa using fl.dx_smul p 0 0

lemma dx_sum {ι : Type*} (S : Finset ι) (p : M × ℝ) (v : ι → TangentSpace I p.1) :
    fl.dx p (∑ i ∈ S, v i) = ∑ i ∈ S, fl.dx p (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using fl.dx_zero p
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fl.dx_add, ih]

lemma Dx_add (S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)) (p : M × ℝ) (v w : TangentSpace I p.1) :
    fl.Dx S p (v + w) = fl.Dx S p v + fl.Dx S p w := by
  unfold Dx
  have h : ((v + w, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) +
      ((w, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext rfl (add_zero (0 : ℝ)).symm
  rw [h]
  exact (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x S p).map_add (v, (0 : ℝ)) (w, (0 : ℝ))

lemma Dx_smul (S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)) (p : M × ℝ) (c : ℝ)
    (v : TangentSpace I p.1) :
    fl.Dx S p (c • v) = c • fl.Dx S p v := by
  unfold Dx
  have h : ((c • v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      c • ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext rfl (smul_zero c).symm
  rw [h]
  exact (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x S p).map_smul c (v, (0 : ℝ))

lemma Dx_zero (S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)) (p : M × ℝ) : fl.Dx S p 0 = 0 := by
  simpa using fl.Dx_smul S p 0 0

lemma Dx_sum {ι : Type*} (A : Finset ι) (S : ∀ p : M × ℝ, TangentSpace IN (fl.x p))
    (p : M × ℝ) (v : ι → TangentSpace I p.1) :
    fl.Dx S p (∑ i ∈ A, v i) = ∑ i ∈ A, fl.Dx S p (v i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using fl.Dx_zero S p
  | @insert a A ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fl.Dx_add, ih]

lemma W_add (p : M × ℝ) (v w : TangentSpace I p.1) : fl.W p (v + w) = fl.W p v + fl.W p w := by
  unfold W; rw [fl.Dx_add, map_add]

lemma W_smul (p : M × ℝ) (c : ℝ) (v : TangentSpace I p.1) : fl.W p (c • v) = c • fl.W p v := by
  unfold W; rw [fl.Dx_smul, map_smul]

lemma A_add (p : M × ℝ) (v w : TangentSpace I p.1) : fl.A p (v + w) = fl.A p v + fl.A p w := by
  unfold A; rw [fl.Dx_add, map_add, neg_add]

lemma A_smul (p : M × ℝ) (c : ℝ) (v : TangentSpace I p.1) : fl.A p (c • v) = c • fl.A p v := by
  unfold A; rw [fl.Dx_smul, map_smul, smul_neg]

lemma A_sum {ι : Type*} (S : Finset ι) (p : M × ℝ) (v : ι → TangentSpace I p.1) :
    fl.A p (∑ i ∈ S, v i) = ∑ i ∈ S, fl.A p (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 := fl.A_smul p 0 0
    simpa using h0
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fl.A_add, ih]

lemma dx_injective {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) {v w : TangentSpace I p.1}
    (heq : fl.dx p v = fl.dx p w) : v = w := by
  have h1 := congrArg (fl.tanProj p) heq
  unfold dx at h1
  rwa [fl.htanProj_dx p hp v, fl.htanProj_dx p hp w] at h1

end

section
omit [T2Space M] [T2Space N]

lemma g_eq_of_eq_all {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) {u v : TangentSpace I p.1}
    (h : ∀ w, fl.gMetric p.2 hp p.1 u w = fl.gMetric p.2 hp p.1 v w) : u = v :=
  ((fl.gMetric p.2 hp).isStrong.flatEquiv p.1).injective (ContinuousLinearMap.ext h)

lemma gTilde_eq_of_eq_all {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) {u v : TangentSpace I p.1}
    (h : ∀ w, fl.gTilde p u w = fl.gTilde p v w) : u = v :=
  ((fl.gTildeMetric p.2 hp).isStrong.flatEquiv p.1).injective (ContinuousLinearMap.ext fun w => by
    change fl.gTildeMetric p.2 hp p.1 u w = fl.gTildeMetric p.2 hp p.1 v w
    rw [fl.hgTilde_eq p.2 hp p.1 u w, fl.hgTilde_eq p.2 hp p.1 v w]
    exact h w)

lemma g_gSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (φ : TangentSpace I p.1 →L[ℝ] ℝ) (w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.gSharp hp φ) w = φ w :=
  (fl.gMetric p.2 hp).isStrong.apply_inverse_apply p.1 φ w

lemma gTilde_gTildeSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (φ : TangentSpace I p.1 →L[ℝ] ℝ) (w : TangentSpace I p.1) :
    fl.gTilde p (fl.gTildeSharp hp φ) w = φ w := by
  have h1 := (fl.gTildeMetric p.2 hp).isStrong.apply_inverse_apply p.1 φ w
  rw [fl.hgTilde_eq p.2 hp p.1] at h1
  exact h1

lemma gTilde_gradGTilde {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (φ : M → ℝ) (w : TangentSpace I p.1) :
    fl.gTilde p (fl.gradGTilde hp φ) w = mvfderiv I φ p.1 w :=
  fl.gTilde_gTildeSharp hp (mvfderiv I φ p.1) w

end

section
omit [T2Space M]

lemma g_LambdaSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.LambdaSharp hp v) w = fl.Lambda p v w :=
  fl.g_gSharp hp (fl.LambdaCLM p v) w

lemma gTilde_LambdaTildeSharp {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (v w : TangentSpace I p.1) :
    fl.gTilde p (fl.LambdaTildeSharp hp v) w = fl.Lambda p w v := by
  unfold LambdaTildeSharp
  rw [fl.gTilde_gTildeSharp hp (fl.LambdaTransCLM p v) w]
  change nondegRm gN (fl.x p) (fl.ν p) (fl.dx p v) (fl.xdot p) (fl.dx p w) =
    nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p w) (fl.ν p) (fl.dx p v)
  exact nondegRm_pair_symm gN (fl.x p) (fl.ν p) (fl.dx p v) (fl.xdot p) (fl.dx p w)

end

section
omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N]

lemma g_tanProj_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (ξ : TangentSpace IN (fl.x p)) (w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.tanProj p ξ) w = gN (fl.x p) ξ (fl.dx p w) := by
  rw [fl.hgMetric_eq p.2 hp p.1]
  have hd := fl.htanProj_decomp p hp ξ
  conv_rhs => rw [hd]
  rw [map_add, FunLike.coe_add, Pi.add_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  change _ = _ + _ * gN (fl.x p) (fl.ν p) (mfderiv (I.prod 𝓘(ℝ)) IN fl.x p (w, (0 : ℝ)))
  rw [fl.hν_orth p hp w, mul_zero, add_zero]
  rfl

lemma contMDiff_xdot :
    ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (fl.x p) (fl.xdot p)) :=
  (fl.hx_sm.contMDiff_tangentMap (m := ∞) (by simp)).comp (contMDiff_dtField I)

lemma contMDiff_dx_lift {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))) :
    ContMDiff (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun p => TotalSpace.mk' EN (fl.x p) (fl.dx p (X p.1))) :=
  (fl.hx_sm.contMDiff_tangentMap (m := ∞) (by simp)).comp (contMDiff_liftField I hX)

lemma contMDiffAt_dx_lift {X : ∀ y : M, TangentSpace I y} {p : M × ℝ}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (fl.dx q (X q.1))) p :=
  ((fl.hx_sm.contMDiff_tangentMap (m := ∞) (by simp)) _).comp p
    (contMDiffAt_prodVectorField hX (contMDiff_zeroField_real p.2))

lemma contMDiffAt_dx_timeField {Z : ∀ q : M × ℝ, TangentSpace I q.1} {p : M × ℝ}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q => TotalSpace.mk' E q.1 (Z q)) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (fl.dx q (Z q))) p := by
  have hZ_prod : ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun q => (TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ))) q (Z q, (0 : ℝ)))) p :=
    (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ) _).comp p
      (hZ.prodMk ((contMDiff_zeroField_real p.2).comp p contMDiffAt_snd))
  exact ((fl.hx_sm.contMDiff_tangentMap (m := ∞) (by simp)) _).comp p hZ_prod

end

section
omit [FiniteDimensional ℝ E] [T2Space M]

lemma contMDiffAt_Dx_lift {S : ∀ q : M × ℝ, TangentSpace IN (fl.x q)} {p : M × ℝ}
    (hS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (fl.Dx S q (X q.1))) p := by
  have := nondegLCContMDiff gN
  exact gN.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
    (by simpa using hS) (contMDiffAt_prodVectorField hX (contMDiff_zeroField_real p.2))

lemma contMDiffAt_Dt {S : ∀ q : M × ℝ, TangentSpace IN (fl.x q)} {p : M × ℝ}
    (hS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (fl.Dt S q)) p := by
  have := nondegLCContMDiff gN
  exact gN.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
    (by simpa using hS) (contMDiff_dtField I p)

end

omit [T2Space M] [T2Space N] in
/-- Smoothness of `q ↦ tanProj q (S q)` at any `p = (y, t)` with `t ∈ (0, T)` (proved via Cramer's rule!). -/
theorem contMDiffAt_tanProj {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {S : ∀ q : M × ℝ, TangentSpace IN (fl.x q)}
    (hS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q => TotalSpace.mk' E q.1 (fl.tanProj q (S q))) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  refine contMDiffAt_of_nondeg_pairing I
    (b := fun q v w => gN (fl.x q) (fl.dx q v) (fl.dx q w))
    (Z := fun q => fl.tanProj q (S q))
    (Filter.Eventually.of_forall fun q v w => nondeg_symm gN (fl.x q) (fl.dx q v) (fl.dx q w))
    (Filter.Eventually.of_forall fun q w =>
      ⟨fun u₁ u₂ => by rw [fl.dx_add, map_add, FunLike.coe_add, Pi.add_apply],
       fun c u => by rw [fl.dx_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]⟩)
    (hmem.mono fun q hq u hu =>
      fl.g_eq_of_eq_all hq fun w => by
        rw [fl.hgMetric_eq q.2 hq q.1 u w, map_zero]
        exact hu w)
    (fun U V hU hV => nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
      (fl.contMDiffAt_dx_lift hU) (fl.contMDiffAt_dx_lift hV))
    (fun W hW => by
      have hev : (fun q : M × ℝ => gN (fl.x q) (fl.dx q (fl.tanProj q (S q))) (fl.dx q (W q.1))) =ᶠ[𝓝 p]
          fun q => gN (fl.x q) (S q) (fl.dx q (W q.1)) := by
        filter_upwards [hmem] with q hq
        have h1 := fl.hgMetric_eq q.2 hq q.1 (fl.tanProj q (S q)) (W q.1)
        change fl.gMetric q.2 hq q.1 (fl.tanProj q (S q)) (W q.1) =
          gN (fl.x q) (fl.dx q (fl.tanProj q (S q))) (fl.dx q (W q.1)) at h1
        rw [← h1, fl.g_tanProj_eq hq (S q) (W q.1)]
      exact (nondeg_contMDiffAt_alongMap gN (fl.hx_sm p) hS (fl.contMDiffAt_dx_lift hW)).congr_of_eventuallyEq
        hev)

omit [T2Space M] in
/-- Smoothness of `q ↦ W q (X q.1)` at `p` (`p.2 ∈ (0, T)`). -/
lemma contMDiffAt_W {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q => TotalSpace.mk' E q.1 (fl.W q (X q.1))) p :=
  fl.contMDiffAt_tanProj hp (fl.contMDiffAt_Dx_lift (fl.hν_sm p) hX)

omit [T2Space M] in
/-- Smoothness of `q ↦ A q (X q.1)` at `p` (`p.2 ∈ (0, T)`). -/
lemma contMDiffAt_A {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q => TotalSpace.mk' E q.1 (fl.A q (X q.1))) p := by
  have hneg : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q => TotalSpace.mk' E q.1 (fl.tanProj q (-(fl.Dx fl.xdot q (X q.1))))) p := by
    have hnegS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
        (fun q => TotalSpace.mk' EN (fl.x q) (-(fl.Dx fl.xdot q (X q.1)))) p := by
      have hDx := fl.contMDiffAt_Dx_lift (fl.contMDiff_xdot p) hX
      rw [Bundle.contMDiffAt_totalSpace_iff (IB := IN) (F := EN) (E := TangentSpace IN)]
        at hDx ⊢
      refine ⟨hDx.1, ?_⟩
      have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
      have hev : (fun q => (trivializationAt EN (TangentSpace IN) (fl.x p)
          ⟨fl.x q, -(fl.Dx fl.xdot q (X q.1))⟩).2) =ᶠ[𝓝 p]
          fun q => -((trivializationAt EN (TangentSpace IN) (fl.x p)
          ⟨fl.x q, fl.Dx fl.xdot q (X q.1)⟩).2) := by
        filter_upwards [(fl.hx_sm p).continuousAt.preimage_mem_nhds
          ((trivializationAt EN (TangentSpace IN) (fl.x p)).open_baseSet.mem_nhds he)] with q hq
        rw [← (trivializationAt EN (TangentSpace IN) (fl.x p)).continuousLinearMapAt_apply_of_mem ℝ hq,
          ← (trivializationAt EN (TangentSpace IN) (fl.x p)).continuousLinearMapAt_apply_of_mem ℝ hq,
          map_neg]
      exact hDx.2.neg.congr_of_eventuallyEq hev
    exact fl.contMDiffAt_tanProj hp hnegS
  exact hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
    simp only [A, map_neg])

/-! ### Slice & Fiber Invariance of `Dx`, `Dt` + Pulled-Back Commutators -/

section
omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N]

/-- `Dx S p v` only depends on the fixed-time spatial slice `y ↦ S (y, p.2)`. -/
lemma Dx_eq_alongMap_slice {S : ∀ q : M × ℝ, TangentSpace IN (fl.x q)} {p : M × ℝ}
    (hS : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p) (v : TangentSpace I p.1) :
    fl.Dx S p v =
      gN.leviCivitaConnection.alongMap I (fun y : M => fl.x (y, p.2))
        (fun y : M => S (y, p.2)) p.1 v := by
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
  have hSc := mdifferentiableAt_sectionCoord fl.x S hS he
  have hι : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M => (y, p.2)) p.1
      ((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
        (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2)) :=
    (hasMFDerivAt_id (I := I) p.1).prodMk (hasMFDerivAt_const p.2 p.1)
  have hcomp := gN.leviCivitaConnection.alongMap_comp (f := fl.x) (V := S) (g := fun y : M => (y, p.2))
    hι.mdifferentiableAt (fl.hx_sm.mdifferentiable (by simp) p) hSc
  have hv := congrArg (fun L => L v) hcomp
  rw [ContinuousLinearMap.comp_apply, hι.mfderiv] at hv
  exact hv.symm

/-- If two differentiable sections along `fl.x` agree on the slice `t = p.2`, their `Dx` agree at `p`. -/
lemma Dx_eq_of_eq_slice {S₁ S₂ : ∀ q : M × ℝ, TangentSpace IN (fl.x q)} {p : M × ℝ}
    (hS₁ : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (fl.x q) (S₁ q)) p)
    (hS₂ : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (fl.x q) (S₂ q)) p)
    (heq : ∀ y : M, S₁ (y, p.2) = S₂ (y, p.2)) (v : TangentSpace I p.1) :
    fl.Dx S₁ p v = fl.Dx S₂ p v := by
  rw [fl.Dx_eq_alongMap_slice hS₁ v, fl.Dx_eq_alongMap_slice hS₂ v]
  have hfun : (fun y : M => S₁ (y, p.2)) = fun y : M => S₂ (y, p.2) := funext heq
  rw [hfun]

/-- `Dt S p` only depends on the fixed-point time fiber `s ↦ S (p.1, s)`. -/
lemma Dt_eq_alongMap_fiber {S : ∀ q : M × ℝ, TangentSpace IN (fl.x q)} {p : M × ℝ}
    (hS : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p) :
    fl.Dt S p =
      gN.leviCivitaConnection.alongMap 𝓘(ℝ) (fun s : ℝ => fl.x (p.1, s))
        (fun s : ℝ => S (p.1, s)) p.2 (1 : ℝ) := by
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
  have hSc := mdifferentiableAt_sectionCoord fl.x S hS he
  have hid_vel : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) p.2
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2)) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.2).congr_mfderiv (by ext; exact (mul_one (1 : ℝ)).symm)
  have hι : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ => (p.1, s)) p.2
      ((1 : ℝ →L[ℝ] ℝ).smulRight (dtField I p)) :=
    ((hasMFDerivAt_const p.1 p.2).prodMk hid_vel).congr_mfderiv (by
      ext
      · change (0 : TangentSpace I p.1) = (1 : ℝ) • (0 : TangentSpace I p.1); rw [smul_zero]
      · change (1 : ℝ) • (1 : ℝ) = (1 : ℝ) • (1 : ℝ); rfl)
  have hcomp := gN.leviCivitaConnection.alongMap_comp (f := fl.x) (V := S) (g := fun s : ℝ => (p.1, s))
    hι.mdifferentiableAt (fl.hx_sm.mdifferentiable (by simp) p) hSc
  have hv := congrArg (fun L => L (1 : ℝ)) hcomp
  change gN.leviCivitaConnection.alongMap 𝓘(ℝ) (fl.x ∘ fun s => (p.1, s)) (fun s => S (p.1, s)) p.2 (1 : ℝ) =
    gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x S p (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s => (p.1, s)) p.2 (1 : ℝ))
    at hv
  rw [hι.mfderiv] at hv
  change _ = gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x S p ((1 : ℝ) • dtField I p) at hv
  rw [one_smul] at hv
  exact hv.symm

/-- If two differentiable sections along `fl.x` agree on the time fiber `y = p.1`, their `Dt` agree at `p`. -/
lemma Dt_eq_of_eq_fiber {S₁ S₂ : ∀ q : M × ℝ, TangentSpace IN (fl.x q)} {p : M × ℝ}
    (hS₁ : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (fl.x q) (S₁ q)) p)
    (hS₂ : MDifferentiableAt (I.prod 𝓘(ℝ)) IN.tangent
      (fun q => TotalSpace.mk' EN (fl.x q) (S₂ q)) p)
    (heq : ∀ s : ℝ, S₁ (p.1, s) = S₂ (p.1, s)) :
    fl.Dt S₁ p = fl.Dt S₂ p := by
  rw [fl.Dt_eq_alongMap_fiber hS₁, fl.Dt_eq_alongMap_fiber hS₂]
  have hfun : (fun s : ℝ => S₁ (p.1, s)) = fun s : ℝ => S₂ (p.1, s) := funext heq
  rw [hfun]

end

section
omit [T2Space M] [T2Space N]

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

/-- Pulled-back torsion identity (`X` vs `Y`): **`D_X (x_* Y) - D_Y (x_* X) = x_* [X, Y]`**. -/
theorem Dx_dx_sub_Dx_dx {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) (p : M × ℝ) :
    fl.Dx (fun q => fl.dx q (Y q.1)) p (X p.1) - fl.Dx (fun q => fl.dx q (X q.1)) p (Y p.1) =
      fl.dx p (mlieBracket I X Y p.1) := by
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((fl.hx_sm p).of_le (by simp)) ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hY).mdifferentiable (by simp) p)
  rw [mlieBracket_liftField_liftField I hX hY p] at hcomm
  exact hcomm

end

section
omit [T2Space M]

/-- Pulled-back curvature commutator (`∂_t` vs `X`):
`D_t (D_X S) - D_X (D_t S) = R(ẋ, x_* X) S`. -/
theorem Dt_Dx_sub_Dx_Dt {S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)}
    {p : M × ℝ}
    (hS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))) :
    letI := nondegLCContMDiff gN
    fl.Dt (fun q => fl.Dx S q (X q.1)) p - fl.Dx (fun q => fl.Dt S q) p (X p.1) =
      gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (fl.dx p (X p.1)) (S p) := by
  let := nondegLCContMDiff gN
  have h := gN.leviCivitaConnection.alongMap_alongMap_sub_alongMap_alongMap
    (hS.of_le (by simp)) ((contMDiff_dtField I).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
  rw [mlieBracket_dtField_liftField I hX p, map_zero, sub_zero] at h
  exact h

/-- Pulled-back curvature commutator (`X` vs `Y`):
`D_X (D_Y S) - D_Y (D_X S) - D_{[X, Y]} S = R(x_* X, x_* Y) S`. -/
theorem Dx_Dx_sub_Dx_Dx {S : ∀ p : M × ℝ, TangentSpace IN (fl.x p)}
    {p : M × ℝ}
    (hS : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞ (fun q => TotalSpace.mk' EN (fl.x q) (S q)) p)
    {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) :
    letI := nondegLCContMDiff gN
    fl.Dx (fun q => fl.Dx S q (Y q.1)) p (X p.1) -
        fl.Dx (fun q => fl.Dx S q (X q.1)) p (Y p.1) -
        fl.Dx S p (mlieBracket I X Y p.1) =
      gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (S p) := by
  let := nondegLCContMDiff gN
  have h := gN.leviCivitaConnection.alongMap_alongMap_sub_alongMap_alongMap
    (hS.of_le (by simp)) ((contMDiff_liftField I hX).mdifferentiable (by simp) p)
    ((contMDiff_liftField I hY).mdifferentiable (by simp) p)
  rw [mlieBracket_liftField_liftField I hX hY p] at h
  exact h

/-! ### Proved Weingarten (2.2), Symmetry of `h`, Gauss (2.1), & Codazzi (2.4) -/

end

section
omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N]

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

/-- **Weingarten Formula (Eq. (2.2))**: `∇̄_v ν = x_* (W v)`. -/
theorem weingarten_formula {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    fl.Dx fl.ν p v = fl.dx p (fl.W p v) := by
  have hdec := fl.htanProj_decomp p hp (fl.Dx fl.ν p v)
  rw [fl.gN_Dx_nu_nu hp v, mul_zero, zero_smul, add_zero] at hdec
  exact hdec

/-- `g_t(W v, w) = h(v, w)`. -/
theorem g_W_eq_h {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.W p v) w = fl.h p v w := by
  rw [fl.hgMetric_eq p.2 hp p.1]
  change gN (fl.x p) (fl.dx p (fl.W p v)) (fl.dx p w) = _
  rw [← fl.weingarten_formula hp v]; rfl

/-- Normal component of `D_X (x_* Y)` is `-h(X, Y)`. -/
lemma gN_Dx_dx_nu {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Y : ∀ y : M, TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)))
    (v : TangentSpace I p.1) :
    gN (fl.x p) (fl.Dx (fun q => fl.dx q (Y q.1)) p v) (fl.ν p) = -fl.h p v (Y p.1) := by
  have hev : (fun q : M × ℝ => gN (fl.x q) (fl.ν q) (fl.dx q (Y q.1))) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
    filter_upwards [hmem] with q hq
    exact fl.hν_orth q hq (Y q.1)
  have h0 : mvfderiv (I.prod 𝓘(ℝ)) (fun q => gN (fl.x q) (fl.ν q) (fl.dx q (Y q.1))) p (v, (0 : ℝ)) = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
  have hprod := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (fl.hν_sm.mdifferentiable (by simp) p) ((fl.contMDiff_dx_lift hY).mdifferentiable (by simp) p) (v, (0 : ℝ))
  rw [hprod, nondeg_symm gN (fl.x p) (fl.ν p)] at h0
  change fl.h p v (Y p.1) + gN (fl.x p) (fl.Dx (fun q => fl.dx q (Y q.1)) p v) (fl.ν p) = 0 at h0
  linarith

end

section
omit [T2Space N]

/-- **Symmetry of the second fundamental form**: `h(v, w) = h(w, v)`. -/
theorem h_symm {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.h p v w = fl.h p w v := by
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  have htors := fl.Dx_dx_sub_Dx_dx hX hY p
  have hpair := congrArg (fun ξ => gN (fl.x p) ξ (fl.ν p)) htors
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, nondeg_symm gN (fl.x p) (fl.dx p _) (fl.ν p)] at hpair
  have horth : gN (fl.x p) (fl.ν p) (fl.dx p (mlieBracket I X Y p.1)) = 0 := fl.hν_orth p hp _
  rw [horth, fl.gN_Dx_dx_nu hp hY (X p.1), fl.gN_Dx_dx_nu hp hX (Y p.1), hxX, hyY] at hpair
  linarith

/-- Symmetry of `g̃`: `g̃(v, w) = g̃(w, v)`. -/
lemma gTilde_symm {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.gTilde p v w = fl.gTilde p w v := by
  unfold gTilde; rw [fl.h_symm hp v w]

/-- Self-adjointness of `W` with respect to `g_t`: `g(W v, w) = g(v, W w)`. -/
theorem g_W_symm {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.W p v) w = fl.gMetric p.2 hp p.1 v (fl.W p w) := by
  rw [fl.g_W_eq_h hp v w, fl.h_symm hp v w, ← fl.g_W_eq_h hp w v,
    (fl.gMetric p.2 hp).apply_comm p.1]

section
omit [T2Space M]

/-- `h(W⁻¹ v, w) = g(v, w)`. -/
lemma h_WInv {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.h p (fl.WInv hp v) w = fl.gMetric p.2 hp p.1 v w := by
  have hgt : fl.gTilde p (fl.WInv hp v) w = (fl.f p.1 p.2)⁻¹ * fl.gMetric p.2 hp p.1 v w := by
    unfold WInv gTilde h
    rw [fl.Dx_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h1 := fl.gTilde_gTildeSharp hp (fl.gMetric p.2 hp p.1 v) w
    unfold gTilde h at h1
    rw [← mul_assoc, mul_comm (fl.f p.1 p.2)⁻¹ (fl.f p.1 p.2)⁻¹, mul_assoc, h1]
  have hfne := fl.hf_ne p.1 p.2 hp
  unfold gTilde at hgt
  exact mul_left_cancel₀ (inv_ne_zero hfne) hgt

/-- `W(W⁻¹ v) = v`. -/
lemma W_WInv {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    fl.W p (fl.WInv hp v) = v :=
  fl.g_eq_of_eq_all hp fun w => by rw [fl.g_W_eq_h hp, fl.h_WInv hp]

/-- `W⁻¹(W v) = v`. -/
lemma WInv_W {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    fl.WInv hp (fl.W p v) = v :=
  fl.gTilde_eq_of_eq_all hp fun w => by
    unfold gTilde
    rw [fl.h_WInv hp, fl.g_W_eq_h hp]

end

/-- Self-adjointness of `W⁻¹` with respect to `g_t`. -/
lemma g_WInv_symm {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.WInv hp v) w = fl.gMetric p.2 hp p.1 v (fl.WInv hp w) := by
  calc fl.gMetric p.2 hp p.1 (fl.WInv hp v) w
    _ = fl.gMetric p.2 hp p.1 (fl.WInv hp v) (fl.W p (fl.WInv hp w)) := by rw [fl.W_WInv hp]
    _ = fl.gMetric p.2 hp p.1 (fl.W p (fl.WInv hp v)) (fl.WInv hp w) := (fl.g_W_symm hp _ _).symm
    _ = fl.gMetric p.2 hp p.1 v (fl.WInv hp w) := by rw [fl.W_WInv hp]

/-- **Gauss Formula (Eq. (2.1))**: for any smooth spatial vector field `Y` on `M`,
`∇̄_v (x_* Y) = x_* (∇_v Y) - σ h(v, Y) ν`! -/
theorem gauss_formula {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Y : ∀ y : M, TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)))
    (v : TangentSpace I p.1) :
    fl.Dx (fun q => fl.dx q (Y q.1)) p v =
      fl.dx p (fl.cov p.2 hp Y p.1 v) - (fl.σ * fl.h p v (Y p.1)) • fl.ν p := by
  rcases p with ⟨y₀, t₀⟩
  have hdec := fl.htanProj_decomp (y₀, t₀) hp (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) v)
  rw [fl.gN_Dx_dx_nu hp hY v, mul_neg, neg_smul, ← sub_eq_add_neg] at hdec
  have htan_eq : fl.tanProj (y₀, t₀) (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) v) =
      fl.cov t₀ hp Y y₀ v := by
    apply fl.g_eq_of_eq_all (p := (y₀, t₀)) hp
    intro w
    obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨Z', hZ', hzZ'⟩ := exists_contMDiff_section_eq I E ∞ w
    have hg_pair : ∀ {U W : ∀ y : M, TangentSpace I y},
        CMDiff ∞ (T% U) → CMDiff ∞ (T% W) → ∀ (A : ∀ y : M, TangentSpace I y),
        mvfderiv I (fun y => fl.gMetric t₀ hp y (U y) (W y)) y₀ (A y₀) =
          gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (U q.1)) (y₀, t₀) (A y₀)) (fl.dx (y₀, t₀) (W y₀)) +
          gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (U y₀)) (fl.Dx (fun q => fl.dx q (W q.1)) (y₀, t₀) (A y₀)) := by
      intro U W hU hW A
      have hfun : (fun y => fl.gMetric t₀ hp y (U y) (W y)) =
          fun y => gN (fl.x (y, t₀)) (fl.dx (y, t₀) (U y)) (fl.dx (y, t₀) (W y)) :=
        funext fun y => fl.hgMetric_eq t₀ hp y (U y) (W y)
      rw [hfun, ← mvfderiv_prod_liftField I (p := (y₀, t₀))
        (nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) (y₀, t₀))
          ((fl.contMDiff_dx_lift hU).mdifferentiable (by simp) (y₀, t₀))
          ((fl.contMDiff_dx_lift hW).mdifferentiable (by simp) (y₀, t₀)))
        (A y₀)]
      exact nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) (y₀, t₀))
        ((fl.contMDiff_dx_lift hU).mdifferentiable (by simp) (y₀, t₀))
        ((fl.contMDiff_dx_lift hW).mdifferentiable (by simp) (y₀, t₀)) (A y₀, (0 : ℝ))
    have hkosz := (fl.gMetric t₀ hp).two_apply_leviCivitaConnection_eq_koszul
      (hX.mdifferentiable (by simp) y₀) (hY.mdifferentiable (by simp) y₀)
      (hZ'.mdifferentiable (by simp) y₀)
    rw [ContMDiffNondegenerateMetric.koszul_apply,
      hg_pair hY hZ' X, hg_pair hZ' hX Y, hg_pair hX hY Z',
      fl.hgMetric_eq t₀ hp y₀, fl.hgMetric_eq t₀ hp y₀,
      fl.hgMetric_eq t₀ hp y₀, fl.hgMetric_eq t₀ hp y₀] at hkosz
    have hbr1 : gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (mlieBracket I X Y y₀)) (fl.dx (y₀, t₀) (Z' y₀)) =
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) (X y₀)) (fl.dx (y₀, t₀) (Z' y₀)) -
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (X q.1)) (y₀, t₀) (Y y₀)) (fl.dx (y₀, t₀) (Z' y₀)) := by
      rw [← fl.Dx_dx_sub_Dx_dx hX hY (y₀, t₀), map_sub, FunLike.coe_sub, Pi.sub_apply]
    have hbr2 : gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (mlieBracket I X Z' y₀)) (fl.dx (y₀, t₀) (Y y₀)) =
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (Z' q.1)) (y₀, t₀) (X y₀)) (fl.dx (y₀, t₀) (Y y₀)) -
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (X q.1)) (y₀, t₀) (Z' y₀)) (fl.dx (y₀, t₀) (Y y₀)) := by
      rw [← fl.Dx_dx_sub_Dx_dx hX hZ' (y₀, t₀), map_sub, FunLike.coe_sub, Pi.sub_apply]
    have hbr3 : gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (mlieBracket I Y Z' y₀)) (fl.dx (y₀, t₀) (X y₀)) =
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (Z' q.1)) (y₀, t₀) (Y y₀)) (fl.dx (y₀, t₀) (X y₀)) -
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) (Z' y₀)) (fl.dx (y₀, t₀) (X y₀)) := by
      rw [← fl.Dx_dx_sub_Dx_dx hY hZ' (y₀, t₀), map_sub, FunLike.coe_sub, Pi.sub_apply]
    have hsym1 := nondeg_symm gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (Y y₀)) (fl.Dx (fun q => fl.dx q (Z' q.1)) (y₀, t₀) (X y₀))
    have hsym2 := nondeg_symm gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (Z' y₀)) (fl.Dx (fun q => fl.dx q (X q.1)) (y₀, t₀) (Y y₀))
    have hsym3 := nondeg_symm gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (X y₀)) (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) (Z' y₀))
    have hsym4 := nondeg_symm gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (X y₀)) (fl.Dx (fun q => fl.dx q (Z' q.1)) (y₀, t₀) (Y y₀))
    have hsym5 := nondeg_symm gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (Y y₀)) (fl.Dx (fun q => fl.dx q (X q.1)) (y₀, t₀) (Z' y₀))
    have hsym6 := nondeg_symm gN (fl.x (y₀, t₀)) (fl.dx (y₀, t₀) (Z' y₀)) (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) (X y₀))
    unfold dx at hkosz hbr1 hbr2 hbr3 hsym1 hsym2 hsym3 hsym4 hsym5 hsym6
    have heq2 : fl.gMetric t₀ hp y₀ (fl.cov t₀ hp Y y₀ (X y₀)) (Z' y₀) =
        gN (fl.x (y₀, t₀)) (fl.Dx (fun q => fl.dx q (Y q.1)) (y₀, t₀) (X y₀)) (fl.dx (y₀, t₀) (Z' y₀)) := by
      rw [fl.hgMetric_eq t₀ hp y₀]
      unfold cov dx; linarith
    rw [hxX, hzZ'] at heq2
    exact (fl.g_tanProj_eq (p := (y₀, t₀)) hp _ w).trans heq2.symm
  rw [← htan_eq]
  exact hdec

/-- **Time-dependent Gauss Formula**: for ANY smooth time-dependent spatial field
`Z : ∀ q : M × ℝ, TangentSpace I q.1` (smooth at `p` with `p.2 ∈ (0, T)`),
`D_v (x_* Z) = x_* (∇_v (Z(·, t))) - σ h(v, Z) ν`! -/
theorem gauss_formula_timeField {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun q => TotalSpace.mk' E q.1 (Z q)) p)
    (v : TangentSpace I p.1) :
    fl.Dx (fun q => fl.dx q (Z q)) p v =
      fl.dx p (fl.cov p.2 hp (fun y => Z (y, p.2)) p.1 v) - (fl.σ * fl.h p v (Z p)) • fl.ν p := by
  -- Extend the spatial slice `y ↦ Z (y, p.2)` around `p.1` using a smooth global section `Y` agreeing near `p.1`!
  let Zt : ∀ y : M, TangentSpace I y := fun y => Z (y, p.2)
  have hZt_at : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Zt y)) p.1 :=
    hZ.comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
  -- Express `Zt` near `p.1` in a global smooth frame `E_i` via `contMDiffExtend`!
  let e := trivializationAt E (TangentSpace I) p.1
  let β := Module.finBasis ℝ E
  have he : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  let F : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y :=
    fun i => FiberBundle.contMDiffExtend I E (e.symmL ℝ p.1 (β i))
  have hF_sm : ∀ i, CMDiff ∞ (T% (F i)) := fun i => FiberBundle.contMDiff_contMDiffExtend I E _
  have hF_ev : ∀ i, F i =ᶠ[𝓝 p.1] e.localFrame β i := by
    intro i
    have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend I E (e.symmL ℝ p.1 (β i))
    filter_upwards [h1, e.open_baseSet.mem_nhds he] with y hy hyb
    change FiberBundle.contMDiffExtend I E (e.symmL ℝ p.1 (β i)) y = _
    rw [hy]; simp only [FiberBundle.extend, Trivialization.localFrame, hyb, dite_true, e]
    congr 1; rw [← e.continuousLinearMapAt_apply_of_mem ℝ he]
    exact e.continuousLinearMapAt_symmL (R := ℝ) he (β i)
  let c : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i y => β.repr (sectionCoord ℝ (F := E) id Zt p.1 y) i
  have hc_at : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (c i) p.1 := fun i =>
    ((β.coord i).toContinuousLinearMap.contMDiff.contMDiffAt).comp p.1
      (contMDiffAt_sectionCoord id Zt hZt_at he)
  have hZt_ev : (fun y => ∑ i, c i y • F i y) =ᶠ[𝓝 p.1] Zt := by
    have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame id Zt β continuousAt_id he
    have hall := Filter.eventually_all.mpr hF_ev
    filter_upwards [h1, hall] with y hy1 hyF
    rw [hy1]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hyF i]; rfl
  -- Compute `Dx` on the spatial slice using `Dx_eq_alongMap_slice` + `alongMap_congr`!
  have hDx_Z : fl.Dx (fun q => fl.dx q (Z q)) p v =
      ∑ i, (mvfderiv I (c i) p.1 v • fl.dx p (F i p.1) +
        c i p.1 • fl.Dx (fun q => fl.dx q (F i q.1)) p v) := by
    rw [fl.Dx_eq_alongMap_slice ((fl.contMDiffAt_dx_timeField hZ).mdifferentiableAt (by simp)) v]
    have hslice_ev : (fun y => ∑ i, c i y • fl.dx (y, p.2) (F i y)) =ᶠ[𝓝 p.1]
        fun y => fl.dx (y, p.2) (Z (y, p.2)) := by
      filter_upwards [hZt_ev] with y hy
      change ∑ i, c i y • fl.dx (y, p.2) (F i y) = fl.dx (y, p.2) (Zt y)
      rw [← hy, fl.dx_sum]
      refine Finset.sum_congr rfl fun i _ => (fl.dx_smul (y, p.2) (c i y) (F i y)).symm
    have hF_dx_md : ∀ i, MDifferentiableAt I 𝓘(ℝ, EN)
        (sectionCoord ℝ (F := EN) (fun y => fl.x (y, p.2)) (fun y => fl.dx (y, p.2) (F i y)) (fl.x p)) p.1 :=
      fun i => mdifferentiableAt_sectionCoord (fun y => fl.x (y, p.2)) (fun y => fl.dx (y, p.2) (F i y))
        (((fl.contMDiff_dx_lift (hF_sm i)).mdifferentiable (by simp) p).comp p.1
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
        (FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p))
    rw [gN.leviCivitaConnection.alongMap_congr (fun y => fl.x (y, p.2)) (fun y => fl.dx (y, p.2) (Z (y, p.2))) hslice_ev.symm,
      gN.leviCivitaConnection.alongMap_fun_sum (fun y => fl.x (y, p.2)) _ _ fun i _ => by
        rw [sectionCoord_fun_smul]
        exact ((hc_at i).mdifferentiableAt (by simp)).smul (hF_dx_md i)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gN.leviCivitaConnection.alongMap_fun_smul (fun y => fl.x (y, p.2)) _ (c i)
      ((hc_at i).mdifferentiableAt (by simp)) (hF_dx_md i)]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [← fl.Dx_eq_alongMap_slice ((fl.contMDiff_dx_lift (hF_sm i)).mdifferentiable (by simp) p) v]
    rw [add_comm]
  -- Compute `cov p.2 hp Zt p.1 v` in the same frame!
  have hcov_Z : fl.cov p.2 hp Zt p.1 v =
      ∑ i, (mvfderiv I (c i) p.1 v • F i p.1 + c i p.1 • fl.cov p.2 hp (F i) p.1 v) := by
    have hsum_md : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (c i y • F i y)) p.1 := fun i =>
      ((hc_at i).mdifferentiableAt (by simp)).smul_section ((hF_sm i).mdifferentiable (by simp) p.1)
    have heq_cov : fl.cov p.2 hp Zt p.1 = fl.cov p.2 hp (fun y => ∑ i, c i y • F i y) p.1 :=
      ((fl.cov p.2 hp).isCovariantDerivativeOn (s := Set.univ)).congr_of_eventuallyEq_of_mem
        (hZt_at.mdifferentiableAt (by simp)) hZt_ev.symm (Set.mem_univ p.1)
    have hcov_sum : fl.cov p.2 hp (fun y => ∑ i, c i y • F i y) p.1 =
        ∑ i, fl.cov p.2 hp (fun y => c i y • F i y) p.1 := by
      have h1 := ((fl.cov p.2 hp).isCovariantDerivativeOn (s := Set.univ)).sum
        (s := Finset.univ) (τ := fun i y => c i y • F i y) (fun i _ => hsum_md i) (Set.mem_univ p.1)
      simpa only [Finset.sum_fn] using h1
    rw [heq_cov, hcov_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLv := ((fl.cov p.2 hp).isCovariantDerivativeOn (s := Set.univ)).leibniz_apply
      ((hF_sm i).mdifferentiable (by simp) p.1) ((hc_at i).mdifferentiableAt (by simp)) v (Set.mem_univ p.1)
    change fl.cov p.2 hp (c i • F i) p.1 v = _
    rw [hLv, add_comm]
  have hZp : Z p = ∑ i, c i p.1 • F i p.1 := hZt_ev.self_of_nhds.symm
  rw [hDx_Z, hcov_Z, fl.dx_sum]
  have hRHS_split : ∑ i, fl.dx p (mvfderiv I (c i) p.1 v • F i p.1 + c i p.1 • fl.cov p.2 hp (F i) p.1 v) -
      (fl.σ * fl.h p v (Z p)) • fl.ν p =
      ∑ i, (mvfderiv I (c i) p.1 v • fl.dx p (F i p.1) +
        c i p.1 • (fl.dx p (fl.cov p.2 hp (F i) p.1 v) - (fl.σ * fl.h p v (F i p.1)) • fl.ν p)) := by
    have hh_sum : fl.h p v (Z p) = ∑ i, c i p.1 * fl.h p v (F i p.1) := by
      conv_lhs => rw [hZp]
      unfold h
      rw [fl.dx_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fl.dx_smul, map_smul, smul_eq_mul]
    rw [hh_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fl.dx_add, fl.dx_smul, fl.dx_smul, smul_sub, smul_smul]
    have hassoc : c i p.1 * (fl.σ * fl.h p v (F i p.1)) = fl.σ * (c i p.1 * fl.h p v (F i p.1)) := by ring
    rw [hassoc]; abel
  rw [hRHS_split]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fl.gauss_formula hp (hF_sm i) v]

end

/-- **Codazzi Equation (Eq. (2.4))**: for smooth spatial vector fields `X, Y, Z` on `M` and `p = (y, t)`
with `t ∈ (0, T)`,
`(∇_X h)(Y, Z) - (∇_Y h)(X, Z) = Rm(x_* X, x_* Y, ν, x_* Z)`! -/
theorem codazzi_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {X Y Z : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)))
    (hZ : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Z y))) :
    (mvfderiv I (fun y => fl.h (y, p.2) (Y y) (Z y)) p.1 (X p.1) -
      fl.h p (fl.cov p.2 hp Y p.1 (X p.1)) (Z p.1) -
      fl.h p (Y p.1) (fl.cov p.2 hp Z p.1 (X p.1))) -
    (mvfderiv I (fun y => fl.h (y, p.2) (X y) (Z y)) p.1 (Y p.1) -
      fl.h p (fl.cov p.2 hp X p.1 (Y p.1)) (Z p.1) -
      fl.h p (X p.1) (fl.cov p.2 hp Z p.1 (Y p.1))) =
      nondegRm gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p) (fl.dx p (Z p.1)) := by
  have := nondegLCContMDiff gN
  have hcurv := fl.Dx_Dx_sub_Dx_Dx (fl.hν_sm p) hX hY
  have hpair := congrArg (fun ξ => gN (fl.x p) ξ (fl.dx p (Z p.1))) hcurv
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sub, FunLike.coe_sub, Pi.sub_apply] at hpair
  have hderiv_h : ∀ {U W : ∀ y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% W) →
      mvfderiv I (fun y => fl.h (y, p.2) (W y) (Z y)) p.1 (U p.1) =
        gN (fl.x p) (fl.Dx (fun q => fl.Dx fl.ν q (W q.1)) p (U p.1)) (fl.dx p (Z p.1)) +
          fl.h p (W p.1) (fl.cov p.2 hp Z p.1 (U p.1)) := by
    intro U W hU hW
    have hDW_sm := fl.contMDiffAt_Dx_lift (fl.hν_sm p) (hW p.1)
    have hDZ_sm := fl.contMDiff_dx_lift hZ
    have hmd_pair := nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      (hDW_sm.mdifferentiableAt (by simp)) (hDZ_sm.mdifferentiable (by simp) p)
    have h1 := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      (hDW_sm.mdifferentiableAt (by simp)) (hDZ_sm.mdifferentiable (by simp) p) (U p.1, (0 : ℝ))
    rw [mvfderiv_prod_liftField I hmd_pair (U p.1)] at h1
    change mvfderiv I (fun y => fl.h (y, p.2) (W y) (Z y)) p.1 (U p.1) =
      gN (fl.x p) (fl.Dx (fun q => fl.Dx fl.ν q (W q.1)) p (U p.1)) (fl.dx p (Z p.1)) +
      gN (fl.x p) (fl.Dx fl.ν p (W p.1)) (fl.Dx (fun q => fl.dx q (Z q.1)) p (U p.1)) at h1
    rw [h1, fl.gauss_formula hp hZ (U p.1)]
    simp only [map_sub, map_smul, smul_eq_mul, fl.gN_Dx_nu_nu hp (W p.1), mul_zero, sub_zero]
    rfl
  have htors_M : fl.cov p.2 hp Y p.1 (X p.1) - fl.cov p.2 hp X p.1 (Y p.1) =
      mlieBracket I X Y p.1 :=
    (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
      (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1)
  have hbr_h : gN (fl.x p) (fl.Dx fl.ν p (mlieBracket I X Y p.1)) (fl.dx p (Z p.1)) =
      fl.h p (fl.cov p.2 hp Y p.1 (X p.1)) (Z p.1) -
        fl.h p (fl.cov p.2 hp X p.1 (Y p.1)) (Z p.1) := by
    change fl.h p (mlieBracket I X Y p.1) (Z p.1) = _
    rw [← htors_M]
    unfold h Dx
    have hlin : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x fl.ν p
          (fl.cov p.2 hp Y p.1 (X p.1) - fl.cov p.2 hp X p.1 (Y p.1), (0 : ℝ)) =
        gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x fl.ν p
          (fl.cov p.2 hp Y p.1 (X p.1), (0 : ℝ)) -
        gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x fl.ν p
          (fl.cov p.2 hp X p.1 (Y p.1), (0 : ℝ)) := by
      have hsub : ((fl.cov p.2 hp Y p.1 (X p.1) - fl.cov p.2 hp X p.1 (Y p.1), (0 : ℝ)) :
            TangentSpace (I.prod 𝓘(ℝ)) p) =
          ((fl.cov p.2 hp Y p.1 (X p.1), (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) -
          ((fl.cov p.2 hp X p.1 (Y p.1), (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
        Prod.ext rfl (sub_zero (0 : ℝ)).symm
      rw [hsub]
      exact (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x fl.ν p).map_sub _ _
    rw [hlin, map_sub, FunLike.coe_sub, Pi.sub_apply]
  have hXY := hderiv_h hX hY
  have hYX := hderiv_h hY hX
  unfold nondegRm
  linarith

/-! ### Section 3.1: Eq. (3.2)–(3.3), `Dt (dx Z)`, & Lemma 3.1 -/

section
omit [T2Space N]

/-- **Equations (3.2)–(3.3)**: `D_v ẋ` is purely tangential and equals `-x_* (σ f W v + ∇_v V)`! -/
theorem ambient_deriv_xdot_explicit {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (v : TangentSpace I p.1) :
    fl.Dx fl.xdot p v =
      -fl.dx p ((fl.σ * fl.f p.1 p.2) • fl.W p v +
        fl.cov p.2 hp (fun y => fl.V_field y p.2) p.1 v) := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hev : fl.xdot =ᶠ[𝓝 p]
      fun q => (-fl.σ * fl.f q.1 q.2) • fl.ν q + (-1 : ℝ) • fl.dx q (fl.V_field q.1 q.2) := by
    filter_upwards [hmem] with q hq
    have hfq : fl.xdot q = (-fl.σ * fl.f q.1 q.2) • fl.ν q - fl.dx q (fl.V_field q.1 q.2) := fl.hflow q hq
    rw [hfq, sub_eq_add_neg, neg_one_smul]
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
  have hν_sc := mdifferentiableAt_sectionCoord fl.x fl.ν (fl.hν_sm.mdifferentiable (by simp) p) he
  have hdxV_md := (fl.contMDiffAt_dx_timeField (fl.hV_sm p)).mdifferentiableAt (by simp)
  have hdxV_sc := mdifferentiableAt_sectionCoord fl.x (fun q => fl.dx q (fl.V_field q.1 q.2)) hdxV_md he
  have hsf_md : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p :=
    mdifferentiableAt_const.mul (fl.hf_sm.mdifferentiable (by simp) p)
  let w : TangentSpace (I.prod 𝓘(ℝ)) p := (v, (0 : ℝ))
  change gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x fl.xdot p w = _
  rw [gN.leviCivitaConnection.alongMap_congr fl.x fl.xdot hev,
    gN.leviCivitaConnection.alongMap_fun_add fl.x _ _
      (by rw [sectionCoord_fun_smul]; exact hsf_md.smul hν_sc)
      (by rw [sectionCoord_fun_smul]; exact mdifferentiableAt_const.smul hdxV_sc),
    gN.leviCivitaConnection.alongMap_fun_smul fl.x fl.ν _ hsf_md hν_sc,
    gN.leviCivitaConnection.alongMap_fun_smul fl.x _ (fun _ => (-1 : ℝ)) mdifferentiableAt_const hdxV_sc]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, mvfderiv_const, FunLike.coe_zero, Pi.zero_apply,
    zero_smul, add_zero]
  have hdv : mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p w =
      -fl.σ * mvfderiv I (fun y => fl.f y p.2) p.1 v := by
    change mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p (v, (0 : ℝ)) = _
    rw [mvfderiv_prod_liftField I hsf_md v]
    have hf_t_md : MDifferentiableAt I 𝓘(ℝ) (fun y : M => fl.f y p.2) p.1 :=
      (fl.hf_sm.mdifferentiable (by simp) p).comp p.1
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [mvfderiv_fun_mul mdifferentiableAt_const hf_t_md, mvfderiv_const]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_zero, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
  change (-fl.σ * fl.f p.1 p.2) • fl.Dx fl.ν p v +
      mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p w • fl.ν p +
      (-1 : ℝ) • fl.Dx (fun q => fl.dx q (fl.V_field q.1 q.2)) p v = _
  rw [hdv, fl.weingarten_formula hp v, neg_one_smul, fl.gauss_formula_timeField hp (fl.hV_sm p) v,
    fl.h_symm hp v (fl.V_field p.1 p.2)]
  have hgrad : fl.h p (fl.V_field p.1 p.2) v = mvfderiv I (fun y => fl.f y p.2) p.1 v :=
    fl.hV_grad p hp v
  rw [hgrad, fl.dx_add, fl.dx_smul]
  simp only [neg_mul, neg_smul]
  abel

/-- Explicit formula for `A`: `A(v) = σ f W(v) + ∇_v V` (Eq. (3.3)). -/
theorem A_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    fl.A p v = (fl.σ * fl.f p.1 p.2) • fl.W p v +
      fl.cov p.2 hp (fun y => fl.V_field y p.2) p.1 v := by
  unfold A
  rw [fl.ambient_deriv_xdot_explicit hp v, map_neg, neg_neg]
  exact fl.htanProj_dx p hp _

/-- **Equation (3.3)**: `D_v ẋ = -x_* (A v)`. -/
theorem ambient_deriv_xdot {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    fl.Dx fl.xdot p v = -fl.dx p (fl.A p v) := by
  rw [fl.ambient_deriv_xdot_explicit hp v, fl.A_eq hp v]

/-- **Time-varying tangential pushforward differentiation**: for any smooth time-dependent spatial
field `Z : ∀ q : M × ℝ, TangentSpace I q.1` (smooth at `p` with `p.2 ∈ (0, T)`),
`D_t (x_* Z) = x_* (∂_t Z - A Z)`! -/
theorem Dt_dx_timeField {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun q => TotalSpace.mk' E q.1 (Z q)) p) :
    fl.Dt (fun q => fl.dx q (Z q)) p =
      fl.dx p (timeDerivVec I Z p - fl.A p (Z p)) := by
  let β := Module.finBasis ℝ E
  let n := Module.finrank ℝ E
  let b : Fin n → TangentSpace I p.1 := fun i => β i
  have hE : ∀ i : Fin n, ∃ E_i : ∀ y : M, TangentSpace I y,
      CMDiff ∞ (T% E_i) ∧ E_i p.1 = b i := fun i =>
    exists_contMDiff_section_eq I E ∞ (b i)
  choose E_i hE_sm hE_val using hE
  let c : Fin n → ℝ → ℝ := fun i s => β.repr (Z (p.1, s) : E) i
  have hZ_diff : DifferentiableAt ℝ (fun s : ℝ => (Z (p.1, s) : E)) p.2 := differentiableAt_timeFiber I hZ
  have hc_diff : ∀ i, DifferentiableAt ℝ (c i) p.2 := fun i =>
    ((β.coord i).toContinuousLinearMap.differentiableAt).comp p.2 hZ_diff
  have hZ_deriv : timeDerivVec I Z p = ∑ i : Fin n, deriv (c i) p.2 • b i := by
    have hrepr : ∀ i : Fin n, deriv (c i) p.2 = β.repr (timeDerivVec I Z p : E) i := fun i =>
      ((β.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2 hZ_diff.hasDerivAt).deriv
    change (deriv (fun s : ℝ => (Z (p.1, s) : E)) p.2) = ∑ i : Fin n, deriv (c i) p.2 • β i
    simp_rw [hrepr]
    exact (β.sum_repr _).symm
  have hZ_fiber : ∀ s : ℝ, fl.dx (p.1, s) (Z (p.1, s)) =
      ∑ i : Fin n, c i s • fl.dx (p.1, s) (E_i i p.1) := by
    intro s
    have hs : Z (p.1, s) = ∑ i : Fin n, c i s • E_i i p.1 := by
      simp_rw [hE_val]; exact (β.sum_repr (Z (p.1, s) : E)).symm
    conv_lhs => rw [hs]
    rw [fl.dx_sum]
    refine Finset.sum_congr rfl fun i _ => fl.dx_smul (p.1, s) (c i s) (E_i i p.1)
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
  have hE_sc : ∀ i, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EN)
      (sectionCoord ℝ (F := EN) (fun s => fl.x (p.1, s))
        (fun s => fl.dx (p.1, s) (E_i i p.1)) (fl.x p)) p.2 := fun i =>
    mdifferentiableAt_sectionCoord (fun s => fl.x (p.1, s))
      (fun s => fl.dx (p.1, s) (E_i i p.1))
      (((fl.contMDiff_dx_lift (hE_sm i)).mdifferentiable (by simp) p).comp p.2
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) he
  rw [fl.Dt_eq_alongMap_fiber ((fl.contMDiffAt_dx_timeField hZ).mdifferentiableAt (by simp))]
  have hfun : (fun s : ℝ => fl.dx (p.1, s) (Z (p.1, s))) =
      fun s : ℝ => ∑ i : Fin n, c i s • fl.dx (p.1, s) (E_i i p.1) := funext hZ_fiber
  let one : TangentSpace 𝓘(ℝ) p.2 := (1 : ℝ)
  change gN.leviCivitaConnection.alongMap 𝓘(ℝ) (fun s => fl.x (p.1, s))
      (fun s => fl.dx (p.1, s) (Z (p.1, s))) p.2 one = _
  rw [hfun,
    gN.leviCivitaConnection.alongMap_fun_sum (fun s => fl.x (p.1, s)) _ _ fun i _ => by
      rw [sectionCoord_fun_smul]
      exact (hc_diff i).mdifferentiableAt.smul (hE_sc i)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin n,
      gN.leviCivitaConnection.alongMap 𝓘(ℝ) (fun s => fl.x (p.1, s))
          (fun s => c i s • fl.dx (p.1, s) (E_i i p.1)) p.2 one =
        deriv (c i) p.2 • fl.dx p (b i) -
          c i p.2 • fl.dx p (fl.A p (b i)) := by
    intro i
    rw [gN.leviCivitaConnection.alongMap_fun_smul (fun s => fl.x (p.1, s)) _ (c i)
      (hc_diff i).mdifferentiableAt (hE_sc i)]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    have hmd_ci : mvfderiv 𝓘(ℝ) (c i) p.2 one = deriv (c i) p.2 := by
      have hid_vel : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) p.2
          ((1 : ℝ →L[ℝ] ℝ).smulRight one) :=
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.2).congr_mfderiv (by ext; exact (mul_one (1 : ℝ)).symm)
      exact (TauCeti.Manifold.hasDerivAt_comp_curve (γ := fun s : ℝ => s) (g := c i)
        (hc_diff i).mdifferentiableAt hid_vel).deriv.symm
    rw [hmd_ci]
    have hfiber_i : gN.leviCivitaConnection.alongMap 𝓘(ℝ) (fun s => fl.x (p.1, s))
        (fun s => fl.dx (p.1, s) (E_i i p.1)) p.2 one =
        fl.Dt (fun q => fl.dx q (E_i i q.1)) p :=
      (fl.Dt_eq_alongMap_fiber ((fl.contMDiff_dx_lift (hE_sm i)).mdifferentiable (by simp) p)).symm
    rw [hfiber_i, fl.Dt_dx_eq_Dx_xdot (hE_sm i) p, fl.ambient_deriv_xdot hp (E_i i p.1), hE_val i,
      smul_neg, add_comm, ← sub_eq_add_neg]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, fl.dx_sub, hZ_deriv, fl.dx_sum]
  have hZp : Z p = ∑ i : Fin n, c i p.2 • b i := (β.sum_repr (Z p : E)).symm
  conv_rhs => rw [hZp]
  rw [fl.A_sum, fl.dx_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => (fl.dx_smul p _ _).symm
  · refine Finset.sum_congr rfl fun i _ => by rw [fl.A_smul, fl.dx_smul]

end

/-- **Lemma 3.1** (Bryan–Ivaki–Scheuer, p. 18):
`B(X, Y) = B(Y, X) + f⁻¹ Rm(ẋ, ν, x_* X, x_* Y) = B(Y, X) + f⁻¹ Λ(X, Y) - f⁻¹ Λ(Y, X)`. -/
theorem lemma_3_1 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    fl.B p v w = fl.B p w v +
      (fl.f p.1 p.2)⁻¹ * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p v) (fl.dx p w) ∧
    fl.B p v w = fl.B p w v +
      (fl.f p.1 p.2)⁻¹ * fl.Lambda p v w - (fl.f p.1 p.2)⁻¹ * fl.Lambda p w v := by
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  have hVt_sm : CMDiff ∞ (T% (fun y : M => fl.V_field y p.2)) :=
    fl.hV_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hf_t_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y : M => fl.f y p.2) :=
    fl.hf_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hCod := fl.codazzi_eq hp hX hY hVt_sm
  -- Expand `h(X, ∇_Y V) - h(Y, ∇_X V)` using `h(U, V) = U(f)` and torsion-freeness of `cov`:
  have hUV : ∀ {U : ∀ y : M, TangentSpace I y}, CMDiff ∞ (T% U) →
      (fun y : M => fl.h (y, p.2) (U y) (fl.V_field y p.2)) =
        fun y : M => mvfderiv I (fun z => fl.f z p.2) y (U y) := fun {U} _ =>
    funext fun y => by
      rw [fl.h_symm (p := (y, p.2)) hp]
      exact fl.hV_grad (y, p.2) hp (U y)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hbr := mvfderiv_mlieBracket ((hf_t_sm p.1).of_le (by simp : minSmoothness ℝ 2 ≤ ∞)) le_rfl
    (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1)
  have htors : fl.cov p.2 hp Y p.1 (X p.1) - fl.cov p.2 hp X p.1 (Y p.1) = mlieBracket I X Y p.1 :=
    (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
      (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1)
  have hbr_h : fl.h p (fl.cov p.2 hp Y p.1 (X p.1)) (fl.V_field p.1 p.2) -
      fl.h p (fl.cov p.2 hp X p.1 (Y p.1)) (fl.V_field p.1 p.2) =
      mvfderiv I (fun y => fl.f y p.2) p.1 (mlieBracket I X Y p.1) := by
    have hgrad : ∀ u : TangentSpace I p.1,
        fl.h p (fl.V_field p.1 p.2) u = mvfderiv I (fun y => fl.f y p.2) p.1 u :=
      fun u => fl.hV_grad p hp u
    rw [fl.h_symm hp _ (fl.V_field p.1 p.2), fl.h_symm hp _ (fl.V_field p.1 p.2),
      hgrad, hgrad, ← map_sub, htors]
  rw [hUV hY, hUV hX] at hCod
  have hcomm_V : fl.h p (X p.1) (fl.cov p.2 hp (fun y => fl.V_field y p.2) p.1 (Y p.1)) -
      fl.h p (Y p.1) (fl.cov p.2 hp (fun y => fl.V_field y p.2) p.1 (X p.1)) =
      nondegRm gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p) (fl.dx p (fl.V_field p.1 p.2)) := by
    linarith
  -- Relate `Rm(dx X, dx Y, ν, dx V) = Rm(ẋ, ν, dx X, dx Y)` via `ẋ = -σ f ν - dx V`:
  have hRm_eq : nondegRm gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p) (fl.dx p (fl.V_field p.1 p.2)) =
      nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) := by
    have hV_eq : fl.dx p (fl.V_field p.1 p.2) = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.xdot p := by
      have hf := fl.hflow p hp
      change fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) at hf
      exact eq_sub_of_add_eq (by rw [hf]; abel)
    rw [hV_eq]
    unfold nondegRm
    rw [map_sub, map_smul, smul_eq_mul]
    have hself : gN (fl.x p)
        (letI := nondegLCContMDiff gN
         gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p))
        (fl.ν p) = 0 := nondegRm_self_last gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p)
    rw [hself, mul_zero, zero_sub]
    change -nondegRm gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p) (fl.xdot p) = _
    rw [nondegRm_skew_last gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.ν p) (fl.xdot p), neg_neg]
    exact nondegRm_pair_symm gN (fl.x p) (fl.dx p (X p.1)) (fl.dx p (Y p.1)) (fl.xdot p) (fl.ν p)
  -- Expand `h(v, A w) - h(w, A v)`:
  have hB_diff : fl.h p v (fl.A p w) - fl.h p w (fl.A p v) =
      nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p v) (fl.dx p w) := by
    rw [fl.A_eq hp w, fl.A_eq hp v]
    have hh_lin : ∀ a b c (s : ℝ), fl.h p a (s • b + c) = s * fl.h p a b + fl.h p a c := fun a b c s => by
      unfold h; rw [fl.dx_add, fl.dx_smul, map_add, map_smul, smul_eq_mul]
    rw [hh_lin, hh_lin]
    have hW_symm : fl.h p v (fl.W p w) = fl.h p w (fl.W p v) := by
      rw [← fl.g_W_eq_h hp v (fl.W p w), ← fl.g_W_eq_h hp w (fl.W p v),
        (fl.gMetric p.2 hp).apply_comm p.1 (fl.W p v) (fl.W p w)]
    rw [hW_symm, ← hxX, ← hyY]
    linarith
  have hpart1 : fl.B p v w = fl.B p w v +
      (fl.f p.1 p.2)⁻¹ * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p v) (fl.dx p w) := by
    unfold B gTilde
    rw [← hB_diff]; ring
  -- Second equality from First Bianchi identity: `Rm(ẋ, ν, X, Y) = Λ(X, Y) - Λ(Y, X)`!
  have hBianchi : nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p v) (fl.dx p w) =
      fl.Lambda p v w - fl.Lambda p w v := by
    have hb := nondegRm_firstBianchi gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p v) (fl.dx p w)
    have h1 := nondegRm_pair_symm gN (fl.x p) (fl.ν p) (fl.dx p v) (fl.xdot p) (fl.dx p w)
    have h2 := nondegRm_skew_first gN (fl.x p) (fl.dx p v) (fl.xdot p) (fl.ν p) (fl.dx p w)
    unfold Lambda; linarith
  exact ⟨hpart1, by rw [hpart1, hBianchi]; ring⟩

/-! ### Section 3.2: Lemma 3.2 (All 7 Evolution Equations (3.4)–(3.10)) -/

section
omit [T2Space N]

/-- **Lemma 3.2, Eq. (3.4)**: `∂_t g(v, w) = -g(A v, w) - g(v, A w)`. -/
theorem lemma_3_2_eq_3_4 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    deriv (fun s : ℝ => gN (fl.x (p.1, s)) (fl.dx (p.1, s) v) (fl.dx (p.1, s) w)) p.2 =
      -fl.gMetric p.2 hp p.1 (fl.A p v) w - fl.gMetric p.2 hp p.1 v (fl.A p w) := by
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  have h1 := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    ((fl.contMDiff_dx_lift hX).mdifferentiable (by simp) p)
    ((fl.contMDiff_dx_lift hY).mdifferentiable (by simp) p) (dtField I p)
  rw [mvfderiv_prod_dtField I
    (nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      ((fl.contMDiff_dx_lift hX).mdifferentiable (by simp) p)
      ((fl.contMDiff_dx_lift hY).mdifferentiable (by simp) p))] at h1
  change deriv (fun s => gN (fl.x (p.1, s)) (fl.dx (p.1, s) (X p.1)) (fl.dx (p.1, s) (Y p.1))) p.2 =
    gN (fl.x p) (fl.Dt (fun q => fl.dx q (X q.1)) p) (fl.dx p (Y p.1)) +
    gN (fl.x p) (fl.dx p (X p.1)) (fl.Dt (fun q => fl.dx q (Y q.1)) p) at h1
  rw [fl.Dt_dx_eq_Dx_xdot hX p, fl.Dt_dx_eq_Dx_xdot hY p,
    fl.ambient_deriv_xdot hp (X p.1), fl.ambient_deriv_xdot hp (Y p.1), hxX, hyY] at h1
  rw [h1, map_neg, FunLike.coe_neg, Pi.neg_apply, map_neg,
    fl.hgMetric_eq p.2 hp p.1, fl.hgMetric_eq p.2 hp p.1]
  unfold dx
  ring

/-- **Lemma 3.2, Eq. (3.5)**: **`D_t ν = 0`** (normal-static parametrization)! -/
theorem lemma_3_2_eq_3_5 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    fl.Dt fl.ν p = 0 := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  -- Normal component vanishes: `gN(D_t ν, ν) = 0` from differentiating `gN(ν, ν) = σ`
  have hnorm : gN (fl.x p) (fl.Dt fl.ν p) (fl.ν p) = 0 := by
    have hev : (fun q : M × ℝ => gN (fl.x q) (fl.ν q) (fl.ν q)) =ᶠ[𝓝 p] fun _ => fl.σ :=
      hmem.mono fun q hq => fl.hν_unit q hq
    have h0 : mvfderiv (I.prod 𝓘(ℝ)) (fun q => gN (fl.x q) (fl.ν q) (fl.ν q)) p (dtField I p) = 0 := by
      rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
    have hprod := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      (fl.hν_sm.mdifferentiable (by simp) p) (fl.hν_sm.mdifferentiable (by simp) p) (dtField I p)
    rw [hprod, nondeg_symm gN (fl.x p) (fl.ν p)] at h0
    change gN (fl.x p) (fl.Dt fl.ν p) (fl.ν p) + gN (fl.x p) (fl.Dt fl.ν p) (fl.ν p) = 0 at h0
    linarith
  -- Tangential component vanishes: `gN(D_t ν, x_* v) = -gN(ν, D_v ẋ) = gN(ν, x_* A v) = 0`!
  have htan : fl.tanProj p (fl.Dt fl.ν p) = 0 := by
    apply fl.g_eq_of_eq_all hp
    intro v
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply, fl.g_tanProj_eq hp]
    obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
    have hev : (fun q : M × ℝ => gN (fl.x q) (fl.ν q) (fl.dx q (X q.1))) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      hmem.mono fun q hq => fl.hν_orth q hq (X q.1)
    have h0 : mvfderiv (I.prod 𝓘(ℝ)) (fun q => gN (fl.x q) (fl.ν q) (fl.dx q (X q.1))) p (dtField I p) = 0 := by
      rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
    have hprod := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      (fl.hν_sm.mdifferentiable (by simp) p) ((fl.contMDiff_dx_lift hX).mdifferentiable (by simp) p) (dtField I p)
    rw [hprod] at h0
    change gN (fl.x p) (fl.Dt fl.ν p) (fl.dx p (X p.1)) +
      gN (fl.x p) (fl.ν p) (fl.Dt (fun q => fl.dx q (X q.1)) p) = 0 at h0
    rw [fl.Dt_dx_eq_Dx_xdot hX p, fl.ambient_deriv_xdot hp (X p.1), map_neg] at h0
    have horth : gN (fl.x p) (fl.ν p) (fl.dx p (fl.A p (X p.1))) = 0 := fl.hν_orth p hp _
    rw [horth, neg_zero, add_zero, hxX] at h0
    exact h0
  rw [fl.htanProj_decomp p hp (fl.Dt fl.ν p), htan, hnorm, mul_zero, zero_smul, add_zero]
  exact fl.dx_zero p

end

/-- **Lemma 3.2, Eq. (3.6)**: `∂_t W(v) = A(W v) + Λ^♯(v)`. -/
theorem lemma_3_2_eq_3_6 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    (deriv (fun s : ℝ => (fl.W (p.1, s) v : E)) p.2 : TangentSpace I p.1) =
      fl.A p (fl.W p v) + fl.LambdaSharp hp v := by
  have := nondegLCContMDiff gN
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hcomm := fl.Dt_Dx_sub_Dx_Dt (fl.hν_sm p) hX
  -- `Dt ν = 0` on `M × (0, T)`, so `Dx (Dt ν) = 0` at `p`!
  have hDxDt : fl.Dx (fun q => fl.Dt fl.ν q) p (X p.1) = 0 := by
    have hev : (fun q => fl.Dt fl.ν q) =ᶠ[𝓝 p] fun q : M × ℝ => (0 : TangentSpace IN (fl.x q)) :=
      hmem.mono fun q hq => fl.lemma_3_2_eq_3_5 hq
    unfold Dx
    rw [gN.leviCivitaConnection.alongMap_congr fl.x _ hev,
      gN.leviCivitaConnection.alongMap_fun_zero (f := fl.x) (x := p)]
    rfl
  rw [hDxDt, sub_zero] at hcomm
  -- Also `Dx ν (X q.1) = dx q (W q (X q.1))` near `p`!
  have hDx_eq : (fun q => fl.Dx fl.ν q (X q.1)) =ᶠ[𝓝 p] fun q => fl.dx q (fl.W q (X q.1)) :=
    hmem.mono fun q hq => fl.weingarten_formula hq (X q.1)
  have hDt_W : fl.Dt (fun q => fl.Dx fl.ν q (X q.1)) p =
      fl.dx p ((deriv (fun s => (fl.W (p.1, s) v : E)) p.2 : TangentSpace I p.1) - fl.A p (fl.W p v)) := by
    have hEq := congrArg (fun L => L (dtField I p)) (gN.leviCivitaConnection.alongMap_congr fl.x _ hDx_eq)
    have h1 := fl.Dt_dx_timeField hp (fl.contMDiffAt_W hp (hX p.1))
    unfold timeDerivVec at h1
    dsimp only at h1
    rw [hxX] at h1
    exact hEq.trans h1
  rw [hDt_W, hxX] at hcomm
  apply fl.g_eq_of_eq_all hp
  intro w
  have hpair := congrArg (fun ξ => gN (fl.x p) ξ (fl.dx p w)) hcomm
  have hg1 := (fl.hgMetric_eq p.2 hp p.1
    ((deriv (fun s => (fl.W (p.1, s) v : E)) p.2 : TangentSpace I p.1) - fl.A p (fl.W p v)) w).symm
  change gN (fl.x p) (fl.dx p _) (fl.dx p w) = _ at hg1
  rw [hg1, map_sub, FunLike.coe_sub, Pi.sub_apply] at hpair
  change fl.gMetric p.2 hp p.1 (deriv (fun s => (fl.W (p.1, s) v : E)) p.2 : TangentSpace I p.1) w -
    fl.gMetric p.2 hp p.1 (fl.A p (fl.W p v)) w = fl.Lambda p v w at hpair
  rw [map_add, FunLike.coe_add, Pi.add_apply, fl.g_LambdaSharp hp v w]
  linarith

/-- **Lemma 3.2, Eq. (3.7)**: `∂_t h(v, w) = -f B(v, w) + Λ(v, w)`. -/
theorem lemma_3_2_eq_3_7 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    deriv (fun s : ℝ => fl.h (p.1, s) v w) p.2 =
      -fl.f p.1 p.2 * fl.B p v w + fl.Lambda p v w := by
  have := nondegLCContMDiff gN
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hDX_sm := fl.contMDiffAt_Dx_lift (fl.hν_sm p) (hX p.1)
  have hDY_sm := fl.contMDiff_dx_lift hY
  have h1 := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
    (hDX_sm.mdifferentiableAt (by simp)) (hDY_sm.mdifferentiable (by simp) p) (dtField I p)
  rw [mvfderiv_prod_dtField I
    (nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      (hDX_sm.mdifferentiableAt (by simp)) (hDY_sm.mdifferentiable (by simp) p))] at h1
  change deriv (fun s => fl.h (p.1, s) (X p.1) (Y p.1)) p.2 =
    gN (fl.x p) (fl.Dt (fun q => fl.Dx fl.ν q (X q.1)) p) (fl.dx p (Y p.1)) +
    gN (fl.x p) (fl.Dx fl.ν p (X p.1)) (fl.Dt (fun q => fl.dx q (Y q.1)) p) at h1
  -- First term: `D_t(D_X ν) = R(ẋ, x_* X) ν` since `D_t ν = 0` near `p`!
  have hcomm := fl.Dt_Dx_sub_Dx_Dt (fl.hν_sm p) hX
  have hDxDt : fl.Dx (fun q => fl.Dt fl.ν q) p (X p.1) = 0 := by
    have hev : (fun q => fl.Dt fl.ν q) =ᶠ[𝓝 p] fun q : M × ℝ => (0 : TangentSpace IN (fl.x q)) :=
      hmem.mono fun q hq => fl.lemma_3_2_eq_3_5 hq
    unfold Dx
    rw [gN.leviCivitaConnection.alongMap_congr fl.x _ hev,
      gN.leviCivitaConnection.alongMap_fun_zero (f := fl.x) (x := p)]
    rfl
  rw [hDxDt, sub_zero] at hcomm
  rw [hcomm, fl.Dt_dx_eq_Dx_xdot hY p, fl.ambient_deriv_xdot hp (Y p.1), map_neg, hxX, hyY] at h1
  change deriv (fun s => fl.h (p.1, s) v w) p.2 = fl.Lambda p v w + -fl.h p v (fl.A p w) at h1
  rw [h1]
  unfold B gTilde
  have hfne := fl.hf_ne p.1 p.2 hp
  field_simp [hfne]; ring

/-- **Lemma 3.2, Eq. (3.8)**: `∂_t g̃(v, w) = -B(v, w) - u g̃(v, w) + f⁻¹ Λ(v, w)`. -/
theorem lemma_3_2_eq_3_8 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1) :
    deriv (fun s : ℝ => fl.gTilde (p.1, s) v w) p.2 =
      -fl.B p v w - fl.u p.1 p.2 * fl.gTilde p v w + (fl.f p.1 p.2)⁻¹ * fl.Lambda p v w := by
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  have hf_diff : DifferentiableAt ℝ (fl.f p.1) p.2 := by
    have h1 := (fl.hf_sm p).comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id)
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  have hh_diff : DifferentiableAt ℝ (fun s => fl.h (p.1, s) v w) p.2 := by
    have hDX := fl.contMDiffAt_Dx_lift (fl.hν_sm p) (hX p.1)
    have hDY := (fl.contMDiff_dx_lift hY) p
    have hsm := nondeg_contMDiffAt_alongMap gN (fl.hx_sm p) hDX hDY
    have h1 := hsm.comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id)
    have h2 : (fun s => fl.h (p.1, s) v w) = fun s => gN (fl.x (p.1, s)) (fl.Dx fl.ν (p.1, s) (X p.1)) (fl.dx (p.1, s) (Y p.1)) := by
      funext s; rw [hxX, hyY]; rfl
    rw [h2]
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  have hfne := fl.hf_ne p.1 p.2 hp
  have hinv_diff : DifferentiableAt ℝ (fun s => (fl.f p.1 s)⁻¹) p.2 := hf_diff.inv hfne
  have hfun : (fun s => fl.gTilde (p.1, s) v w) = fun s => (fl.f p.1 s)⁻¹ * fl.h (p.1, s) v w := rfl
  rw [hfun, deriv_fun_mul hinv_diff hh_diff, deriv_fun_inv'' hf_diff hfne, fl.lemma_3_2_eq_3_7 hp v w]
  unfold u gTilde
  field_simp [hfne]; ring

/-- **Lemma 3.2, Eq. (3.9)**: `∂_t V = grad_{g̃} u + A(V) + u V - f⁻¹ (Λ^t)^{g̃♯} V`. -/
theorem lemma_3_2_eq_3_9 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    (deriv (fun s : ℝ => (fl.V_field p.1 s : E)) p.2 : TangentSpace I p.1) =
      fl.gradGTilde hp (fun y => fl.u y p.2) + fl.A p (fl.V_field p.1 p.2) +
        fl.u p.1 p.2 • fl.V_field p.1 p.2 -
        (fl.f p.1 p.2)⁻¹ • fl.LambdaTildeSharp hp (fl.V_field p.1 p.2) := by
  apply fl.gTilde_eq_of_eq_all hp
  intro v
  rw [fl.gTilde_symm hp _ v]
  -- Differentiate `g̃(v, V(p.1, s)) = v(f(·, s)) / f(p.1, s)` in `s`!
  have hmem : ∀ᶠ s : ℝ in 𝓝 p.2, s ∈ Set.Ioo 0 fl.T := isOpen_Ioo.mem_nhds hp
  have hev : (fun s : ℝ => fl.gTilde (p.1, s) v (fl.V_field p.1 s)) =ᶠ[𝓝 p.2]
      fun s : ℝ => mvfderiv I (fun y => fl.f y s) p.1 v / fl.f p.1 s := by
    filter_upwards [hmem] with s hs
    unfold gTilde
    rw [fl.h_symm (p := (p.1, s)) hs v (fl.V_field p.1 s)]
    have hgrad : fl.h (p.1, s) (fl.V_field p.1 s) v = mvfderiv I (fun y => fl.f y s) p.1 v :=
      fl.hV_grad (p.1, s) hs v
    rw [hgrad, div_eq_inv_mul]
  -- LHS derivative via basis expansion of `V(p.1, s)`!
  let β := Module.finBasis ℝ E
  let n := Module.finrank ℝ E
  let b : Fin n → TangentSpace I p.1 := fun i => β i
  let c : Fin n → ℝ → ℝ := fun i s => β.repr (fl.V_field p.1 s : E) i
  have hV_diff : DifferentiableAt ℝ (fun s => (fl.V_field p.1 s : E)) p.2 :=
    differentiableAt_timeFiber I (fl.hV_sm p)
  have hc_diff : ∀ i, DifferentiableAt ℝ (c i) p.2 := fun i =>
    ((β.coord i).toContinuousLinearMap.differentiableAt).comp p.2 hV_diff
  have hgt_diff : ∀ i, DifferentiableAt ℝ (fun s => fl.gTilde (p.1, s) v (b i)) p.2 := by
    intro i
    obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hf_d : DifferentiableAt ℝ (fun s => (fl.f p.1 s)⁻¹) p.2 :=
      ((contMDiffAt_iff_contDiffAt.mp ((fl.hf_sm p).comp p.2
        (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)).inv
        (fl.hf_ne p.1 p.2 hp)
    have hh_d : DifferentiableAt ℝ (fun s => fl.h (p.1, s) v (b i)) p.2 := by
      have hsm := nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
        (fl.contMDiffAt_Dx_lift (fl.hν_sm p) (hX p.1)) ((fl.contMDiff_dx_lift hY) p)
      have hfun : (fun s => fl.h (p.1, s) v (b i)) =
          fun s => gN (fl.x (p.1, s)) (fl.Dx fl.ν (p.1, s) (X p.1)) (fl.dx (p.1, s) (Y p.1)) := by
        funext s; rw [hxX, hyY]; rfl
      rw [hfun]
      exact (contMDiffAt_iff_contDiffAt.mp
        (hsm.comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
    exact hf_d.mul hh_d
  have hLHS : deriv (fun s => fl.gTilde (p.1, s) v (fl.V_field p.1 s)) p.2 =
      -fl.B p v (fl.V_field p.1 p.2) - fl.u p.1 p.2 * fl.gTilde p v (fl.V_field p.1 p.2) +
        (fl.f p.1 p.2)⁻¹ * fl.Lambda p v (fl.V_field p.1 p.2) +
        fl.gTilde p v (deriv (fun s => (fl.V_field p.1 s : E)) p.2 : TangentSpace I p.1) := by
    have hexp : (fun s => fl.gTilde (p.1, s) v (fl.V_field p.1 s)) =
        fun s => ∑ i : Fin n, c i s * fl.gTilde (p.1, s) v (b i) := by
      funext s
      have hs : fl.V_field p.1 s = ∑ i : Fin n, c i s • b i :=
        (β.sum_repr (fl.V_field p.1 s : E)).symm
      conv_lhs => rw [hs]
      unfold gTilde h
      rw [fl.dx_sum (p := (p.1, s)), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fl.dx_smul (p := (p.1, s)), map_smul, smul_eq_mul]; ring
    rw [hexp, deriv_fun_sum (u := Finset.univ) (A := fun i s => c i s * fl.gTilde (p.1, s) v (b i))
      fun i _ => (hc_diff i).mul (hgt_diff i)]
    have hV_deriv : (deriv (fun s => (fl.V_field p.1 s : E)) p.2 : TangentSpace I p.1) =
        ∑ i : Fin n, deriv (c i) p.2 • b i := by
      have hrepr : ∀ i : Fin n, deriv (c i) p.2 =
          β.repr (deriv (fun s => (fl.V_field p.1 s : E)) p.2) i := fun i =>
        ((β.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2 hV_diff.hasDerivAt).deriv
      change deriv (fun s => (fl.V_field p.1 s : E)) p.2 = ∑ i : Fin n, deriv (c i) p.2 • β i
      simp_rw [hrepr]; exact (β.sum_repr _).symm
    have hVp : fl.V_field p.1 p.2 = ∑ i : Fin n, c i p.2 • b i :=
      (β.sum_repr (fl.V_field p.1 p.2 : E)).symm
    have hsum_step : ∑ i : Fin n, deriv (fun s => c i s * fl.gTilde (p.1, s) v (b i)) p.2 =
        ∑ i : Fin n, (deriv (c i) p.2 * fl.gTilde p v (b i) +
          c i p.2 * (-fl.B p v (b i) - fl.u p.1 p.2 * fl.gTilde p v (b i) +
            (fl.f p.1 p.2)⁻¹ * fl.Lambda p v (b i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [deriv_fun_mul (hc_diff i) (hgt_diff i), fl.lemma_3_2_eq_3_8 hp v (b i)]
    rw [hsum_step, Finset.sum_add_distrib]
    have hgt_lin : ∀ (a : Fin n → ℝ),
        fl.gTilde p v (∑ i : Fin n, a i • b i) =
          ∑ i : Fin n, a i * fl.gTilde p v (b i) := fun a => by
      unfold gTilde h; rw [fl.dx_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [fl.dx_smul, map_smul, smul_eq_mul]; ring
    have hB_lin : fl.B p v (fl.V_field p.1 p.2) = ∑ i : Fin n, c i p.2 * fl.B p v (b i) := by
      conv_lhs => rw [hVp]
      unfold B; rw [fl.A_sum]
      have h1 : ∑ i : Fin n, fl.A p (c i p.2 • b i) =
          ∑ i : Fin n, c i p.2 • fl.A p (b i) :=
        Finset.sum_congr rfl fun i _ => fl.A_smul p _ _
      rw [h1]; unfold gTilde h; rw [fl.dx_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [fl.dx_smul, map_smul, smul_eq_mul]; ring
    have hL_lin : fl.Lambda p v (fl.V_field p.1 p.2) =
        ∑ i : Fin n, c i p.2 * fl.Lambda p v (b i) := by
      conv_lhs => rw [hVp]
      unfold Lambda nondegRm; rw [fl.dx_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [fl.dx_smul, map_smul, smul_eq_mul]
    rw [hV_deriv, hgt_lin, hB_lin, hL_lin]
    conv_rhs => rw [hVp, hgt_lin]
    rw [add_comm (∑ i, deriv (c i) p.2 * fl.gTilde p v (b i))]
    congr 1
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
    have h1 : ∑ i : Fin n, c i p.2 * (fl.u p.1 p.2 * fl.gTilde p v (b i)) =
        ∑ i : Fin n, fl.u p.1 p.2 * (c i p.2 * fl.gTilde p v (b i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin n, c i p.2 * ((fl.f p.1 p.2)⁻¹ * fl.Lambda p v (b i)) =
        ∑ i : Fin n, (fl.f p.1 p.2)⁻¹ * (c i p.2 * fl.Lambda p v (b i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
  -- RHS derivative via `deriv_mvfderiv_eq_mvfderiv_deriv`:
  have hRHS : deriv (fun s => mvfderiv I (fun y => fl.f y s) p.1 v / fl.f p.1 s) p.2 =
      mvfderiv I (fun y => fl.u y p.2) p.1 v := by
    obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
    have hvf_sm : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : M × ℝ => mvfderiv (I.prod 𝓘(ℝ)) (fun r : M × ℝ => fl.f r.1 r.2) q (liftField I X q)) :=
      (fl.hf_sm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (contMDiff_liftField I hX)
    have hvf_diff : DifferentiableAt ℝ (fun s => mvfderiv I (fun y => fl.f y s) p.1 v) p.2 := by
      have hfun : (fun s => mvfderiv I (fun y => fl.f y s) p.1 v) =
          fun s => mvfderiv (I.prod 𝓘(ℝ)) (fun r : M × ℝ => fl.f r.1 r.2) (p.1, s) (liftField I X (p.1, s)) := by
        funext s
        have h1 := mvfderiv_prod_liftField I (φ := fun r : M × ℝ => fl.f r.1 r.2)
          (fl.hf_sm.mdifferentiable (by simp) (p.1, s)) (X p.1)
        change mvfderiv (I.prod 𝓘(ℝ)) (fun r => fl.f r.1 r.2) (p.1, s) (liftField I X (p.1, s)) =
          mvfderiv I (fun y => fl.f y s) p.1 (X p.1) at h1
        rw [← hxX]; exact h1.symm
      rw [hfun]
      exact (contMDiffAt_iff_contDiffAt.mp
        ((hvf_sm p).comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
    have hf_diff : DifferentiableAt ℝ (fl.f p.1) p.2 :=
      (contMDiffAt_iff_contDiffAt.mp
        ((fl.hf_sm p).comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
    have hfne := fl.hf_ne p.1 p.2 hp
    rw [deriv_fun_div hvf_diff hf_diff hfne,
      deriv_mvfderiv_eq_mvfderiv_deriv I (φ := fun q : M × ℝ => fl.f q.1 q.2) fl.hf_sm p v]
    have hdtf_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => deriv (fl.f y) p.2) := by
      have hdt := (fl.hf_sm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (contMDiff_dtField I)
      have hfun : (fun y => deriv (fl.f y) p.2) =
          fun y => mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => fl.f q.1 q.2) (y, p.2) (dtField I (y, p.2)) := by
        funext y; exact (mvfderiv_prod_dtField I (fl.hf_sm.mdifferentiable (by simp) (y, p.2))).symm
      rw [hfun]
      exact hdt.comp (contMDiff_id.prodMk contMDiff_const)
    have hf_t_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => fl.f y p.2) :=
      fl.hf_sm.comp (contMDiff_id.prodMk contMDiff_const)
    have hdu : mvfderiv I (fun y => fl.u y p.2) p.1 v =
        (mvfderiv I (fun y => deriv (fl.f y) p.2) p.1 v * fl.f p.1 p.2 -
          deriv (fl.f p.1) p.2 * mvfderiv I (fun y => fl.f y p.2) p.1 v) / (fl.f p.1 p.2) ^ 2 := by
      have hdiv : (fun y => fl.u y p.2) = fun y => deriv (fl.f y) p.2 * (fl.f y p.2)⁻¹ :=
        funext fun y => div_eq_mul_inv _ _
      have hinv_md : MDifferentiableAt I 𝓘(ℝ) (fun y => (fl.f y p.2)⁻¹) p.1 :=
        ((hasDerivAt_inv hfne).differentiableAt.mdifferentiableAt).comp p.1
          (hf_t_sm.mdifferentiable (by simp) p.1)
      rw [hdiv, mvfderiv_fun_mul (hdtf_sm.mdifferentiable (by simp) p.1) hinv_md]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hinv : mvfderiv I (fun y => (fl.f y p.2)⁻¹) p.1 v =
          -(mvfderiv I (fun y => fl.f y p.2) p.1 v) / (fl.f p.1 p.2) ^ 2 := by
        have h1 : (fun y => fl.f y p.2 * (fl.f y p.2)⁻¹) =ᶠ[𝓝 p.1] fun _ => (1 : ℝ) := by
          filter_upwards [(hf_t_sm.continuous.continuousAt.eventually_ne hfne)] with y hy
          exact mul_inv_cancel₀ hy
        have h0 := congrArg (fun L => L v)
          (h1.mvfderiv_eq.trans (mvfderiv_const (I := I) (c := (1 : ℝ)) (x := p.1)))
        rw [mvfderiv_fun_mul (hf_t_sm.mdifferentiable (by simp) p.1) hinv_md] at h0
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          FunLike.coe_zero, Pi.zero_apply] at h0
        have h0' : fl.f p.1 p.2 ^ 2 * mvfderiv I (fun y => (fl.f y p.2)⁻¹) p.1 v +
            mvfderiv I (fun y => fl.f y p.2) p.1 v = 0 := by
          have hm := congrArg (fun r => fl.f p.1 p.2 * r) h0
          have hmul : fl.f p.1 p.2 * (fl.f p.1 p.2)⁻¹ = 1 := mul_inv_cancel₀ hfne
          calc fl.f p.1 p.2 ^ 2 * mvfderiv I (fun y => (fl.f y p.2)⁻¹) p.1 v +
                 mvfderiv I (fun y => fl.f y p.2) p.1 v
              = fl.f p.1 p.2 * (fl.f p.1 p.2 * mvfderiv I (fun y => (fl.f y p.2)⁻¹) p.1 v +
                  (fl.f p.1 p.2)⁻¹ * mvfderiv I (fun y => fl.f y p.2) p.1 v) := by
                rw [mul_add, ← mul_assoc, ← mul_assoc, hmul, one_mul, sq]
            _ = fl.f p.1 p.2 * 0 := hm
            _ = 0 := mul_zero _
        rw [eq_div_iff (pow_ne_zero 2 hfne)]
        linarith
      rw [hinv]; field_simp [hfne]; ring
    rw [hdu]; ring
  have heq_d : deriv (fun s => fl.gTilde (p.1, s) v (fl.V_field p.1 s)) p.2 =
      deriv (fun s => mvfderiv I (fun y => fl.f y s) p.1 v / fl.f p.1 s) p.2 :=
    hev.deriv_eq
  rw [hLHS, hRHS] at heq_d
  -- Expand RHS pairing `g̃(grad u + A V + u V - f⁻¹ (Λ^t)^{g̃♯} V, v)`!
  have hRHS_pair : fl.gTilde p (fl.gradGTilde hp (fun y => fl.u y p.2) + fl.A p (fl.V_field p.1 p.2) +
      fl.u p.1 p.2 • fl.V_field p.1 p.2 -
      (fl.f p.1 p.2)⁻¹ • fl.LambdaTildeSharp hp (fl.V_field p.1 p.2)) v =
    fl.gTilde p (fl.gradGTilde hp (fun y => fl.u y p.2)) v +
      fl.gTilde p (fl.A p (fl.V_field p.1 p.2)) v +
      fl.u p.1 p.2 * fl.gTilde p (fl.V_field p.1 p.2) v -
      (fl.f p.1 p.2)⁻¹ * fl.gTilde p (fl.LambdaTildeSharp hp (fl.V_field p.1 p.2)) v := by
    have hgt : ∀ a, fl.gTildeMetric p.2 hp p.1 a v = fl.gTilde p a v := fun a =>
      fl.hgTilde_eq p.2 hp p.1 a v
    rw [← hgt, map_sub, FunLike.coe_sub, Pi.sub_apply,
      map_add, FunLike.coe_add, Pi.add_apply, map_add, FunLike.coe_add, Pi.add_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hgt, hgt, hgt, hgt]
  rw [hRHS_pair, fl.gTilde_gradGTilde hp _ v, fl.gTilde_symm hp (fl.A p (fl.V_field p.1 p.2)) v,
    fl.gTilde_symm hp (fl.V_field p.1 p.2) v,
    fl.gTilde_LambdaTildeSharp hp (fl.V_field p.1 p.2) v]
  unfold B at heq_d
  linarith

/-- **Lemma 3.2, Eq. (3.10)**: `D_t ẋ = u ẋ - x_*(grad_{g̃} u) + f⁻¹ x_*((Λ^t)^{g̃♯} V)`. -/
theorem lemma_3_2_eq_3_10 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    fl.Dt fl.xdot p =
      fl.u p.1 p.2 • fl.xdot p -
        fl.dx p (fl.gradGTilde hp (fun y => fl.u y p.2)) +
        (fl.f p.1 p.2)⁻¹ • fl.dx p (fl.LambdaTildeSharp hp (fl.V_field p.1 p.2)) := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hev : fl.xdot =ᶠ[𝓝 p]
      fun q => (-fl.σ * fl.f q.1 q.2) • fl.ν q + (-1 : ℝ) • fl.dx q (fl.V_field q.1 q.2) := by
    filter_upwards [hmem] with q hq
    have hfq : fl.xdot q = (-fl.σ * fl.f q.1 q.2) • fl.ν q - fl.dx q (fl.V_field q.1 q.2) := fl.hflow q hq
    rw [hfq, sub_eq_add_neg, neg_one_smul]
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
  have hν_sc := mdifferentiableAt_sectionCoord fl.x fl.ν (fl.hν_sm.mdifferentiable (by simp) p) he
  have hdxV_md := (fl.contMDiffAt_dx_timeField (fl.hV_sm p)).mdifferentiableAt (by simp)
  have hdxV_sc := mdifferentiableAt_sectionCoord fl.x (fun q => fl.dx q (fl.V_field q.1 q.2)) hdxV_md he
  have hsf_md : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p :=
    mdifferentiableAt_const.mul (fl.hf_sm.mdifferentiable (by simp) p)
  unfold Dt
  rw [gN.leviCivitaConnection.alongMap_congr fl.x fl.xdot hev,
    gN.leviCivitaConnection.alongMap_fun_add fl.x _ _
      (by rw [sectionCoord_fun_smul]; exact hsf_md.smul hν_sc)
      (by rw [sectionCoord_fun_smul]; exact mdifferentiableAt_const.smul hdxV_sc),
    gN.leviCivitaConnection.alongMap_fun_smul fl.x fl.ν _ hsf_md hν_sc,
    gN.leviCivitaConnection.alongMap_fun_smul fl.x _ (fun _ => (-1 : ℝ)) mdifferentiableAt_const hdxV_sc]
  simp only [FunLike.coe_add, FunLike.coe_smul]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    FunLike.coe_zero, Pi.zero_apply, zero_smul, add_zero]
  have hdt_sf : mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p (dtField I p) =
      fl.u p.1 p.2 * (-fl.σ * fl.f p.1 p.2) := by
    rw [mvfderiv_prod_dtField I hsf_md, deriv_const_mul_field]
    unfold u
    have hfne := fl.hf_ne p.1 p.2 hp
    field_simp [hfne]
  change (-fl.σ * fl.f p.1 p.2) • fl.Dt fl.ν p +
      mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => -fl.σ * fl.f q.1 q.2) p (dtField I p) • fl.ν p +
      (-1 : ℝ) • fl.Dt (fun q => fl.dx q (fl.V_field q.1 q.2)) p = _
  rw [hdt_sf, fl.lemma_3_2_eq_3_5 hp, smul_zero, zero_add, neg_one_smul,
    fl.Dt_dx_timeField hp (fl.hV_sm p)]
  unfold timeDerivVec
  rw [fl.lemma_3_2_eq_3_9 hp]
  have hflow_p : fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) :=
    fl.hflow p hp
  rw [hflow_p]
  simp only [fl.dx_sub, fl.dx_add, fl.dx_smul, smul_sub, smul_smul]
  abel

/-! ### Affine Connection `∇̂` & Difference Tensor `D = ∇̂ - ∇̃` -/

section
omit [T2Space N]

/-- **Affine Gauss Equation** (Section 3, p. 20): `D_v (x_* Z) = x_* (∇̂_v Z) + g̃(v, Z) ẋ`
(note: NO `σ`-dependence!). -/
theorem affine_gauss {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun q => TotalSpace.mk' E q.1 (Z q)) p)
    (v : TangentSpace I p.1) :
    fl.Dx (fun q => fl.dx q (Z q)) p v =
      fl.dx p (fl.affineConn hp (fun y => Z (y, p.2)) v) + fl.gTilde p v (Z p) • fl.xdot p := by
  rw [fl.gauss_formula_timeField hp hZ v]
  unfold affineConn
  have hflow_p : fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) :=
    fl.hflow p hp
  rw [fl.dx_add, fl.dx_smul, hflow_p, smul_sub, smul_smul]
  have hcoeff : fl.gTilde p v (Z p) * (-fl.σ * fl.f p.1 p.2) = -(fl.σ * fl.h p v (Z p)) := by
    unfold gTilde
    have hfne := fl.hf_ne p.1 p.2 hp
    field_simp [hfne]
  rw [hcoeff, neg_smul]
  abel

/-- **Symmetry of the difference tensor `D = ∇̂ - ∇̃`**: `D(X, Y) = D(Y, X)`! -/
theorem diffTensor_symm {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) :
    fl.diffTensor hp Y (X p.1) = fl.diffTensor hp X (Y p.1) := by
  have ht1 : fl.cov p.2 hp Y p.1 (X p.1) - fl.cov p.2 hp X p.1 (Y p.1) = mlieBracket I X Y p.1 :=
    (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
      (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1)
  have ht2 : fl.covTilde p.2 hp Y p.1 (X p.1) - fl.covTilde p.2 hp X p.1 (Y p.1) = mlieBracket I X Y p.1 :=
    (fl.gTildeMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
      (hX.mdifferentiable (by simp) p.1) (hY.mdifferentiable (by simp) p.1)
  unfold diffTensor affineConn
  rw [fl.gTilde_symm hp (X p.1) (Y p.1)]
  have hsub : fl.cov p.2 hp Y p.1 (X p.1) - fl.covTilde p.2 hp Y p.1 (X p.1) =
      fl.cov p.2 hp X p.1 (Y p.1) - fl.covTilde p.2 hp X p.1 (Y p.1) := by
    have h := ht1.trans ht2.symm
    exact sub_eq_sub_iff_sub_eq_sub.mp h
  rw [add_sub_right_comm, hsub, ← add_sub_right_comm]

end

end NormalStaticFlow

end NormalStaticFlowSection

end HarnackFlows
