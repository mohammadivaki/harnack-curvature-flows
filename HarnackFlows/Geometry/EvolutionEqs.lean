import HarnackFlows.Geometry.PrincipalFrames
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import HarnackFlows.Curvature.OperatorFunctions
import HarnackFlows.PDE.ParabolicMP
import HarnackFlows.Geometry.FlowCalculus

/-!
# Higher Evolution Equations & Master Parabolic Equation (Sections 3.3–3.4)

Building on `HarnackFlows.Geometry.FlowCalculus`, `HarnackFlows.Curvature.OperatorFunctions`,
and `HarnackFlows.PDE.ParabolicMP`, this module establishes the complete second-order intrinsic
evolution calculus of Bryan–Ivaki–Scheuer (`arXiv:1703.07493`, Sections 3.3–3.4):

1. **Smoothness of derived flow fields** (`gradGTildeU`, `LambdaSharpField`, `LambdaTildeSharpV`,
   `invFLambdaTildeSharpV`, `WInvField`) via Cramer-rule smoothness (`contMDiffAt_of_nondeg_pairing`),
   plus intrinsic existence of a `g_t`-orthonormal eigenbasis of the Weingarten operator `W` at
   every point `p = (y, t)` (`exists_orthonormal_eigenbasis_W`).
2. **Lemma 3.3** (`lemma_3_3`): Evolution of the operator `A`:
   `∂_t A = A² + u A + ∇̃ grad_{g̃} u + D(·, grad_{g̃} u) - ∇(f⁻¹ (Λ^t)^{g̃♯} V) + (R̄(·, ẋ) ẋ)^⊤`.
3. **Lemma 3.4** (`lemma_3_4`): Evolution of `Λ^♯ / f`.
4. **Lemma 3.5** (`lemma_3_5`): Spatial covariant derivative `g(∇_Z (f⁻¹ (Λ^t)^{g̃♯} V), Y)`,
   retaining the exact causal factor `σ ∈ {-1, 1}` in `+σ h(Z, W⁻¹ Y) Rm(ẋ, ν, ν, ẋ)`.
5. **Lemma 3.6** (`lemma_3_6`): Trace identity for `f⁻¹ Tr(f' ∘ W ∘ A²)`.
6. Lemma 3.7. For general speed data the evolution of `u = ∂_t f / f` contains the term
   `weightCurvature / (φ(s) ψ)` from the differentiation in footnote 8. When this term
   vanishes, `CurvatureSpeedFlow.lemma_3_7_master_evolution` gives (3.12), followed by
   the inequalities at spatial extrema used in the maximum principle.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

/-! ## 1. Smoothness Wrappers, Total Flow Fields, & `g_t`-Orthonormal Eigenbasis of `W` -/

section FlowOperatorsAndSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}

namespace NormalStaticFlow

variable (fl : NormalStaticFlow I M gN)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- `tanProj p (ν p) = 0` at every `p` with `p.2 ∈ (0, T)`. -/
lemma tanProj_nu {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    fl.tanProj p (fl.ν p) = 0 := by
  have hd := fl.htanProj_decomp p hp (fl.ν p)
  rw [fl.hν_unit p hp, ← sq, fl.hσ, one_smul] at hd
  have h0 : fl.dx p (fl.tanProj p (fl.ν p)) = fl.dx p 0 := by
    rw [fl.dx_zero]
    have : fl.dx p (fl.tanProj p (fl.ν p)) + fl.ν p = fl.ν p := hd.symm
    exact add_right_cancel (this.trans (zero_add (fl.ν p)).symm)
  exact fl.dx_injective hp h0

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Smoothness of `u(y, t) = ∂_t f(y, t) / f(y, t)` at any `p` with `p.2 ∈ (0, T)`. -/
lemma contMDiffAt_u {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => fl.u q.1 q.2) p := by
  have hdt : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => deriv (fl.f q.1) q.2) := by
    have h1 := (fl.hf_sm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (contMDiff_dtField I)
    have hfun : (fun q : M × ℝ => deriv (fl.f q.1) q.2) =
        fun q : M × ℝ => mvfderiv (I.prod 𝓘(ℝ)) (fun r : M × ℝ => fl.f r.1 r.2) q (dtField I q) :=
      funext fun q => (mvfderiv_prod_dtField I (fl.hf_sm.mdifferentiable (by simp) q)).symm
    rwa [hfun]
  have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
    (contDiffAt_inv (𝕜 := ℝ) (fl.hf_ne p.1 p.2 hp)).contMDiffAt.comp p (fl.hf_sm p)
  have hdiv : (fun q : M × ℝ => fl.u q.1 q.2) =
      fun q : M × ℝ => deriv (fl.f q.1) q.2 * (fl.f q.1 q.2)⁻¹ :=
    funext fun q => div_eq_mul_inv _ _
  rw [hdiv]
  exact (hdt p).mul hinv

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Cramer-rule smoothness wrapper specialized to the induced metric `g`. -/
lemma contMDiffAt_of_g_pairing {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hZ_sm : ∀ (W : ∀ y : M, TangentSpace I y),
      ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (W y)) p.1 →
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : M × ℝ => gN (fl.x q) (fl.dx q (Z q)) (fl.dx q (W q.1))) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (Z q)) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  refine contMDiffAt_of_nondeg_pairing I
    (b := fun q u w => gN (fl.x q) (fl.dx q u) (fl.dx q w))
    (Filter.Eventually.of_forall fun q u w => nondeg_symm gN (fl.x q) (fl.dx q u) (fl.dx q w))
    (Filter.Eventually.of_forall fun q w =>
      ⟨fun u₁ u₂ => by rw [fl.dx_add, map_add, FunLike.coe_add, Pi.add_apply],
       fun c u => by rw [fl.dx_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]⟩)
    (hmem.mono fun q hq u hu => fl.g_eq_of_eq_all hq fun w => by
      rw [fl.hgMetric_eq q.2 hq q.1, map_zero, FunLike.coe_zero, Pi.zero_apply]
      exact hu w)
    (fun U V hU hV => nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
      (fl.contMDiffAt_dx_lift hU) (fl.contMDiffAt_dx_lift hV))
    hZ_sm

omit [BoundarylessManifold I M] in
/-- Cramer-rule smoothness wrapper specialized to the affine fundamental form `g̃ = h / f`. -/
lemma contMDiffAt_of_gTilde_pairing {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hZ_sm : ∀ (W : ∀ y : M, TangentSpace I y),
      ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (W y)) p.1 →
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : M × ℝ => fl.gTilde q (Z q) (W q.1)) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (Z q)) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  refine contMDiffAt_of_nondeg_pairing I (b := fl.gTilde)
    (hmem.mono fun q hq u w => fl.gTilde_symm hq u w)
    (hmem.mono fun q hq w =>
      ⟨fun u₁ u₂ => by
        rcases q with ⟨y, s⟩
        have hEq : ∀ a b : TangentSpace I y, fl.gTilde (y, s) a b = fl.gTildeMetric s hq y a b :=
          fun a b => (fl.hgTilde_eq s hq y a b).symm
        rw [hEq, hEq, hEq, map_add, FunLike.coe_add, Pi.add_apply],
       fun c u => by
        rcases q with ⟨y, s⟩
        have hEq : ∀ a b : TangentSpace I y, fl.gTilde (y, s) a b = fl.gTildeMetric s hq y a b :=
          fun a b => (fl.hgTilde_eq s hq y a b).symm
        rw [hEq, hEq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]⟩)
    (hmem.mono fun q hq u hu => fl.gTilde_eq_of_eq_all hq fun w => by
      have h0 : fl.gTilde q 0 w = 0 := by
        rcases q with ⟨y, s⟩
        have hEq : ∀ a b : TangentSpace I y, fl.gTilde (y, s) a b = fl.gTildeMetric s hq y a b :=
          fun a b => (fl.hgTilde_eq s hq y a b).symm
        rw [hEq, map_zero, FunLike.coe_zero, Pi.zero_apply]
      rw [h0]; exact hu w)
    (fun U V hU hV => by
      have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
        (contDiffAt_inv (𝕜 := ℝ) (fl.hf_ne p.1 p.2 hp)).contMDiffAt.comp p (fl.hf_sm p)
      exact hinv.mul (nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
        (fl.contMDiffAt_Dx_lift (fl.hν_sm p) hU) (fl.contMDiffAt_dx_lift hV)))
    hZ_sm

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- Smoothness of `q ↦ a q • Z q` as a time-dependent spatial tangent field. -/
lemma contMDiffAt_smul_timeField {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {a : M × ℝ → ℝ} (ha : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ a p)
    {Z : ∀ q : M × ℝ, TangentSpace I q.1}
    (hZ : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun q => TotalSpace.mk' E q.1 (Z q)) p) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (a q • Z q)) p := by
  apply fl.contMDiffAt_of_g_pairing hp
  intro W hW
  have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => a q * gN (fl.x q) (fl.dx q (Z q)) (fl.dx q (W q.1))) p :=
    ha.mul (nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
      (fl.contMDiffAt_dx_timeField hZ) (fl.contMDiffAt_dx_lift hW))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [fl.dx_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Total extension of `grad_{g̃} u(·, t)` on `M × ℝ` (equals `gradGTilde` on `M × (0, T)`). -/
def gradGTildeU (q : M × ℝ) : TangentSpace I q.1 :=
  if hq : q.2 ∈ Set.Ioo 0 fl.T then fl.gradGTilde hq (fun y => fl.u y q.2) else 0

/-- Total extension of `Λ^♯ (X q.1)` on `M × ℝ`. -/
def LambdaSharpField (X : ∀ y : M, TangentSpace I y) (q : M × ℝ) : TangentSpace I q.1 :=
  if hq : q.2 ∈ Set.Ioo 0 fl.T then fl.LambdaSharp hq (X q.1) else 0

/-- Total extension of `(Λ^t)^{g̃♯} V` on `M × ℝ`. -/
def LambdaTildeSharpV (q : M × ℝ) : TangentSpace I q.1 :=
  if hq : q.2 ∈ Set.Ioo 0 fl.T then fl.LambdaTildeSharp hq (fl.V_field q.1 q.2) else 0

/-- Total extension of `f⁻¹ • (Λ^t)^{g̃♯} V` on `M × ℝ`. -/
def invFLambdaTildeSharpV (q : M × ℝ) : TangentSpace I q.1 :=
  (fl.f q.1 q.2)⁻¹ • fl.LambdaTildeSharpV q

/-- Total extension of `W⁻¹ (X q.1)` on `M × ℝ`. -/
def WInvField (X : ∀ y : M, TangentSpace I y) (q : M × ℝ) : TangentSpace I q.1 :=
  if hq : q.2 ∈ Set.Ioo 0 fl.T then fl.WInv hq (X q.1) else 0

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma gradGTildeU_eq {q : M × ℝ} (hq : q.2 ∈ Set.Ioo 0 fl.T) :
    fl.gradGTildeU q = fl.gradGTilde hq (fun y => fl.u y q.2) := dite_eq_left hq

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma LambdaSharpField_eq {X : ∀ y : M, TangentSpace I y} {q : M × ℝ} (hq : q.2 ∈ Set.Ioo 0 fl.T) :
    fl.LambdaSharpField X q = fl.LambdaSharp hq (X q.1) := dite_eq_left hq

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma LambdaTildeSharpV_eq {q : M × ℝ} (hq : q.2 ∈ Set.Ioo 0 fl.T) :
    fl.LambdaTildeSharpV q = fl.LambdaTildeSharp hq (fl.V_field q.1 q.2) := dite_eq_left hq

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma invFLambdaTildeSharpV_eq {q : M × ℝ} (hq : q.2 ∈ Set.Ioo 0 fl.T) :
    fl.invFLambdaTildeSharpV q = (fl.f q.1 q.2)⁻¹ • fl.LambdaTildeSharp hq (fl.V_field q.1 q.2) := by
  simp only [invFLambdaTildeSharpV, LambdaTildeSharpV_eq fl hq]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
lemma WInvField_eq {X : ∀ y : M, TangentSpace I y} {q : M × ℝ} (hq : q.2 ∈ Set.Ioo 0 fl.T) :
    fl.WInvField X q = fl.WInv hq (X q.1) := dite_eq_left hq

omit [BoundarylessManifold I M] in
/-- Smoothness of `grad_{g̃} u` at any `p` with `p.2 ∈ (0, T)`. -/
lemma contMDiffAt_gradGTildeU {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (fl.gradGTildeU q)) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  apply fl.contMDiffAt_of_gTilde_pairing hp
  intro W hW
  have hW_prod : ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' (E × ℝ) q (liftField I W q)) p := by
    have hZ0 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent ∞
        (fun t : ℝ => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) t (0 : TangentSpace 𝓘(ℝ) t)) p.2 :=
      contMDiff_zeroField_real p.2
    -- Locally extend `W` via a smooth global section agreeing near `p.1`? Even simpler: `contMDiffAt_prodVectorField`!
    -- Or use `contMDiff_liftField` on `contMDiffExtend`! Let's check direct product:
    let e := trivializationAt E (TangentSpace I) p.1
    let β := Module.finBasis ℝ E
    have he := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
    let F : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y :=
      fun i => FiberBundle.contMDiffExtend I E (e.symmL ℝ p.1 (β i))
    have hF_sm : ∀ i, CMDiff ∞ (T% (F i)) := fun i => FiberBundle.contMDiff_contMDiffExtend I E _
    let c : Fin (Module.finrank ℝ E) → M → ℝ :=
      fun i y => β.repr (sectionCoord ℝ (F := E) id W p.1 y) i
    have hc_at : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (c i) p.1 := fun i =>
      ((β.coord i).toContinuousLinearMap.contMDiff.contMDiffAt).comp p.1
        (contMDiffAt_sectionCoord id W hW he)
    have hF_ev : ∀ i, F i =ᶠ[𝓝 p.1] e.localFrame β i := by
      intro i
      have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend I E (e.symmL ℝ p.1 (β i))
      filter_upwards [h1, e.open_baseSet.mem_nhds he] with y hy hyb
      change FiberBundle.contMDiffExtend I E (e.symmL ℝ p.1 (β i)) y = _
      rw [hy]; simp only [FiberBundle.extend, Trivialization.localFrame, hyb, dite_true, e]
      congr 1; rw [← e.continuousLinearMapAt_apply_of_mem ℝ he]
      exact e.continuousLinearMapAt_symmL (R := ℝ) he (β i)
    have hW_ev : (fun y => ∑ i, c i y • F i y) =ᶠ[𝓝 p.1] W := by
      have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame id W β continuousAt_id he
      have hall := Filter.eventually_all.mpr hF_ev
      filter_upwards [h1, hall] with y hy1 hyF
      rw [hy1]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hyF i]; rfl
    have hsum_sm : ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
        (fun q : M × ℝ => TotalSpace.mk' (E × ℝ) q (∑ i, c i q.1 • liftField I (F i) q)) p := by
      refine ContMDiffAt.sum_section fun i _ => ?_
      exact ((hc_at i).comp p contMDiffAt_fst).smul_section ((contMDiff_liftField I (hF_sm i)) p)
    refine hsum_sm.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hW_ev] with q hqW
    refine congrArg (TotalSpace.mk' (E × ℝ) q) ?_
    have hfst : (∑ i, c i q.1 • ((F i q.1, (0 : ℝ)) : E × ℝ)) =
        (∑ i, c i q.1 • F i q.1, (0 : ℝ)) := by
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst]; rfl
      · simp [Prod.snd_sum]
    change (W q.1, (0 : ℝ)) = ∑ i, c i q.1 • ((F i q.1, (0 : ℝ)) : E × ℝ)
    rw [hfst, hqW]
  have hu_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => fl.u q.1 q.2) p := fl.contMDiffAt_u hp
  have hdu_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => mvfderiv (I.prod 𝓘(ℝ)) (fun r : M × ℝ => fl.u r.1 r.2) q (liftField I W q)) p :=
    (hu_sm.contMDiffAt_mvfderiv_apply (m := ∞) (by simp)).comp p hW_prod
  refine hdu_sm.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with q hq
  rw [fl.gradGTildeU_eq hq, fl.gTilde_gradGTilde hq]
  exact (mvfderiv_prod_liftField I ((fl.contMDiffAt_u hq).mdifferentiableAt (by simp)) (W q.1)).symm

omit [T2Space M] [BoundarylessManifold I M] in
/-- Smoothness of `Λ^♯ (X q.1)` at any `p` with `p.2 ∈ (0, T)`. -/
lemma contMDiffAt_LambdaSharpField {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (fl.LambdaSharpField X q)) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  apply fl.contMDiffAt_of_g_pairing hp
  intro W hW
  have hRm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => fl.Lambda q (X q.1) (W q.1)) p :=
    nondeg_contMDiffAt_Rm_alongMap gN (fl.hx_sm p) (fl.contMDiff_xdot p)
      (fl.contMDiffAt_dx_lift hX) (fl.hν_sm p) (fl.contMDiffAt_dx_lift hW)
  refine hRm.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with q hq
  rcases q with ⟨y, s⟩
  rw [fl.LambdaSharpField_eq (q := (y, s)) hq]
  have hg := (fl.hgMetric_eq s hq y (fl.LambdaSharp (p := (y, s)) hq (X y)) (W y)).symm
  change gN (fl.x (y, s)) (fl.dx (y, s) (fl.LambdaSharp (p := (y, s)) hq (X y))) (fl.dx (y, s) (W y)) = _ at hg
  rw [hg]
  exact fl.g_LambdaSharp (p := (y, s)) hq (X y) (W y)

omit [BoundarylessManifold I M] in
/-- Smoothness of `(Λ^t)^{g̃♯} V` at any `p` with `p.2 ∈ (0, T)`. -/
lemma contMDiffAt_LambdaTildeSharpV {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (fl.LambdaTildeSharpV q)) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  apply fl.contMDiffAt_of_gTilde_pairing hp
  intro W hW
  have hRm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => fl.Lambda q (W q.1) (fl.V_field q.1 q.2)) p :=
    nondeg_contMDiffAt_Rm_alongMap gN (fl.hx_sm p) (fl.contMDiff_xdot p)
      (fl.contMDiffAt_dx_lift hW) (fl.hν_sm p) (fl.contMDiffAt_dx_timeField (fl.hV_sm p))
  refine hRm.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with q hq
  rw [fl.LambdaTildeSharpV_eq hq, fl.gTilde_LambdaTildeSharp hq]

omit [BoundarylessManifold I M] in
/-- Smoothness of `f⁻¹ • (Λ^t)^{g̃♯} V` at any `p` with `p.2 ∈ (0, T)`. -/
lemma contMDiffAt_invFLambdaTildeSharpV {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (fl.invFLambdaTildeSharpV q)) p := by
  have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
    (contDiffAt_inv (𝕜 := ℝ) (fl.hf_ne p.1 p.2 hp)).contMDiffAt.comp p (fl.hf_sm p)
  exact fl.contMDiffAt_smul_timeField hp hinv (fl.contMDiffAt_LambdaTildeSharpV hp)

omit [BoundarylessManifold I M] in
/-- Smoothness of `W⁻¹ (X q.1)` at any `p` with `p.2 ∈ (0, T)`. -/
lemma contMDiffAt_WInvField {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞
      (fun q : M × ℝ => TotalSpace.mk' E q.1 (fl.WInvField X q)) p := by
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  apply fl.contMDiffAt_of_gTilde_pairing hp
  intro W hW
  have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
    (contDiffAt_inv (𝕜 := ℝ) (fl.hf_ne p.1 p.2 hp)).contMDiffAt.comp p (fl.hf_sm p)
  have hg_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹ * gN (fl.x q) (fl.dx q (X q.1)) (fl.dx q (W q.1))) p :=
    hinv.mul (nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
      (fl.contMDiffAt_dx_lift hX) (fl.contMDiffAt_dx_lift hW))
  refine hg_sm.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with q hq
  rcases q with ⟨y, s⟩
  rw [fl.WInvField_eq (q := (y, s)) hq]
  unfold gTilde
  rw [fl.h_WInv (p := (y, s)) hq, fl.hgMetric_eq s hq y]
  rfl

omit [BoundarylessManifold I M] [T2Space N] in
/-- **Intrinsic `g_t`-Orthonormal Eigenbasis of the Weingarten Operator `W`**:
at every point `p = (y, t)` with `t ∈ (0, T)` and `Module.finrank ℝ E = n`, there exists a basis
`e` of `T_y M` and strictly positive principal curvatures `κ : Fin n → ℝ` such that:
1. `g_t(e i, e j) = if i = j then 1 else 0`,
2. `W p (e i) = κ i • e i`,
3. `0 < κ i` for all `i`. -/
theorem exists_orthonormal_eigenbasis_W {n : ℕ} (hn : Module.finrank ℝ E = n)
    {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) :
    ∃ (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧
      (∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, fl.W p (e i) = κ i • e i) := by
  let W : Module.End ℝ (TangentSpace I p.1) :=
    { toFun := fl.W p
      map_add' := fl.W_add p
      map_smul' := fl.W_smul p }
  refine principal_frame hn (fl.gMetric p.2 hp p.1) W ((fl.gMetric p.2 hp).apply_comm p.1)
    (fl.hg_pos p.2 hp p.1) (fl.g_W_symm hp) ?_
  intro v hv
  change 0 < fl.gMetric p.2 hp p.1 (fl.W p v) v
  rw [fl.g_W_eq_h hp v v]
  exact fl.hh_pos p hp v hv

/-! ## 2. Higher Evolution Identities: Lemmas 3.3, 3.4, 3.5, & 3.6 -/

omit [BoundarylessManifold I M] in
/-- **Connection Hessian = `g̃(∇̃_v grad_{g̃} φ, w)`**: for any smooth `φ : M → ℝ`, the `g̃`-inner
product of `∇̃_v (grad_{g̃} φ)` with `w` equals `connHessian I (fl.covTilde p.2 hp) φ p.1 v w`! -/
lemma gTilde_covTilde_gradGTilde_eq_connHessian {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (v w : TangentSpace I p.1) :
    fl.gTilde p
        (fl.covTilde p.2 hp (fun y => fl.gradGTilde (p := (y, p.2)) hp φ) p.1 v) w =
      connHessian I (fl.covTilde p.2 hp) φ p.1 v w := by
  let Gφ : ∀ y : M, TangentSpace I y := fun y => fl.gradGTilde (p := (y, p.2)) hp φ
  have hgrad_sm : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Gφ y)) := by
    intro y
    have hcomp := (fl.contMDiffAt_of_gTilde_pairing (p := (y, p.2)) hp
      (Z := fun q => if hq : q.2 ∈ Set.Ioo 0 fl.T then fl.gradGTilde hq φ else 0)
      (fun W hW => by
        have hmem : ∀ᶠ q : M × ℝ in 𝓝 (y, p.2), q.2 ∈ Set.Ioo 0 fl.T :=
          continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
        have hsm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
            (fun q : M × ℝ => mvfderiv I φ q.1 (W q.1)) (y, p.2) :=
          ((hφ.contMDiff_mvfderiv_apply (m := ∞) (by simp)).contMDiffAt.comp y hW).comp
            (y, p.2) contMDiffAt_fst
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [hmem] with q hq
        simp only [hq, dite_true, fl.gTilde_gradGTilde hq])).comp y
      (contMDiffAt_id.prodMk contMDiffAt_const)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply, id_eq, Gφ]
    simp only [hp, ↓reduceDIte]
  have hcompat := (fl.gTildeMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let W_ext : ∀ y : M, TangentSpace I y := FiberBundle.extend E w
  have hW_md : MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (W_ext y)) p.1 :=
    (FiberBundle.contMDiffAt_extend (I := I) (F := E) (k := ∞) w).mdifferentiableAt (by simp)
  have h1 := hcompat.mvfderiv_eq (hgrad_sm.mdifferentiable (by simp) p.1) hW_md v
  have hfun : (fun y : M => fl.gTildeMetric p.2 hp y (fl.gradGTilde (p := (y, p.2)) hp φ) (W_ext y)) =
      fun y : M => mvfderiv I φ y (W_ext y) := by
    funext y
    rw [fl.hgTilde_eq p.2 hp y]
    exact fl.gTilde_gradGTilde (p := (y, p.2)) hp φ (W_ext y)
  rw [hfun] at h1
  have hW_p1 : W_ext p.1 = w := FiberBundle.extend_apply_self E w
  rw [hW_p1] at h1
  have hgt1 : fl.gTildeMetric p.2 hp p.1
      ((fl.gTildeMetric p.2 hp).leviCivitaConnection Gφ p.1 v) w =
      fl.gTilde p (fl.covTilde p.2 hp Gφ p.1 v) w := fl.hgTilde_eq p.2 hp p.1 _ _
  have hgt2 : fl.gTildeMetric p.2 hp p.1 (Gφ p.1)
      ((fl.gTildeMetric p.2 hp).leviCivitaConnection W_ext p.1 v) =
      mvfderiv I φ p.1 (fl.covTilde p.2 hp W_ext p.1 v) := by
    rw [fl.hgTilde_eq p.2 hp p.1]
    exact fl.gTilde_gradGTilde hp φ _
  rw [hgt1, hgt2] at h1
  unfold connHessian
  change fl.gTilde p (fl.covTilde p.2 hp Gφ p.1 v) w = _
  linarith

omit [BoundarylessManifold I M] in
/-- **Lemma 3.3** (Bryan–Ivaki–Scheuer, p. 20–21):
`∂_t (A v) = A(A v) + u A v + ∇̃_v (grad_{g̃} u) + D(v, grad_{g̃} u) - ∇_v (f⁻¹ (Λ^t)^{g̃♯} V) + tanProj(R̄(x_* v, ẋ) ẋ)`. -/
theorem lemma_3_3 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v : TangentSpace I p.1) :
    (deriv (fun s : ℝ => (fl.A (p.1, s) v : E)) p.2 : TangentSpace I p.1) =
      fl.A p (fl.A p v) + fl.u p.1 p.2 • fl.A p v +
        fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 v +
        fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) v -
        fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 v +
        fl.tanProj p (letI := nondegLCContMDiff gN
          gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p v) (fl.xdot p) (fl.xdot p)) := by
  have := nondegLCContMDiff gN
  obtain ⟨X, hX, hxX⟩ := exists_contMDiff_section_eq I E ∞ v
  have hmem : ∀ᶠ q : M × ℝ in 𝓝 p, q.2 ∈ Set.Ioo 0 fl.T :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hcomm := fl.Dt_Dx_sub_Dx_Dt (fl.contMDiff_xdot p) hX
  -- Step 1: `Dt (Dx xdot (X q.1)) = dx (A(A v) - ∂_t(A v))`!
  have hDt_Dx : fl.Dt (fun q => fl.Dx fl.xdot q (X q.1)) p =
      fl.dx p (fl.A p (fl.A p v) - (deriv (fun s : ℝ => (fl.A (p.1, s) v : E)) p.2 : TangentSpace I p.1)) := by
    have hev : (fun q : M × ℝ => fl.Dx fl.xdot q (X q.1)) =ᶠ[𝓝 p]
        fun q : M × ℝ => (-1 : ℝ) • fl.dx q (fl.A q (X q.1)) :=
      hmem.mono fun q hq => by
        change fl.Dx fl.xdot q (X q.1) = (-1 : ℝ) • fl.dx q (fl.A q (X q.1))
        rw [fl.ambient_deriv_xdot hq, neg_one_smul]
    have hEq := congrArg (fun L => L (dtField I p)) (gN.leviCivitaConnection.alongMap_congr fl.x _ hev)
    have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
    have hdxA_md := (fl.contMDiffAt_dx_timeField (fl.contMDiffAt_A hp (hX p.1))).mdifferentiableAt (by simp)
    have hdxA_sc := mdifferentiableAt_sectionCoord fl.x (fun q => fl.dx q (fl.A q (X q.1))) hdxA_md he
    rw [gN.leviCivitaConnection.alongMap_fun_smul fl.x _ (fun _ => (-1 : ℝ))
      mdifferentiableAt_const hdxA_sc] at hEq
    simp only [FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.smulRight_apply, mvfderiv_const, FunLike.coe_zero, Pi.zero_apply,
      zero_smul, add_zero, neg_one_smul] at hEq
    have h1 := fl.Dt_dx_timeField hp (fl.contMDiffAt_A hp (hX p.1))
    unfold timeDerivVec at h1; dsimp only at h1; rw [hxX] at h1
    change fl.Dt (fun q => fl.Dx fl.xdot q (X q.1)) p = -fl.Dt (fun q => fl.dx q (fl.A q (X q.1))) p at hEq
    rw [hEq, h1, fl.dx_sub, fl.dx_sub, neg_sub]
  -- Step 2: `Dx (Dt xdot) p (X p.1)` via Lemma 3.2 Eq. (3.10), `affine_gauss`, and `gauss_formula_timeField`!
  have hDx_Dt : fl.Dx (fun q => fl.Dt fl.xdot q) p (X p.1) =
      -fl.u p.1 p.2 • fl.dx p (fl.A p v) -
        fl.dx p (fl.affineConn hp (fun y => fl.gradGTildeU (y, p.2)) v) +
        fl.dx p (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 v) -
        (fl.σ * fl.h p v (fl.invFLambdaTildeSharpV p)) • fl.ν p := by
    have hev : (fun q => fl.Dt fl.xdot q) =ᶠ[𝓝 p]
        fun q => (fl.u q.1 q.2 • fl.xdot q + (-1 : ℝ) • fl.dx q (fl.gradGTildeU q)) +
          fl.dx q (fl.invFLambdaTildeSharpV q) := by
      filter_upwards [hmem] with q hq
      rw [fl.lemma_3_2_eq_3_10 hq, fl.gradGTildeU_eq hq, fl.invFLambdaTildeSharpV_eq hq,
        fl.dx_smul, neg_one_smul, sub_eq_add_neg]
    have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (fl.x p)
    have hu_md : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q : M × ℝ => fl.u q.1 q.2) p :=
      (fl.contMDiffAt_u hp).mdifferentiableAt (by simp)
    have hxdot_sc := mdifferentiableAt_sectionCoord fl.x fl.xdot
      (fl.contMDiff_xdot.mdifferentiable (by simp) p) he
    have hgrad_dx_sc := mdifferentiableAt_sectionCoord fl.x (fun q => fl.dx q (fl.gradGTildeU q))
      ((fl.contMDiffAt_dx_timeField (fl.contMDiffAt_gradGTildeU hp)).mdifferentiableAt (by simp)) he
    have hinvL_dx_sc := mdifferentiableAt_sectionCoord fl.x
      (fun q => fl.dx q (fl.invFLambdaTildeSharpV q))
      ((fl.contMDiffAt_dx_timeField (fl.contMDiffAt_invFLambdaTildeSharpV hp)).mdifferentiableAt (by simp)) he
    let w : TangentSpace (I.prod 𝓘(ℝ)) p := (X p.1, (0 : ℝ))
    change gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ)) fl.x (fun q => fl.Dt fl.xdot q) p w = _
    rw [gN.leviCivitaConnection.alongMap_congr fl.x _ hev,
      gN.leviCivitaConnection.alongMap_fun_add fl.x _ _
        (by rw [sectionCoord_fun_add, sectionCoord_fun_smul, sectionCoord_fun_smul]
            exact (hu_md.smul hxdot_sc).add (mdifferentiableAt_const.smul hgrad_dx_sc))
        hinvL_dx_sc,
      gN.leviCivitaConnection.alongMap_fun_add fl.x _ _
        (by rw [sectionCoord_fun_smul]; exact hu_md.smul hxdot_sc)
        (by rw [sectionCoord_fun_smul]; exact mdifferentiableAt_const.smul hgrad_dx_sc),
      gN.leviCivitaConnection.alongMap_fun_smul fl.x fl.xdot _ hu_md hxdot_sc,
      gN.leviCivitaConnection.alongMap_fun_smul fl.x _ (fun _ => (-1 : ℝ)) mdifferentiableAt_const hgrad_dx_sc]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, mvfderiv_const, FunLike.coe_zero, Pi.zero_apply,
      zero_smul, add_zero, neg_one_smul]
    have hdu : mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => fl.u q.1 q.2) p w =
        mvfderiv I (fun y => fl.u y p.2) p.1 v := by
      change mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => fl.u q.1 q.2) p (X p.1, (0 : ℝ)) = _
      rw [mvfderiv_prod_liftField I hu_md (X p.1), hxX]
    change fl.u p.1 p.2 • fl.Dx fl.xdot p (X p.1) +
        mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ => fl.u q.1 q.2) p w • fl.xdot p +
        -fl.Dx (fun q => fl.dx q (fl.gradGTildeU q)) p (X p.1) +
        fl.Dx (fun q => fl.dx q (fl.invFLambdaTildeSharpV q)) p (X p.1) = _
    rw [hdu, hxX, fl.ambient_deriv_xdot hp v,
      fl.affine_gauss hp (fl.contMDiffAt_gradGTildeU hp) v,
      fl.gauss_formula_timeField hp (fl.contMDiffAt_invFLambdaTildeSharpV hp) v,
      fl.gradGTildeU_eq hp, fl.gTilde_symm hp v, fl.gTilde_gradGTilde hp]
    simp only [smul_neg, neg_smul]
    abel
  -- Step 3: Apply `tanProj p` to `hcomm` and use skew-symmetry of `R(ẋ, x_* v) ẋ = -R(x_* v, ẋ) ẋ`!
  rw [hDt_Dx, hDx_Dt, hxX] at hcomm
  have hproj := congrArg (fl.tanProj p) hcomm
  simp only [map_sub, map_add, map_smul, fl.tanProj_nu hp, smul_zero, sub_zero] at hproj
  change fl.tanProj p (fl.dx p _) -
      (-fl.u p.1 p.2 • fl.tanProj p (fl.dx p (fl.A p v)) -
        fl.tanProj p (fl.dx p (fl.affineConn hp (fun y => fl.gradGTildeU (y, p.2)) v)) +
        fl.tanProj p (fl.dx p (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 v))) =
      fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (fl.dx p v) (fl.xdot p))
    at hproj
  have htdx : ∀ u : TangentSpace I p.1, fl.tanProj p (fl.dx p u) = u := fun u => fl.htanProj_dx p hp u
  rw [htdx, htdx, htdx, htdx] at hproj
  have hR_skew : fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (fl.dx p v) (fl.xdot p)) =
      -fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p v) (fl.xdot p) (fl.xdot p)) := by
    rw [← map_neg]
    congr 1
    have h := congrArg (fun L => L (fl.xdot p))
      (gN.leviCivitaConnection.curvatureTensor_antisymm (fl.x p) (fl.xdot p) (fl.dx p v))
    exact h
  rw [hR_skew] at hproj
  have hdiff_def : fl.affineConn hp (fun y => fl.gradGTildeU (y, p.2)) v =
      fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 v +
        fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) v := by
    unfold diffTensor; abel
  rw [hdiff_def] at hproj
  -- Solve `A(A v) - ∂_t(A v) - (-u A v - (∇̃ grad u + D grad u) + ∇(f⁻¹ (Λ^t)^♯ V)) = -tanProj(R(x_* v, ẋ) ẋ)`!
  apply eq_of_sub_eq_zero
  have h0 : (fl.A p (fl.A p v) - (deriv (fun s : ℝ => (fl.A (p.1, s) v : E)) p.2 : TangentSpace I p.1)) -
      (-fl.u p.1 p.2 • fl.A p v -
        (fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 v +
          fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) v) +
        fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 v) +
      fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p v) (fl.xdot p) (fl.xdot p)) = 0 := by
    rw [hproj]; abel
  have h0' := congrArg Neg.neg h0
  rw [neg_zero] at h0'
  rw [← h0', neg_smul]; abel

omit [BoundarylessManifold I M] in
/-- **Lemma 3.4** (Bryan–Ivaki–Scheuer, p. 21):
`g(∂_t(Λ^♯ / f)(v), w) = f⁻¹ g(A(Λ^♯ v), w) - f⁻¹ Λ(A v, w) - f⁻¹ Rm(x_* grad_{g̃} u, x_* v, ν, x_* w) + f⁻² Rm(x_* (Λ^t)^{g̃♯} V, x_* v, ν, x_* w) + f⁻¹ (∇̄_{ẋ} Rm)(ẋ, x_* v, ν, x_* w)`. -/
theorem lemma_3_4 {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (v w : TangentSpace I p.1)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hxX : X p.1 = v) :
    fl.gMetric p.2 hp p.1
        (deriv (fun s : ℝ => (((fl.f p.1 s)⁻¹ • fl.LambdaSharpField X (p.1, s)) : E)) p.2 : TangentSpace I p.1) w =
      (fl.f p.1 p.2)⁻¹ * fl.gMetric p.2 hp p.1 (fl.A p (fl.LambdaSharp hp v)) w -
        (fl.f p.1 p.2)⁻¹ * fl.Lambda p (fl.A p v) w -
        (fl.f p.1 p.2)⁻¹ * nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p v) (fl.ν p) (fl.dx p w) +
        ((fl.f p.1 p.2) ^ 2)⁻¹ * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p v) (fl.ν p) (fl.dx p w) +
        (fl.f p.1 p.2)⁻¹ * nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p v) (fl.ν p) (fl.dx p w) := by
  have := nondegLCContMDiff gN
  obtain ⟨Y, hY, hyY⟩ := exists_contMDiff_section_eq I E ∞ w
  let Z : ∀ q : M × ℝ, TangentSpace I q.1 := fun q => (fl.f q.1 q.2)⁻¹ • fl.LambdaSharpField X q
  have hZ_sm : ContMDiffAt (I.prod 𝓘(ℝ)) I.tangent ∞ (fun q => TotalSpace.mk' E q.1 (Z q)) p := by
    have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
      (contDiffAt_inv (𝕜 := ℝ) (fl.hf_ne p.1 p.2 hp)).contMDiffAt.comp p (fl.hf_sm p)
    exact fl.contMDiffAt_smul_timeField hp hinv (fl.contMDiffAt_LambdaSharpField hp (hX p.1))
  have hZp : Z p = (fl.f p.1 p.2)⁻¹ • fl.LambdaSharp hp v := by
    simp only [Z, fl.LambdaSharpField_eq hp, hxX]
  -- Differentiate `s ↦ gN (fl.x (p.1, s)) (fl.dx (p.1, s) (Z (p.1, s))) (fl.dx (p.1, s) (Y p.1))`!
  have hLHS : deriv (fun s => gN (fl.x (p.1, s)) (fl.dx (p.1, s) (Z (p.1, s))) (fl.dx (p.1, s) w)) p.2 =
      fl.gMetric p.2 hp p.1 (timeDerivVec I Z p) w -
        fl.gMetric p.2 hp p.1 (fl.A p (Z p)) w - fl.gMetric p.2 hp p.1 (Z p) (fl.A p w) := by
    have h1 := nondeg_mvfderiv_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
      ((fl.contMDiffAt_dx_timeField hZ_sm).mdifferentiableAt (by simp))
      ((fl.contMDiff_dx_lift hY).mdifferentiable (by simp) p) (dtField I p)
    rw [mvfderiv_prod_dtField I
      (nondeg_mdifferentiableAt_alongMap gN (fl.hx_sm.mdifferentiable (by simp) p)
        ((fl.contMDiffAt_dx_timeField hZ_sm).mdifferentiableAt (by simp))
        ((fl.contMDiff_dx_lift hY).mdifferentiable (by simp) p))] at h1
    change deriv (fun s => gN (fl.x (p.1, s)) (fl.dx (p.1, s) (Z (p.1, s))) (fl.dx (p.1, s) (Y p.1))) p.2 =
      gN (fl.x p) (fl.Dt (fun q => fl.dx q (Z q)) p) (fl.dx p (Y p.1)) +
      gN (fl.x p) (fl.dx p (Z p)) (fl.Dt (fun q => fl.dx q (Y q.1)) p) at h1
    rw [fl.Dt_dx_timeField hp hZ_sm, fl.Dt_dx_eq_Dx_xdot hY p, fl.ambient_deriv_xdot hp (Y p.1),
      hyY, fl.dx_sub, map_sub, FunLike.coe_sub, Pi.sub_apply, map_neg] at h1
    rw [h1, fl.hgMetric_eq p.2 hp p.1, fl.hgMetric_eq p.2 hp p.1, fl.hgMetric_eq p.2 hp p.1]
    unfold dx; ring
  -- Meanwhile near `p.2`, `g(Z, w) = f⁻¹ * Λ(v, w)`!
  have hmem : ∀ᶠ s : ℝ in 𝓝 p.2, s ∈ Set.Ioo 0 fl.T := isOpen_Ioo.mem_nhds hp
  have hev : (fun s => gN (fl.x (p.1, s)) (fl.dx (p.1, s) (Z (p.1, s))) (fl.dx (p.1, s) w)) =ᶠ[𝓝 p.2]
      fun s => (fl.f p.1 s)⁻¹ * fl.Lambda (p.1, s) v w := by
    filter_upwards [hmem] with s hs
    have h1 := (fl.hgMetric_eq s hs p.1 (Z (p.1, s)) w).symm
    change gN (fl.x (p.1, s)) (fl.dx (p.1, s) (Z (p.1, s))) (fl.dx (p.1, s) w) = _ at h1
    rw [h1]
    simp only [Z, fl.LambdaSharpField_eq (q := (p.1, s)) hs, hxX, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, fl.g_LambdaSharp (p := (p.1, s)) hs]
  have hf_diff : DifferentiableAt ℝ (fl.f p.1) p.2 :=
    (contMDiffAt_iff_contDiffAt.mp ((fl.hf_sm p).comp p.2
      (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
  have hLam_sm : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => fl.Lambda q (X q.1) (Y q.1)) p :=
    nondeg_contMDiffAt_Rm_alongMap gN (fl.hx_sm p) (fl.contMDiff_xdot p)
      (fl.contMDiff_dx_lift hX p) (fl.hν_sm p) (fl.contMDiff_dx_lift hY p)
  have hLam_diff : DifferentiableAt ℝ (fun s => fl.Lambda (p.1, s) v w) p.2 := by
    have hfun : (fun s => fl.Lambda (p.1, s) v w) = fun s => fl.Lambda (p.1, s) (X p.1) (Y p.1) := by
      funext s; rw [hxX, hyY]
    rw [hfun]
    exact (contMDiffAt_iff_contDiffAt.mp
      (hLam_sm.comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
  have hLam_deriv : deriv (fun s => fl.Lambda (p.1, s) v w) p.2 =
      nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p v) (fl.ν p) (fl.dx p w) +
      fl.u p.1 p.2 * fl.Lambda p v w -
      nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p v) (fl.ν p) (fl.dx p w) +
      (fl.f p.1 p.2)⁻¹ * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p v) (fl.ν p) (fl.dx p w) -
      fl.Lambda p (fl.A p v) w - fl.Lambda p v (fl.A p w) := by
    have hR := nondeg_mvfderiv_Rm_alongMap gN (fl.hx_sm p) (fl.contMDiff_xdot p)
      (fl.contMDiff_dx_lift hX p) (fl.hν_sm p) (fl.contMDiff_dx_lift hY p) (dtField I p)
    change mvfderiv (I.prod 𝓘(ℝ)) (fun q => fl.Lambda q (X q.1) (Y q.1)) p (dtField I p) = _ at hR
    rw [mvfderiv_prod_dtField I (hLam_sm.mdifferentiableAt (by simp))] at hR
    change deriv (fun s => fl.Lambda (p.1, s) (X p.1) (Y p.1)) p.2 =
      nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (X p.1)) (fl.ν p) (fl.dx p (Y p.1)) +
      nondegRm gN (fl.x p) (fl.Dt fl.xdot p) (fl.dx p (X p.1)) (fl.ν p) (fl.dx p (Y p.1)) +
      nondegRm gN (fl.x p) (fl.xdot p) (fl.Dt (fun q => fl.dx q (X q.1)) p) (fl.ν p) (fl.dx p (Y p.1)) +
      nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (X p.1)) (fl.Dt fl.ν p) (fl.dx p (Y p.1)) +
      nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (X p.1)) (fl.ν p) (fl.Dt (fun q => fl.dx q (Y q.1)) p) at hR
    rw [fl.lemma_3_2_eq_3_10 hp, ← fl.gradGTildeU_eq hp, ← fl.LambdaTildeSharpV_eq hp,
      fl.Dt_dx_eq_Dx_xdot hX p, fl.Dt_dx_eq_Dx_xdot hY p,
      fl.ambient_deriv_xdot hp (X p.1), fl.ambient_deriv_xdot hp (Y p.1),
      fl.lemma_3_2_eq_3_5 hp, hxX, hyY] at hR
    rw [hR]
    unfold Lambda nondegRm
    simp only [map_add, map_sub, map_neg, map_zero, map_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_sub, Pi.sub_apply, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_zero, Pi.zero_apply,
      FunLike.coe_smul, Pi.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hfne := fl.hf_ne p.1 p.2 hp
  have heq := hev.deriv_eq
  have hprod_d : HasDerivAt (fun s => (fl.f p.1 s)⁻¹ * fl.Lambda (p.1, s) v w)
      ((-deriv (fl.f p.1) p.2 / fl.f p.1 p.2 ^ 2) * fl.Lambda p v w +
        (fl.f p.1 p.2)⁻¹ * deriv (fun s => fl.Lambda (p.1, s) v w) p.2) p.2 :=
    (hf_diff.hasDerivAt.inv hfne).fun_mul hLam_diff.hasDerivAt
  rw [hLHS, hprod_d.deriv, hLam_deriv] at heq
  rw [hZp, fl.A_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fl.g_LambdaSharp hp v (fl.A p w)] at heq
  unfold timeDerivVec at heq
  change fl.gMetric p.2 hp p.1 (deriv (fun s => (((fl.f p.1 s)⁻¹ • fl.LambdaSharpField X (p.1, s)) : E)) p.2 : TangentSpace I p.1) w - _ - _ = _ at heq
  have hu_def : deriv (fl.f p.1) p.2 / fl.f p.1 p.2 ^ 2 = fl.u p.1 p.2 * (fl.f p.1 p.2)⁻¹ := by
    unfold u; field_simp [hfne]
  have hsq_inv : ((fl.f p.1 p.2) ^ 2)⁻¹ = (fl.f p.1 p.2)⁻¹ * (fl.f p.1 p.2)⁻¹ := by
    field_simp [hfne]
  rw [hsq_inv]
  have h1 : -deriv (fl.f p.1) p.2 / fl.f p.1 p.2 ^ 2 = -(fl.u p.1 p.2 * (fl.f p.1 p.2)⁻¹) := by
    rw [neg_div, hu_def]
  rw [h1] at heq
  linarith

omit [BoundarylessManifold I M] in
/-- Helper identity for Lemma 3.5: `g(f⁻¹ (Λ^t)^{g̃♯} V, w) = -Rm(ẋ, x_* (W⁻¹ w), ν, ẋ)`. -/
lemma g_invFLambdaTildeSharpV_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) (w : TangentSpace I p.1) :
    fl.gMetric p.2 hp p.1 (fl.invFLambdaTildeSharpV p) w =
      -nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp w)) (fl.ν p) (fl.xdot p) := by
  rw [fl.invFLambdaTildeSharpV_eq hp, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    (fl.gMetric p.2 hp).apply_comm p.1,
    ← fl.h_WInv hp w (fl.LambdaTildeSharp hp (fl.V_field p.1 p.2)),
    fl.h_symm hp (fl.WInv hp w),
    show (fl.f p.1 p.2)⁻¹ * fl.h p (fl.LambdaTildeSharp hp (fl.V_field p.1 p.2)) (fl.WInv hp w) =
      fl.gTilde p (fl.LambdaTildeSharp hp (fl.V_field p.1 p.2)) (fl.WInv hp w) from rfl,
    fl.gTilde_LambdaTildeSharp hp]
  unfold Lambda
  have hV_eq : fl.dx p (fl.V_field p.1 p.2) = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.xdot p := by
    have hfl := fl.hflow p hp
    change fl.xdot p = (-fl.σ * fl.f p.1 p.2) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) at hfl
    exact eq_sub_of_add_eq (by rw [hfl]; abel)
  rw [hV_eq]
  unfold nondegRm
  rw [map_sub, map_smul, smul_eq_mul]
  have h0 : gN (fl.x p)
      (letI := nondegLCContMDiff gN
       gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp w)) (fl.ν p))
      (fl.ν p) = 0 := nondegRm_self_last gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp w)) (fl.ν p)
  rw [h0, mul_zero, zero_sub]

/-- Covariant derivative `(∇_U h)(X, Y)` of the second fundamental form at `p = (y, t)` for
smooth spatial vector fields `X, Y`. -/
def covDerivH {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (U : TangentSpace I p.1) (X Y : ∀ y : M, TangentSpace I y) : ℝ :=
  mvfderiv I (fun y => fl.h (y, p.2) (X y) (Y y)) p.1 U -
    fl.h p (fl.cov p.2 hp X p.1 U) (Y p.1) -
    fl.h p (X p.1) (fl.cov p.2 hp Y p.1 U)

omit [BoundarylessManifold I M] in
/-- **Codazzi identity for `∇_Z (W⁻¹ Y)`** (p. 22, footnote 7, ahead-of-print version).
For any smooth `Y` on `M` and `Z, U ∈ T_{p.1} M`, we have
`h(∇_Z(W⁻¹ Y), U) = g(∇_Z Y, U) - (∇_U h)(Z, W⁻¹ Y) - Rm(ν, x_* (W⁻¹ Y), x_* Z, x_* U)`. -/
lemma h_cov_WInv {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {X_Z : ∀ y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% X_Z))
    {X_U : ∀ y : M, TangentSpace I y} (hU : CMDiff ∞ (T% X_U)) :
    fl.h p (fl.cov p.2 hp (fun y => fl.WInvField Y (y, p.2)) p.1 (X_Z p.1)) (X_U p.1) =
      fl.gMetric p.2 hp p.1 (fl.cov p.2 hp Y p.1 (X_Z p.1)) (X_U p.1) -
        fl.covDerivH hp (X_U p.1) X_Z (fun y => fl.WInvField Y (y, p.2)) -
        nondegRm gN (fl.x p) (fl.ν p) (fl.dx p (fl.WInv hp (Y p.1))) (fl.dx p (X_Z p.1)) (fl.dx p (X_U p.1)) := by
  have := nondegLCContMDiff gN
  let WY : ∀ y : M, TangentSpace I y := fun y => fl.WInvField Y (y, p.2)
  have hWY_sm : CMDiff ∞ (T% WY) := fun y =>
    (fl.contMDiffAt_WInvField (p := (y, p.2)) hp (hY y)).comp y
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
  have hWY_p1 : WY p.1 = fl.WInv hp (Y p.1) := fl.WInvField_eq (q := (p.1, p.2)) hp
  -- Differentiate `h(WY y, X_U y) = g(Y y, X_U y)` along `X_Z p.1`!
  have hfun_hg : (fun y => fl.h (y, p.2) (WY y) (X_U y)) =
      fun y => fl.gMetric p.2 hp y (Y y) (X_U y) := funext fun y => by
    simp only [WY, fl.WInvField_eq (q := (y, p.2)) hp, fl.h_WInv (p := (y, p.2)) hp]
  have hderiv_eq : mvfderiv I (fun y => fl.h (y, p.2) (WY y) (X_U y)) p.1 (X_Z p.1) =
      fl.gMetric p.2 hp p.1 (fl.cov p.2 hp Y p.1 (X_Z p.1)) (X_U p.1) +
        fl.gMetric p.2 hp p.1 (Y p.1) (fl.cov p.2 hp X_U p.1 (X_Z p.1)) := by
    rw [hfun_hg]
    have hcompat := (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    exact hcompat.mvfderiv_eq (hY.mdifferentiable (by simp) p.1)
      (hU.mdifferentiable (by simp) p.1) (X_Z p.1)
  have hCod := fl.codazzi_eq hp hZ hU hWY_sm
  have hsym_h1 : (fun y => fl.h (y, p.2) (X_U y) (WY y)) = fun y => fl.h (y, p.2) (WY y) (X_U y) :=
    funext fun y => fl.h_symm (p := (y, p.2)) hp (X_U y) (WY y)
  have hsym_h2 : fl.h p (fl.cov p.2 hp WY p.1 (X_Z p.1)) (X_U p.1) =
      fl.h p (X_U p.1) (fl.cov p.2 hp WY p.1 (X_Z p.1)) := fl.h_symm hp _ _
  have hsym_h3 : fl.h p (fl.cov p.2 hp X_U p.1 (X_Z p.1)) (WY p.1) =
      fl.gMetric p.2 hp p.1 (Y p.1) (fl.cov p.2 hp X_U p.1 (X_Z p.1)) := by
    rw [fl.h_symm hp, hWY_p1, fl.h_WInv hp]
  have hRm_pair : nondegRm gN (fl.x p) (fl.dx p (X_Z p.1)) (fl.dx p (X_U p.1)) (fl.ν p) (fl.dx p (WY p.1)) =
      nondegRm gN (fl.x p) (fl.ν p) (fl.dx p (fl.WInv hp (Y p.1))) (fl.dx p (X_Z p.1)) (fl.dx p (X_U p.1)) := by
    rw [hWY_p1]
    exact nondegRm_pair_symm gN (fl.x p) (fl.dx p (X_Z p.1)) (fl.dx p (X_U p.1)) (fl.ν p) (fl.dx p (fl.WInv hp (Y p.1)))
  rw [hsym_h1, hderiv_eq, hsym_h3, hRm_pair] at hCod
  unfold covDerivH
  linarith

omit [BoundarylessManifold I M] in
/-- **Lemma 3.5** (Bryan–Ivaki–Scheuer, p. 21–23, with exact `σ`-tracking!):
given a `g_t`-orthonormal basis `e` of `T_{p.1} M`, smooth spatial fields `E_k` extending `e k`,
and smooth `X_Z`, `Y` with `X_Z p.1 = Z`, `Y p.1 = W_y`:
`g(∇_Z (f⁻¹ (Λ^t)^{g̃♯} V), W_y) = -(∇̄_{x_* Z} Rm)(ẋ, x_* (W⁻¹ W_y), ν, ẋ)`
`+ Rm(ẋ, x_* (W⁻¹ W_y), ẋ, x_* (W Z))`
`+ ∑_k (∇_{e_k} h)(Z, W⁻¹ W_y) * Rm(ẋ, x_* (W⁻¹ (e_k)), ν, ẋ)`
`+ Rm(ẋ, x_* (W⁻¹ (tanProj(R̄(ν, x_* (W⁻¹ W_y)) (x_* Z)))), ν, ẋ)`
`+ σ h(Z, W⁻¹ W_y) Rm(ẋ, ν, ν, ẋ)`
`- Λ(A Z, W⁻¹ W_y) + 2 Λ(W⁻¹ W_y, A Z)`. -/
theorem lemma_3_5 {n : ℕ} {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1))
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (E_k : Fin n → ∀ y : M, TangentSpace I y)
    (hE_sm : ∀ k, CMDiff ∞ (T% (E_k k))) (hE_val : ∀ k, E_k k p.1 = e k)
    {X_Z Y : ∀ y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% X_Z)) (hY : CMDiff ∞ (T% Y)) :
    let Z := X_Z p.1
    let w := Y p.1
    let wInv := fl.WInv hp w
    fl.gMetric p.2 hp p.1
        (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 Z) w =
      -nondegDRm gN (fl.x p) (fl.dx p Z) (fl.xdot p) (fl.dx p wInv) (fl.ν p) (fl.xdot p) +
        nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p wInv) (fl.xdot p) (fl.dx p (fl.W p Z)) +
        ∑ k : Fin n, fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) *
          nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p) +
        nondegRm gN (fl.x p) (fl.xdot p)
          (fl.dx p (fl.WInv hp (fl.tanProj p (letI := nondegLCContMDiff gN
            gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.ν p) (fl.dx p wInv) (fl.dx p Z)))))
          (fl.ν p) (fl.xdot p) +
        fl.σ * fl.h p Z wInv * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) -
        fl.Lambda p (fl.A p Z) wInv + 2 * fl.Lambda p wInv (fl.A p Z) := by
  intro Z w wInv
  have := nondegLCContMDiff gN
  let invL_slice : ∀ y : M, TangentSpace I y := fun y => fl.invFLambdaTildeSharpV (y, p.2)
  have hinvL_at : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (invL_slice y)) p.1 :=
    (fl.contMDiffAt_invFLambdaTildeSharpV hp).comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hcompat := (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  -- Differentiate `y ↦ g(invFLambdaTildeSharpV (y, p.2), Y y) = -Rm(ẋ, dx (WInvField Y), ν, ẋ)` along `Z`!
  have hLHS := hcompat.mvfderiv_eq (hinvL_at.mdifferentiableAt (by simp))
    (hY.mdifferentiable (by simp) p.1) Z
  have hfun : (fun y : M => fl.gMetric p.2 hp y (fl.invFLambdaTildeSharpV (y, p.2)) (Y y)) =
      fun y : M => -nondegRm gN (fl.x (y, p.2)) (fl.xdot (y, p.2))
        (fl.dx (y, p.2) (fl.WInvField Y (y, p.2))) (fl.ν (y, p.2)) (fl.xdot (y, p.2)) := by
    funext y
    rw [fl.g_invFLambdaTildeSharpV_eq (p := (y, p.2)) hp (Y y), fl.WInvField_eq (q := (y, p.2)) hp]
  rw [hfun] at hLHS
  have hRm_prod := nondeg_mvfderiv_Rm_alongMap gN (fl.hx_sm p) (fl.contMDiff_xdot p)
    (fl.contMDiffAt_dx_timeField (fl.contMDiffAt_WInvField hp (hY p.1)))
    (fl.hν_sm p) (fl.contMDiff_xdot p) (Z, (0 : ℝ))
  have hRm_sm := nondeg_contMDiffAt_Rm_alongMap gN (fl.hx_sm p) (fl.contMDiff_xdot p)
    (fl.contMDiffAt_dx_timeField (fl.contMDiffAt_WInvField hp (hY p.1)))
    (fl.hν_sm p) (fl.contMDiff_xdot p)
  rw [mvfderiv_prod_liftField I (hRm_sm.mdifferentiableAt (by simp)) Z] at hRm_prod
  have hneg_d : mvfderiv I (fun y => -nondegRm gN (fl.x (y, p.2)) (fl.xdot (y, p.2))
        (fl.dx (y, p.2) (fl.WInvField Y (y, p.2))) (fl.ν (y, p.2)) (fl.xdot (y, p.2))) p.1 Z =
      -mvfderiv I (fun y => nondegRm gN (fl.x (y, p.2)) (fl.xdot (y, p.2))
        (fl.dx (y, p.2) (fl.WInvField Y (y, p.2))) (fl.ν (y, p.2)) (fl.xdot (y, p.2))) p.1 Z := by
    have h1 := mvfderiv_fun_neg (I := I) (x := p.1)
      (g := fun y => nondegRm gN (fl.x (y, p.2)) (fl.xdot (y, p.2))
        (fl.dx (y, p.2) (fl.WInvField Y (y, p.2))) (fl.ν (y, p.2)) (fl.xdot (y, p.2)))
    exact congrArg (fun L => L Z) h1
  rw [hneg_d, hRm_prod] at hLHS
  change -(_ + _ + _ + _ + _) = _ at hLHS
  -- Simplify each of the 5 ambient derivatives in `hLHS`!
  have hD1 : fl.Dx fl.xdot p Z = -fl.dx p (fl.A p Z) := fl.ambient_deriv_xdot hp Z
  have hD2 : fl.Dx (fun q => fl.dx q (fl.WInvField Y q)) p Z =
      fl.dx p (fl.cov p.2 hp (fun y => fl.WInvField Y (y, p.2)) p.1 Z) -
        (fl.σ * fl.h p Z wInv) • fl.ν p := by
    have h := fl.gauss_formula_timeField hp (fl.contMDiffAt_WInvField hp (hY p.1)) Z
    rwa [fl.WInvField_eq hp] at h
  have hD3 : fl.Dx fl.ν p Z = fl.dx p (fl.W p Z) := fl.weingarten_formula hp Z
  -- Rewrite the 2nd & 5th curvature terms via Bianchi and skew-symmetry!
  have hRm2 : nondegRm gN (fl.x p) (-fl.dx p (fl.A p Z)) (fl.dx p wInv) (fl.ν p) (fl.xdot p) =
      fl.Lambda p (fl.A p Z) wInv - fl.Lambda p wInv (fl.A p Z) := by
    have h1 : nondegRm gN (fl.x p) (-fl.dx p (fl.A p Z)) (fl.dx p wInv) (fl.ν p) (fl.xdot p) =
        -nondegRm gN (fl.x p) (fl.dx p (fl.A p Z)) (fl.dx p wInv) (fl.ν p) (fl.xdot p) := by
      unfold nondegRm; simp [map_neg]
    rw [h1, nondegRm_skew_last gN (fl.x p) (fl.dx p (fl.A p Z)) (fl.dx p wInv) (fl.ν p) (fl.xdot p),
      neg_neg, nondegRm_pair_symm gN (fl.x p)]
    have hb := nondegRm_firstBianchi gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.dx p (fl.A p Z)) (fl.dx p wInv)
    have hp1 := nondegRm_pair_symm gN (fl.x p) (fl.ν p) (fl.dx p (fl.A p Z)) (fl.xdot p) (fl.dx p wInv)
    have hs1 := nondegRm_skew_first gN (fl.x p) (fl.dx p (fl.A p Z)) (fl.xdot p) (fl.ν p) (fl.dx p wInv)
    unfold Lambda; linarith
  have hRm4 : nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p wInv) (fl.dx p (fl.W p Z)) (fl.xdot p) =
      -nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p wInv) (fl.xdot p) (fl.dx p (fl.W p Z)) :=
    nondegRm_skew_last gN (fl.x p) _ _ _ _
  have hRm5 : nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p wInv) (fl.ν p) (-fl.dx p (fl.A p Z)) =
      -fl.Lambda p wInv (fl.A p Z) := by
    unfold Lambda nondegRm; simp [map_neg]
  -- Now expand `cov (WInvField Y) p.1 Z` using `h_cov_WInv` in the `g_t`-orthonormal basis `e`!
  have hcov_WInv_eq : fl.cov p.2 hp (fun y => fl.WInvField Y (y, p.2)) p.1 Z =
      fl.WInv hp (fl.cov p.2 hp Y p.1 Z) -
        ∑ k : Fin n, fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) • fl.WInv hp (e k) -
        fl.WInv hp (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p)
          (fl.ν p) (fl.dx p wInv) (fl.dx p Z))) := by
    -- Check equality by pairing both sides against `h(·, e_j)` for all `j` (since `h` is nondegenerate)!
    apply fl.gTilde_eq_of_eq_all hp
    intro u
    -- Expand `u = ∑ j, g(u, e j) • e j`!
    have hu_exp : u = ∑ j : Fin n, fl.gMetric p.2 hp p.1 u (e j) • e j := by
      have h1 : u = ∑ j : Fin n, e.repr u j • e j := (e.sum_repr u).symm
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      conv_rhs => rw [h1]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n, fl.gMetric p.2 hp p.1 (e.repr u i • e i) (e j) =
          if i = j then e.repr u i else 0 := fun i => by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth i j]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hgt_pair : ∀ a b, fl.gTilde p a b = (fl.f p.1 p.2)⁻¹ * fl.h p a b := fun _ _ => rfl
    rw [hgt_pair, hgt_pair]; congr 1
    -- Suffices to show `h(LHS, e j) = h(RHS, e j)` for every `j`!
    have hpair_j : ∀ j : Fin n,
        fl.h p (fl.cov p.2 hp (fun y => fl.WInvField Y (y, p.2)) p.1 Z) (e j) =
          fl.h p (fl.WInv hp (fl.cov p.2 hp Y p.1 Z) -
            ∑ k : Fin n, fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) • fl.WInv hp (e k) -
            fl.WInv hp (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p)
              (fl.ν p) (fl.dx p wInv) (fl.dx p Z)))) (e j) := by
      intro j
      have hcw := fl.h_cov_WInv hp hY hZ (hE_sm j)
      rw [hE_val j] at hcw
      rw [hcw]
      -- Expand `h(a - b - c, e j)` using linearity of `h` in the first slot (via `gTildeMetric`)!
      have hh_sub : ∀ a b, fl.h p (a - b) (e j) = fl.h p a (e j) - fl.h p b (e j) := fun a b => by
        rw [← fl.g_W_eq_h hp, ← fl.g_W_eq_h hp, ← fl.g_W_eq_h hp,
          show fl.W p (a - b) = fl.W p a - fl.W p b by
            rw [sub_eq_add_neg, fl.W_add, ← neg_one_smul ℝ, fl.W_smul, neg_one_smul, sub_eq_add_neg],
          map_sub, FunLike.coe_sub, Pi.sub_apply]
      have hh_sum : ∀ (c : Fin n → ℝ) (v : Fin n → TangentSpace I p.1),
          fl.h p (∑ k, c k • v k) (e j) = ∑ k, c k * fl.h p (v k) (e j) := fun c v => by
        rw [fl.h_symm hp, show fl.h p (e j) (∑ k, c k • v k) = ∑ k, c k * fl.h p (e j) (v k) by
          unfold h; rw [fl.dx_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [fl.dx_smul, map_smul, smul_eq_mul]]
        refine Finset.sum_congr rfl fun k _ => by rw [fl.h_symm hp]
      rw [hh_sub, hh_sub, hh_sum, fl.h_WInv hp, fl.h_WInv hp, fl.g_tanProj_eq hp]
      have hsum_k : ∑ k : Fin n, fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) *
          fl.h p (fl.WInv hp (e k)) (e j) =
          fl.covDerivH hp (e j) X_Z (fun y => fl.WInvField Y (y, p.2)) := by
        have hterm : ∀ k : Fin n,
            fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) * fl.h p (fl.WInv hp (e k)) (e j) =
            if k = j then fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) else 0 := fun k => by
          rw [fl.h_WInv hp, horth k j]; split_ifs <;> ring
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_k]
      rfl
    conv_lhs => rw [hu_exp]
    conv_rhs => rw [hu_exp]
    unfold h
    rw [fl.dx_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fl.dx_smul, map_smul, smul_eq_mul, map_smul, smul_eq_mul]
    congr 1; exact hpair_j j
  -- Substitute `hD1, hD2, hD3, hcov_WInv_eq` into `hLHS` and cancel `g(invFLambdaTildeSharpV, ∇_Z Y)`!
  have hcancel : fl.gMetric p.2 hp p.1 (fl.invFLambdaTildeSharpV p) (fl.cov p.2 hp Y p.1 Z) =
      -nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (fl.cov p.2 hp Y p.1 Z))) (fl.ν p) (fl.xdot p) :=
    fl.g_invFLambdaTildeSharpV_eq hp (fl.cov p.2 hp Y p.1 Z)
  have hRm3 : nondegRm gN (fl.x p) (fl.xdot p)
        (fl.dx p (fl.cov p.2 hp (fun y => fl.WInvField Y (y, p.2)) p.1 Z) - (fl.σ * fl.h p Z wInv) • fl.ν p)
        (fl.ν p) (fl.xdot p) =
      nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (fl.cov p.2 hp Y p.1 Z))) (fl.ν p) (fl.xdot p) -
      ∑ k : Fin n, fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p) -
      nondegRm gN (fl.x p) (fl.xdot p)
        (fl.dx p (fl.WInv hp (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p)
          (fl.ν p) (fl.dx p wInv) (fl.dx p Z))))) (fl.ν p) (fl.xdot p) -
      fl.σ * fl.h p Z wInv * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) := by
    rw [hcov_WInv_eq, fl.dx_sub, fl.dx_sub, fl.dx_sum]
    have hdx_sm : ∑ k : Fin n, fl.dx p (fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) • fl.WInv hp (e k)) =
        ∑ k : Fin n, fl.covDerivH hp (e k) X_Z (fun y => fl.WInvField Y (y, p.2)) • fl.dx p (fl.WInv hp (e k)) :=
      Finset.sum_congr rfl fun k _ => fl.dx_smul p _ _
    rw [hdx_sm]
    unfold nondegRm
    simp only [map_sub, map_sum, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, LinearMap.sub_apply, LinearMap.coe_sum,
      LinearMap.smul_apply, smul_eq_mul]
  change -(nondegDRm gN (fl.x p) (fl.dx p Z) (fl.xdot p) (fl.dx p (fl.WInvField Y p)) (fl.ν p) (fl.xdot p) +
    nondegRm gN (fl.x p) (fl.Dx fl.xdot p Z) (fl.dx p (fl.WInvField Y p)) (fl.ν p) (fl.xdot p) +
    nondegRm gN (fl.x p) (fl.xdot p) (fl.Dx (fun q => fl.dx q (fl.WInvField Y q)) p Z) (fl.ν p) (fl.xdot p) +
    nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInvField Y p)) (fl.Dx fl.ν p Z) (fl.xdot p) +
    nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInvField Y p)) (fl.ν p) (fl.Dx fl.xdot p Z)) =
    fl.gMetric p.2 hp p.1 (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 Z) w +
      fl.gMetric p.2 hp p.1 (fl.invFLambdaTildeSharpV p) (fl.cov p.2 hp Y p.1 Z) at hLHS
  rw [fl.WInvField_eq hp, hD1, hD2, hD3, hRm2, hRm3, hRm4, hRm5, hcancel] at hLHS
  linarith

omit [BoundarylessManifold I M] in
/-- **Lemma 3.6** (Bryan–Ivaki–Scheuer, p. 23):
in a `g_t`-orthonormal eigenbasis `(e, κ)` of `W(p)` and for ANY diagonal weights `w_i : Fin n → ℝ`:
`f⁻¹ ∑_i w_i g(W (A (A (e_i))), e_i) = f⁻¹ ∑_i w_i Λ(e_i, A e_i) - f⁻¹ ∑_i w_i Λ(A e_i, e_i) + f⁻¹ ∑_i w_i h(A e_i, A e_i)`. -/
theorem lemma_3_6 {n : ℕ} {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1))
    (wt : Fin n → ℝ) :
    (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n, wt i * fl.gMetric p.2 hp p.1 (fl.W p (fl.A p (fl.A p (e i)))) (e i) =
      (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n, wt i * fl.Lambda p (e i) (fl.A p (e i)) -
        (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n, wt i * fl.Lambda p (fl.A p (e i)) (e i) +
        (fl.f p.1 p.2)⁻¹ * ∑ i : Fin n, wt i * fl.h p (fl.A p (e i)) (fl.A p (e i)) := by
  have hterm : ∀ i : Fin n,
      fl.gMetric p.2 hp p.1 (fl.W p (fl.A p (fl.A p (e i)))) (e i) =
        fl.Lambda p (e i) (fl.A p (e i)) - fl.Lambda p (fl.A p (e i)) (e i) +
          fl.h p (fl.A p (e i)) (fl.A p (e i)) := by
    intro i
    rw [fl.g_W_eq_h hp, fl.h_symm hp]
    have h31 := (fl.lemma_3_1 hp (e i) (fl.A p (e i))).2
    unfold B gTilde at h31
    have hfne := fl.hf_ne p.1 p.2 hp
    have hmul := congrArg (fun r => fl.f p.1 p.2 * r) h31
    field_simp [hfne] at hmul
    linarith
  simp_rw [hterm]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end NormalStaticFlow

end FlowOperatorsAndSpectrum

/-! ## 3. `CurvatureSpeedFlow` (Assumption 2.13) & Master Evolution Equation (Lemma 3.7 / Eq. (3.12)) -/

section MasterEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- The speed in Assumption 2.13. In normal-static labels ψ is independent
of t. The weight φ need only be smooth at the values attained by s. -/
structure SpeedData (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) (n : ℕ)
    extends NormalStaticFlow I M gN where
  hn : Module.finrank ℝ E = n
  F : OperatorCurvatureFn n (posCone n)
  hF_pos : ∀ κ ∈ posCone n, 0 < F.Φ κ
  hF_mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)
  hF_hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ
  p_exp : ℝ
  hp_ne : p_exp ≠ 0
  φ : ℝ → ℝ
  s_fn : M × ℝ → ℝ
  hφ_sm : ∀ q : M × ℝ, q.2 ∈ Set.Ioo 0 T → ContDiffAt ℝ ∞ φ (s_fn q)
  hs_sm : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ s_fn
  hφ_pos : ∀ p : M × ℝ, p.2 ∈ Set.Ioo 0 T → 0 < φ (s_fn p)
  ψ : M → ℝ
  hψ_sm : ContMDiff I 𝓘(ℝ) ∞ ψ
  hψ_pos : ∀ y : M, 0 < ψ y
  /-- Assumption 2.13 speed representation `f(y, t) = sgn(p) * φ(s(y, t)) * ψ(y) * F(W(y, t))^p`,
  evaluated in the canonical model basis `Module.finBasisOfFinrankEq ℝ E hn` (and hence by
  conjugation invariance in EVERY basis of `T_y M`!). -/
  hf_eq : ∀ (y : M) (t : ℝ), t ∈ Set.Ioo 0 T →
    let β₀ : Module.Basis (Fin n) ℝ (TangentSpace I y) := Module.finBasisOfFinrankEq ℝ E hn
    let W_lin : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
      { toFun := toNormalStaticFlow.W (y, t)
        map_add' := toNormalStaticFlow.W_add (y, t)
        map_smul' := toNormalStaticFlow.W_smul (y, t) }
    toNormalStaticFlow.f y t =
      realSgn p_exp * (φ (s_fn (y, t)) * ψ y) * (F.val (LinearMap.toMatrix β₀ β₀ W_lin)) ^ p_exp

/-- The additional condition used to obtain (3.12) in the form printed in
Lemma 3.7. It holds in flat space and whenever the spatial weight is constant. -/
structure CurvatureSpeedFlow (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) (n : ℕ)
    extends SpeedData I M gN n where
  hRm_grad_weight : ∀ (p : M × ℝ) (hp : p.2 ∈ Set.Ioo 0 T),
    nondegRm gN (toNormalStaticFlow.x p) (toNormalStaticFlow.xdot p)
      (toNormalStaticFlow.dx p (toNormalStaticFlow.WInv hp
        (toNormalStaticFlow.gSharp hp (mvfderiv I (fun y => φ (s_fn (y, p.2)) * ψ y) p.1))))
      (toNormalStaticFlow.ν p) (toNormalStaticFlow.xdot p) = 0

namespace SpeedData

/-- Smoothness of a matrix-valued curve `ℝ → Matrix (Fin n) (Fin n) ℝ` (under the operator norm!)
from entrywise smoothness. -/
private lemma contDiffAt_matrix_of_entries {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun s => f s i j) t) : ContDiffAt ℝ ∞ f t := by
  have hsum : f = fun s => ∑ i : Fin n, ∑ j : Fin n, f s i j • Matrix.single i j (1 : ℝ) := by
    funext s; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki; exact Finset.sum_eq_zero fun l _ => by simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (h i j).smul contDiffAt_const

/-- Differentiability of a matrix-valued curve `ℝ → Matrix (Fin n) (Fin n) ℝ` from entrywise
differentiability. -/
private lemma differentiableAt_matrix_of_entries {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun s => f s i j) t) : DifferentiableAt ℝ f t := by
  have hsum : f = fun s => ∑ i : Fin n, ∑ j : Fin n, f s i j • Matrix.single i j (1 : ℝ) := by
    funext s; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki; exact Finset.sum_eq_zero fun l _ => by simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (h i j).smul (differentiableAt_const _)

/-- Entry `(i, j)` of the derivative of a matrix-valued curve equals the derivative of entry `(i, j)`. -/
private lemma deriv_matrix_apply {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i j : Fin n) :
    deriv f t i j = deriv (fun s => f s i j) t := by
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun A => A i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact (ev.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm

/-- Entrywise evaluation of a finite sum in `Finsupp`. -/
private lemma finsupp_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℝ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (FunLike.evalAddMonoidHom (α →₀ ℝ) a) f s

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {n : ℕ}
  (fl : SpeedData I M gN n)

/-- The curvature contraction from the derivative of the weight c = φ(s)ψ.
The vector in its second slot is the spatial pushforward of gradₕ c. -/
def weightCurvature {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T) : ℝ :=
  nondegRm gN (fl.x p) (fl.xdot p)
    (fl.dx p (fl.WInv hp
      (fl.gSharp hp (mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1))))
    (fl.ν p) (fl.xdot p)

/-- Matrix of `W(y, t)` with respect to any basis `b` of `T_y M`. -/
def WMat (y : M) (t : ℝ) (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix b b
    { toFun := fl.W (y, t)
      map_add' := fl.W_add (y, t)
      map_smul' := fl.W_smul (y, t) }

/-- Matrix of `A(y, t)` with respect to any basis `b` of `T_y M`. -/
def AMat (y : M) (t : ℝ) (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix b b
    { toFun := fl.A (y, t)
      map_add' := fl.A_add (y, t)
      map_smul' := fl.A_smul (y, t) }

/-- Matrix of `Λ^♯(y, t)` with respect to any basis `b` of `T_y M`. -/
def LambdaMat {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => b.repr (fl.LambdaSharp (p := (y, t)) ht (b j)) i

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- By conjugation invariance of `F.val`, the speed formula `hf_eq` holds in **EVERY** basis `b`
of `T_y M`! -/
theorem hf_eq_basis {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    fl.f y t = realSgn fl.p_exp * (fl.φ (fl.s_fn (y, t)) * fl.ψ y) *
      (fl.F.val (fl.WMat y t b)) ^ fl.p_exp := by
  let β₀ : Module.Basis (Fin n) ℝ (TangentSpace I y) := Module.finBasisOfFinrankEq ℝ E fl.hn
  let W_lin : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
    { toFun := fl.W (y, t)
      map_add' := fl.W_add (y, t)
      map_smul' := fl.W_smul (y, t) }
  have hconj : LinearMap.toMatrix β₀ β₀ W_lin =
      β₀.toMatrix b * LinearMap.toMatrix b b W_lin * b.toMatrix β₀ := by
    calc LinearMap.toMatrix β₀ β₀ W_lin
        = LinearMap.toMatrix β₀ β₀ (LinearMap.id.comp (W_lin.comp LinearMap.id)) := by simp
      _ = LinearMap.toMatrix b β₀ LinearMap.id *
            LinearMap.toMatrix β₀ b (W_lin.comp LinearMap.id) := LinearMap.toMatrix_comp β₀ b β₀ _ _
      _ = LinearMap.toMatrix b β₀ LinearMap.id *
            (LinearMap.toMatrix b b W_lin * LinearMap.toMatrix β₀ b LinearMap.id) := by
          rw [LinearMap.toMatrix_comp β₀ b b W_lin LinearMap.id]
      _ = β₀.toMatrix b * LinearMap.toMatrix b b W_lin * b.toMatrix β₀ := by
          rw [LinearMap.toMatrix_id_eq_basis_toMatrix, LinearMap.toMatrix_id_eq_basis_toMatrix,
            Matrix.mul_assoc]
  have h1 : b.toMatrix β₀ * β₀.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b β₀
  have h2 : β₀.toMatrix b * b.toMatrix β₀ = 1 := Module.Basis.toMatrix_mul_toMatrix_flip β₀ b
  rw [fl.hf_eq y t ht]
  congr 2
  change fl.F.val (LinearMap.toMatrix β₀ β₀ W_lin) = fl.F.val (LinearMap.toMatrix b b W_lin)
  rw [hconj]
  exact fl.F.val_conj (β₀.toMatrix b) (b.toMatrix β₀) (LinearMap.toMatrix b b W_lin) h1 h2

omit [BoundarylessManifold I M] in
/-- Smoothness of `s ↦ WMat y s b` at `t` for a fixed basis `b` of `T_y M`. -/
lemma contDiffAt_WMat_time {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) :
    ContDiffAt ℝ ∞ (fun s : ℝ => fl.WMat p.1 s b) p.2 := by
  refine contDiffAt_matrix_of_entries fun i j => ?_
  obtain ⟨E_j, hE_sm, hE_val⟩ := exists_contMDiff_section_eq I E ∞ (b j)
  have hW_cd := contDiffAt_timeFiber I (fl.contMDiffAt_W hp (hE_sm p.1))
  have hfun : (fun s : ℝ => fl.WMat p.1 s b i j) =
      fun s : ℝ => (b.coord i).toContinuousLinearMap (fl.W (p.1, s) (E_j p.1)) := by
    funext s
    simp only [WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, hE_val]
    rfl
  rw [hfun]
  let L : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp p.2 hW_cd

omit [BoundarylessManifold I M] in
/-- Entrywise time derivative of `s ↦ WMat p.1 s b` at `p.2` equals `A_mat * W_mat + Lambda_mat`
(from Lemma 3.2 Eq. (3.6))! -/
theorem hasDerivAt_WMat_time {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) :
    HasDerivAt (fun s : ℝ => fl.WMat p.1 s b)
      (fl.AMat p.1 p.2 b * fl.WMat p.1 p.2 b + fl.LambdaMat hp b) p.2 := by
  have hcd := fl.contDiffAt_WMat_time hp b
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => fl.WMat p.1 s b) p.2 := hcd.differentiableAt (by simp)
  convert hdiff.hasDerivAt using 1
  ext i j
  rw [deriv_matrix_apply hdiff i j]
  obtain ⟨E_j, hE_sm, hE_val⟩ := exists_contMDiff_section_eq I E ∞ (b j)
  have hW_diff := differentiableAt_timeFiber I (fl.contMDiffAt_W hp (hE_sm p.1))
  let L : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hcoord : (fun s : ℝ => fl.WMat p.1 s b i j) = fun s : ℝ => L (fl.W (p.1, s) (E_j p.1)) := by
    funext s
    simp only [WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, hE_val]
    rfl
  rw [hcoord]
  have hLd : deriv (fun s : ℝ => L (fl.W (p.1, s) (E_j p.1))) p.2 =
      L (deriv (fun s : ℝ => (fl.W (p.1, s) (E_j p.1) : E)) p.2) :=
    (L.hasFDerivAt.comp_hasDerivAt p.2 hW_diff.hasDerivAt).deriv
  rw [hLd]
  change (fl.AMat p.1 p.2 b * fl.WMat p.1 p.2 b + fl.LambdaMat hp b) i j =
    b.repr (deriv (fun s : ℝ => (fl.W (p.1, s) (E_j p.1) : E)) p.2 : TangentSpace I p.1) i
  rw [hE_val, fl.lemma_3_2_eq_3_6 hp (b j), map_add, add_apply]
  simp only [Matrix.add_apply, LambdaMat]
  congr 1
  -- Show `(AMat * WMat) i j = b.repr (A (W (b j))) i`!
  symm
  have hW_exp : fl.W p (b j) = ∑ k : Fin n, fl.WMat p.1 p.2 b k j • b k := by
    simpa only [WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      (b.sum_repr (fl.W p (b j))).symm
  conv_lhs => rw [hW_exp, fl.A_sum]
  rw [map_sum, finsupp_sum_apply]
  simp only [Matrix.mul_apply, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fl.A_smul, map_smul, smul_apply, smul_eq_mul, mul_comm]

/-- Spatial derivative identity for `F(W)` (used in Footnote 8 of Lemma 3.7):
in a `g_t`-orthonormal eigenbasis `(e, κ)` of `W(p)` with smooth extensions `E_i` (`E_i p.1 = e i`),
`mvfderiv I (fun y => F.val (WMat_slice y)) p.1 U = ∑ i, ∂_i Φ(κ) * (∇_U h)(E_i, E_i)`,
and hence `∑ i, f'_i * (∇_U h)(E_i, E_i) = U(f) - (f / (φ(s) ψ)) * U(φ(s) ψ)`! -/
theorem sum_fDeriv_covDerivH_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i)
    (E_i : Fin n → ∀ y : M, TangentSpace I y)
    (hE_sm : ∀ i, CMDiff ∞ (T% (E_i i))) (hE_val : ∀ i, E_i i p.1 = e i)
    (U : TangentSpace I p.1) :
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    ∑ i : Fin n, f' i * fl.covDerivH hp U (E_i i) (E_i i) =
      mvfderiv I (fun y => fl.f y p.2) p.1 U -
        (fl.f p.1 p.2 / c) * mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 U := by
  intro c f'
  by_cases hn0 : n = 0
  · subst hn0
    have hU0 : U = 0 := by
      have hsub := (Module.finrank_zero_iff (R := ℝ) (M := TangentSpace I p.1)).mp fl.hn
      exact Subsingleton.elim U 0
    simp [hU0]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    have hfun : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
        fun A => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, A (σ k) k := by
      funext A; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    have hentry : ∀ (i j : Fin n), Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) := fun i j =>
      (({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap).continuous
    have hsum : ∀ (S : Finset (Equiv.Perm (Fin n))),
        Continuous (fun A : Matrix (Fin n) (Fin n) ℝ =>
          ∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, A (σ k) k) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert σ S hσ ih =>
        have hprod : ∀ (T : Finset (Fin n)),
            Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => ∏ k ∈ T, A (σ k) k) := by
          intro T; induction T using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert k T hk ihT =>
            have h1 : (fun A : Matrix (Fin n) (Fin n) ℝ => ∏ m ∈ insert k T, A (σ m) m) =
                fun A => A (σ k) k * ∏ m ∈ T, A (σ m) m := funext fun A => Finset.prod_insert hk
            rw [h1]; exact (hentry (σ k) k).mul ihT
        have h2 : (fun A : Matrix (Fin n) (Fin n) ℝ =>
            ∑ τ ∈ insert σ S, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, A (τ k) k) =
            fun A => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ k : Fin n, A (σ k) k) +
              ∑ τ ∈ S, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin n, A (τ k) k :=
          funext fun A => Finset.sum_insert hσ
        rw [h2]; exact (continuous_const.mul (hprod Finset.univ)).add ih
    exact hsum Finset.univ
  -- Local frame `E_i y` forms a basis of `T_y M` near `p.1` since `E_i p.1 = e i` is a basis!
  let tr := trivializationAt E (TangentSpace I) p.1
  have htr : p.1 ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  let β := Module.finBasisOfFinrankEq ℝ E fl.hn
  -- Coordinate matrix `P(y)` of `E_i y` in the trivialization `tr` (invertible near `p.1`!)
  let P : M → Matrix (Fin n) (Fin n) ℝ := fun y a j =>
    β.repr (tr.continuousLinearMapAt ℝ y (E_i j y)) a
  have hP_sm : ∀ a j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => P y a j) p.1 := fun a j =>
    ((β.coord a).toContinuousLinearMap.contMDiff.contMDiffAt).comp p.1
      (contMDiffAt_sectionCoord id (E_i j) (hE_sm j p.1) htr)
  have hP_det_ne : (P p.1).det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum0 : ∑ j : Fin n, v j • e j = 0 := by
      apply (tr.linearEquivAt (R := ℝ) p.1 htr).injective
      rw [map_zero, map_sum]
      apply β.repr.injective
      rw [map_zero, map_sum]
      ext a
      rw [finsupp_sum_apply, FunLike.coe_zero, Pi.zero_apply]
      have hrow := congrFun hPv a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, P, hE_val] at hrow
      rw [← hrow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, mul_comm,
        tr.linearEquivAt_apply (R := ℝ) p.1 htr, ← tr.continuousLinearMapAt_apply_of_mem ℝ htr]
    apply hv_ne
    ext j
    have := congrArg (fun x => e.repr x j) hsum0
    rw [map_zero, map_sum, finsupp_sum_apply, FunLike.coe_zero, Pi.zero_apply] at this
    simp only [map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
    exact this
  -- Smooth matrix `M_W(y)` representing `W(y, p.2)` in the local frame `E_i y` near `p.1`!
  -- Specifically, `G(y) i j = g_t(E_i y, E_j y)` and `H(y) i j = h(E_i y, E_j y)`, so `M_W(y) = G(y)⁻¹ * H(y)`!
  let G : M → Matrix (Fin n) (Fin n) ℝ := fun y i j => fl.gMetric p.2 hp y (E_i i y) (E_i j y)
  let H : M → Matrix (Fin n) (Fin n) ℝ := fun y i j => fl.h (y, p.2) (E_i i y) (E_i j y)
  have hG_sm : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => G y i j) p.1 := fun i j =>
    (nondeg_contMDiff_apply (fl.gMetric p.2 hp) (hE_sm i) (hE_sm j)) p.1
  have hH_sm : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => H y i j) p.1 := fun i j =>
    (nondeg_contMDiffAt_alongMap gN (fl.hx_sm p)
      (fl.contMDiffAt_Dx_lift (fl.hν_sm p) (hE_sm i p.1))
      ((fl.contMDiff_dx_lift (hE_sm j)) p)).comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hG_p : G p.1 = 1 := by
    ext i j; simp only [G, hE_val, horth, Matrix.one_apply]
  have hH_p : H p.1 = Matrix.diagonal κ := by
    ext i j
    simp only [H, hE_val, Matrix.diagonal_apply]
    rw [← fl.g_W_eq_h hp, heig i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth i j]
    split_ifs <;> ring
  let W_loc : M → Matrix (Fin n) (Fin n) ℝ := fun y => (G y)⁻¹ * H y
  have hW_loc_p : W_loc p.1 = Matrix.diagonal κ := by simp [W_loc, hG_p, hH_p]
  have hG_cont : ContinuousAt G p.1 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (hG_sm i j).continuousAt
  have hG_det_ev : ∀ᶠ y in 𝓝 p.1, (G y).det ≠ 0 :=
    (isOpen_ne.preimage hdet_cont).mem_nhds
      (by simp [hG_p]) |> hG_cont.preimage_mem_nhds
  -- Smoothness of `y ↦ W_loc y` at `p.1`!
  have hW_loc_sm : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => W_loc y i j) p.1 := by
    have hG_inv_sm : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (G y)⁻¹ i j) p.1 := by
      have hdet_sm : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (G y).det) p.1 := by
        have hfun : (fun y => (G y).det) =
            fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, G y (σ k) k := by
          funext y; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hfun]
        refine ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul ?_
        have hprod : ∀ (S : Finset (Fin n)),
            ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∏ k ∈ S, G y (σ k) k) p.1 := by
          intro S; classical
          induction S using Finset.induction_on with
          | empty => simpa using contMDiffAt_const (c := (1 : ℝ))
          | @insert a S ha ih =>
            have hf : (fun y => ∏ k ∈ insert a S, G y (σ k) k) =
                fun y => G y (σ a) a * ∏ k ∈ S, G y (σ k) k := funext fun y => Finset.prod_insert ha
            rw [hf]; exact (hG_sm (σ a) a).mul ih
        exact hprod Finset.univ
      have hinv_det : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (G y).det⁻¹) p.1 :=
        (contDiffAt_inv (𝕜 := ℝ) (by simp [hG_p] : (G p.1).det ≠ 0)).contMDiffAt.comp p.1 hdet_sm
      intro i j
      have hadj : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (G y).adjugate i j) p.1 := by
        have hfun : (fun y => (G y).adjugate i j) =
            fun y => ((G y).updateRow j (Pi.single i (1 : ℝ))).det := funext fun y => Matrix.adjugate_apply _ _ _
        rw [hfun]
        have hfun2 : (fun y => ((G y).updateRow j (Pi.single i (1 : ℝ))).det) =
            fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ k : Fin n, ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ k) k := by
          funext y; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hfun2]
        refine ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul ?_
        have hprod : ∀ (S : Finset (Fin n)),
            ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∏ k ∈ S, ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ k) k) p.1 := by
          intro S; classical
          induction S using Finset.induction_on with
          | empty => simpa using contMDiffAt_const (c := (1 : ℝ))
          | @insert a S ha ih =>
            have hf : (fun y => ∏ k ∈ insert a S, ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ k) k) =
                fun y => ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ a) a *
                  ∏ k ∈ S, ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ k) k :=
              funext fun y => Finset.prod_insert ha
            rw [hf]
            refine ContMDiffAt.mul ?_ ih
            by_cases hσ : σ a = j
            · subst hσ
              have hconst : (fun y : M => ((G y).updateRow (σ a) (Pi.single i (1 : ℝ))) (σ a) a) =
                  fun _ : M => (Pi.single i (1 : ℝ) : Fin n → ℝ) a := funext fun y =>
                congrFun Matrix.updateRow_self a
              change ContMDiffAt I 𝓘(ℝ) ∞
                (fun y : M => ((G y).updateRow (σ a) (Pi.single i (1 : ℝ))) (σ a) a) p.1
              rw [hconst]; exact contMDiffAt_const
            · have hne : (fun y : M => ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ a) a) =
                  fun y : M => G y (σ a) a := funext fun y =>
                congrFun (Matrix.updateRow_ne hσ) a
              change ContMDiffAt I 𝓘(ℝ) ∞
                (fun y : M => ((G y).updateRow j (Pi.single i (1 : ℝ))) (σ a) a) p.1
              rw [hne]; exact hG_sm (σ a) a
        exact hprod Finset.univ
      refine (hinv_det.mul hadj).congr_of_eventuallyEq ?_
      filter_upwards [hG_det_ev] with y hy
      rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    intro i j
    simp only [W_loc, Matrix.mul_apply]
    exact ContMDiffAt.sum fun k _ => (hG_inv_sm i k).mul (hH_sm k j)
  -- Near `p.1`, `F.val (W_loc y) = F.val (WMat y p.2 β)` so `f y p.2 = sgn(p) * φ(s) * ψ * F(W_loc y)^p`!
  have hF_loc_ev : (fun y => fl.f y p.2) =ᶠ[𝓝 p.1]
      fun y => realSgn fl.p_exp * (fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) * (fl.F.val (W_loc y)) ^ fl.p_exp := by
    have hP_cont : ContinuousAt P p.1 := continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun j =>
      (hP_sm a j).continuousAt
    have hP_ev : ∀ᶠ y in 𝓝 p.1, (P y).det ≠ 0 :=
      (isOpen_ne.preimage hdet_cont).mem_nhds
        hP_det_ne |> hP_cont.preimage_mem_nhds
    filter_upwards [hP_ev, hG_det_ev, tr.open_baseSet.mem_nhds htr] with y hPy hGy hyb
    -- At `y`, `{E_i y}` is a basis of `T_y M` because `P y` is invertible!
    have hli : LinearIndependent ℝ (fun j : Fin n => E_i j y) := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      have hcoord := congrArg (fun ξ => β.repr (tr.continuousLinearMapAt ℝ y ξ)) hv
      rw [map_zero, map_zero, map_sum, map_sum] at hcoord
      have hPv : (P y).mulVec v = 0 := by
        ext a
        have ha := congrArg (fun f => f a) hcoord
        rw [finsupp_sum_apply, FunLike.coe_zero, Pi.zero_apply] at ha
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, P]
        rw [← ha]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, mul_comm]
      have hv0 : v = 0 := by
        have h1 := congrArg (fun w => (P y)⁻¹.mulVec w) hPv
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPy),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      intro j; exact congrFun hv0 j
    let by_bas : Module.Basis (Fin n) ℝ (TangentSpace I y) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin]; exact fl.hn.symm)
    have hby_apply : ∀ j, by_bas j = E_i j y := fun j =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) j
    -- Check `G y * WMat y p.2 by_bas = H y`, hence `WMat y p.2 by_bas = W_loc y`!
    have hGW : G y * fl.WMat y p.2 by_bas = H y := by
      ext i j
      rw [Matrix.mul_apply]
      change ∑ k : Fin n, G y i k * fl.WMat y p.2 by_bas k j = H y i j
      simp only [G, H, WMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [fl.h_symm (p := (y, p.2)) hp, ← fl.g_W_eq_h (p := (y, p.2)) hp,
        (fl.gMetric p.2 hp).apply_comm y]
      have hexp : fl.W (y, p.2) (E_i j y) = ∑ k : Fin n, by_bas.repr (fl.W (y, p.2) (by_bas j)) k • E_i k y := by
        have h := (by_bas.sum_repr (fl.W (y, p.2) (E_i j y))).symm
        simpa only [hby_apply] using h
      conv_rhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hW_eq : fl.WMat y p.2 by_bas = W_loc y := by
      simp only [W_loc, ← hGW, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hGy), Matrix.one_mul]
    rw [fl.hf_eq_basis hp by_bas, hW_eq]
  -- Now differentiate `y ↦ realSgn p * (φ(s(y, p.2)) * ψ y) * F.val(W_loc y)^p` along `U` at `p.1`!
  have hF_val_p : fl.F.val (W_loc p.1) = fl.F.Φ κ := by rw [hW_loc_p, fl.F.val_diagonal]
  have hF_pos_p : 0 < fl.F.val (W_loc p.1) := by rw [hF_val_p]; exact fl.hF_pos κ hκ_pos
  have hW_loc_mem : W_loc p.1 ∈ fl.F.Ω := by rw [hW_loc_p]; exact fl.F.diag_mem_Ω hκ_pos
  -- Choose a smooth curve `γ : ℝ → M` with `γ 0 = p.1`, `γ'(0) = U` to evaluate `mvfderiv` via 1D `deriv`!
  obtain ⟨γ, hγ0, hγ_sm, hγ_vel⟩ :=
    TauCeti.Manifold.exists_contMDiff_curveVelocity_eq (I := I) (n := ∞) p.1
      BoundarylessManifold.isInteriorPoint U 0
  have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 0 := (hγ_sm 0).mdifferentiableAt (by simp)
  -- Differentiate `t ↦ W_loc (γ t)` at `0`!
  have hWγ_diff : DifferentiableAt ℝ (fun t : ℝ => W_loc (γ t)) 0 :=
    differentiableAt_matrix_of_entries fun i j =>
      (contMDiffAt_iff_contDiffAt.mp ((hW_loc_sm i j).comp_of_eq (hγ_sm 0) hγ0)).differentiableAt (by simp)
  have hGγ_diff : ∀ i j, DifferentiableAt ℝ (fun t : ℝ => G (γ t) i j) 0 := fun i j =>
    (contMDiffAt_iff_contDiffAt.mp ((hG_sm i j).comp_of_eq (hγ_sm 0) hγ0)).differentiableAt (by simp)
  have hHγ_diff : ∀ i j, DifferentiableAt ℝ (fun t : ℝ => H (γ t) i j) 0 := fun i j =>
    (contMDiffAt_iff_contDiffAt.mp ((hH_sm i j).comp_of_eq (hγ_sm 0) hγ0)).differentiableAt (by simp)
  -- Diagonal derivative identity: `(deriv (W_loc ∘ γ) 0) i i = covDerivH hp U (E_i i) (E_i i)`!
  have hdiag_deriv : ∀ i : Fin n,
      deriv (fun t : ℝ => W_loc (γ t)) 0 i i = fl.covDerivH hp U (E_i i) (E_i i) := by
    intro i
    -- Differentiate `∑ k, G(γ t) i k * W_loc(γ t) k i = H(γ t) i i` at `t = 0`!
    have hev_eq : (fun t : ℝ => ∑ k : Fin n, G (γ t) i k * W_loc (γ t) k i) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => H (γ t) i i := by
      filter_upwards [(hγ_sm 0).continuousAt.preimage_mem_nhds (by rwa [hγ0] : {y | (G y).det ≠ 0} ∈ 𝓝 (γ 0))]
        with t ht
      have hmul : (G (γ t) * W_loc (γ t)) i i = H (γ t) i i := by
        simp only [W_loc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
          Matrix.one_mul]
      simpa only [Matrix.mul_apply] using hmul
    have hWki_diff : ∀ k, DifferentiableAt ℝ (fun t : ℝ => W_loc (γ t) k i) 0 := fun k =>
      (contMDiffAt_iff_contDiffAt.mp ((hW_loc_sm k i).comp_of_eq (hγ_sm 0) hγ0)).differentiableAt (by simp)
    have hd := hev_eq.deriv_eq
    rw [deriv_fun_sum (u := Finset.univ) (A := fun k t => G (γ t) i k * W_loc (γ t) k i)
      fun k _ => (hGγ_diff i k).mul (hWki_diff k)] at hd
    have hsum_eval : ∑ k : Fin n, deriv (fun t => G (γ t) i k * W_loc (γ t) k i) 0 =
        deriv (fun t => G (γ t) i i) 0 * κ i + deriv (fun t => W_loc (γ t) i i) 0 := by
      have hterm : ∀ k : Fin n, deriv (fun t => G (γ t) i k * W_loc (γ t) k i) 0 =
          if k = i then deriv (fun t => G (γ t) i i) 0 * κ i + deriv (fun t => W_loc (γ t) i i) 0 else 0 := by
        intro k
        rw [deriv_fun_mul (hGγ_diff i k) (hWki_diff k), hγ0, hG_p, hW_loc_p]
        simp only [Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Ne.symm hki]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval] at hd
    have hpi_i : deriv (fun t => W_loc (γ t)) 0 i i = deriv (fun t => W_loc (γ t) i i) 0 :=
      deriv_matrix_apply hWγ_diff i i
    -- Express `deriv (G ∘ γ) 0` and `deriv (H ∘ γ) 0` via `mvfderiv` along `U`!
    have hGd : deriv (fun t => G (γ t) i i) 0 = 2 * fl.gMetric p.2 hp p.1 (fl.cov p.2 hp (E_i i) p.1 U) (e i) := by
      have h1 := (TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ) (g := fun y => G y i i)
        (by rw [hγ0]; exact (hG_sm i i).mdifferentiableAt (by simp))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)).deriv
      change deriv (fun t => G (γ t) i i) 0 = mvfderiv I (fun y => G y i i) (γ 0) (curveVelocity I γ 0) at h1
      rw [h1, hγ_vel, hγ0]
      have hcompat := (fl.gMetric p.2 hp).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      have h3 := hcompat.mvfderiv_eq ((hE_sm i).mdifferentiable (by simp) p.1)
        ((hE_sm i).mdifferentiable (by simp) p.1) U
      rw [h3, hE_val i, (fl.gMetric p.2 hp).apply_comm p.1 (e i)]
      unfold NormalStaticFlow.cov; ring
    have hHd : deriv (fun t => H (γ t) i i) 0 = mvfderiv I (fun y => fl.h (y, p.2) (E_i i y) (E_i i y)) p.1 U := by
      have h1 := (TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ) (g := fun y => H y i i)
        (by rw [hγ0]; exact (hH_sm i i).mdifferentiableAt (by simp))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)).deriv
      change deriv (fun t => H (γ t) i i) 0 = mvfderiv I (fun y => H y i i) (γ 0) (curveVelocity I γ 0) at h1
      rw [h1, hγ_vel, hγ0]
    have hκg : fl.gMetric p.2 hp p.1 (fl.cov p.2 hp (E_i i) p.1 U) (e i) * κ i =
        fl.h p (fl.cov p.2 hp (E_i i) p.1 U) (e i) := by
      rw [← fl.g_W_eq_h hp, fl.g_W_symm hp, heig i, map_smul, smul_eq_mul, mul_comm]
    rw [hpi_i]
    unfold NormalStaticFlow.covDerivH
    rw [hE_val i, fl.h_symm hp (e i)]
    linear_combination hd - κ i * hGd - 2 * hκg + hHd
  -- Now evaluate `deriv (f(·, p.2) ∘ γ) 0` on both sides of `hF_loc_ev`!
  have hf_t_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => fl.f y p.2) :=
    fl.hf_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hc_t_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) :=
    fun y => (((fl.hφ_sm (y, p.2) hp).contMDiffAt).comp y
      ((fl.hs_sm (y, p.2)).comp y (contMDiffAt_id.prodMk contMDiffAt_const))).mul (fl.hψ_sm y)
  have h1_d : HasDerivAt (fun t => fl.f (γ t) p.2) (mvfderiv I (fun y => fl.f y p.2) p.1 U) 0 := by
    have h := TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ) (g := fun y => fl.f y p.2)
      (by rw [hγ0]; exact hf_t_sm.mdifferentiable (by simp) p.1)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)
    rw [hγ_vel, hγ0] at h
    exact h
  have hc_d : HasDerivAt (fun t => fl.φ (fl.s_fn (γ t, p.2)) * fl.ψ (γ t))
      (mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 U) 0 := by
    have h := TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ)
      (g := fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y)
      (by rw [hγ0]; exact hc_t_sm.mdifferentiable (by simp) p.1)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)
    rw [hγ_vel, hγ0] at h
    exact h
  have hFγ_d : HasDerivAt (fun t => fl.F.val (W_loc (γ t)))
      (fderiv ℝ fl.F.val (W_loc p.1) (deriv (fun t => W_loc (γ t)) 0)) 0 :=
    ((fl.F.contDiffAt_val hW_loc_mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hWγ_diff.hasDerivAt (by rw [hγ0])
  have hFp_d : HasDerivAt (fun t => (fl.F.val (W_loc (γ t))) ^ fl.p_exp)
      (fl.p_exp * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val (W_loc p.1) (deriv (fun t => W_loc (γ t)) 0)) 0 := by
    have h := hFγ_d.rpow_const (p := fl.p_exp) (Or.inl (by rw [hγ0]; exact ne_of_gt hF_pos_p))
    refine h.congr_deriv ?_
    rw [hγ0, hF_val_p]; ring
  have hrhs_d := (hc_d.const_mul (realSgn fl.p_exp)).fun_mul hFp_d
  have hev_γ : (fun t => fl.f (γ t) p.2) =ᶠ[𝓝 (0 : ℝ)]
      fun t => realSgn fl.p_exp * (fl.φ (fl.s_fn (γ t, p.2)) * fl.ψ (γ t)) * (fl.F.val (W_loc (γ t))) ^ fl.p_exp :=
    hF_loc_ev.comp_tendsto (by rw [← hγ0]; exact (hγ_sm 0).continuousAt)
  have heq_d := hev_γ.deriv_eq
  rw [h1_d.deriv, hrhs_d.deriv, hγ0, hF_val_p] at heq_d
  -- Compute `fderiv ℝ fl.F.val (Matrix.diagonal κ) Y = ∑ i, ∂_i Φ(κ) * Y i i`!
  have hfd_diag : fderiv ℝ fl.F.val (W_loc p.1) (deriv (fun t => W_loc (γ t)) 0) =
      ∑ i : Fin n, fderiv ℝ fl.F.Φ κ (Pi.single i 1) * fl.covDerivH hp U (E_i i) (E_i i) := by
    rw [hW_loc_p, fl.F.fderiv_val_apply (fl.F.diag_mem_Ω hκ_pos),
      fl.F.gradOp_diagonal hκ_pos]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, hdiag_deriv i]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hfd_diag] at heq_d
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hf_val : fl.f p.1 p.2 = realSgn fl.p_exp * c * (fl.F.Φ κ) ^ fl.p_exp := by
    have h := hF_loc_ev.self_of_nhds
    dsimp only at h
    rwa [hF_val_p] at h
  have hsgn_p : realSgn fl.p_exp * fl.p_exp = |fl.p_exp| := realSgn_mul_self_of_ne_zero fl.hp_ne
  have hterm1 : realSgn fl.p_exp * mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 U *
      fl.F.Φ κ ^ fl.p_exp =
      (fl.f p.1 p.2 / c) * mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 U := by
    rw [hf_val]; field_simp [hc_ne]
  have hterm2 : realSgn fl.p_exp * c * (fl.p_exp * fl.F.Φ κ ^ (fl.p_exp - 1) *
      ∑ i : Fin n, fderiv ℝ fl.F.Φ κ (Pi.single i 1) * fl.covDerivH hp U (E_i i) (E_i i)) =
      ∑ i : Fin n, f' i * fl.covDerivH hp U (E_i i) (E_i i) := by
    simp only [f', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc realSgn fl.p_exp * c * (fl.p_exp * fl.F.Φ κ ^ (fl.p_exp - 1) *
            (fderiv ℝ fl.F.Φ κ (Pi.single i 1) * fl.covDerivH hp U (E_i i) (E_i i)))
        = (realSgn fl.p_exp * fl.p_exp) * c * fl.F.Φ κ ^ (fl.p_exp - 1) *
            fderiv ℝ fl.F.Φ κ (Pi.single i 1) * fl.covDerivH hp U (E_i i) (E_i i) := by ring
      _ = |fl.p_exp| * c * fl.F.Φ κ ^ (fl.p_exp - 1) *
            fderiv ℝ fl.F.Φ κ (Pi.single i 1) * fl.covDerivH hp U (E_i i) (E_i i) := by rw [hsgn_p]
  rw [hterm1, hterm2] at heq_d
  linarith

/-- Lemma 3.7 for an arbitrary spatial weight c = φ(s) ψ. In the contraction
in footnote 8 we must use df − (f/c) dc in place of df. The minus sign
in front of the covariant derivative in Lemma 3.3 gives the positive
contribution `weightCurvature / c` on the right of (3.12). -/
theorem lemma_3_7_master_evolution {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
    let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let f'_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal f'
    let sdot : ℝ := deriv (fun r : ℝ => fl.s_fn (p.1, r)) p.2
    let sddot : ℝ := deriv (deriv (fun r : ℝ => fl.s_fn (p.1, r))) p.2
    let lφ' : ℝ := deriv (Real.log ∘ fl.φ) (fl.s_fn p)
    let lφ'' : ℝ := deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p)
    let fval : ℝ := fl.f p.1 p.2
    deriv (fl.u p.1) p.2 -
      ∑ i : Fin n, f' i * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) -
      ∑ i : Fin n, f' i * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) =
      lφ'' * sdot ^ 2 + lφ' * sddot +
      (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
      fval⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
      2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) +
      2 * fval⁻¹ * (f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)).trace +
      fl.σ * (1 - fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
          nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) +
      fl.weightCurvature hp / c := by
  intro W_mat A_mat Λ_mat Wdot_mat c f_op f' f'_mat sdot sddot lφ' lφ'' fval
  have := nondegLCContMDiff gN
  -- Choose smooth global spatial extensions `E_i` of the eigenbasis `e i`!
  have hE_ex : ∀ i : Fin n, ∃ E_i : ∀ y : M, TangentSpace I y,
      CMDiff ∞ (T% E_i) ∧ E_i p.1 = e i := fun i =>
    exists_contMDiff_section_eq I E ∞ (e i)
  choose E_i hE_sm hE_val using hE_ex
  have hW_p : fl.WMat p.1 p.2 e = W_mat := by
    ext i j
    simp only [WMat, W_mat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, heig j,
      map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hW_mem : W_mat ∈ fl.F.Ω := fl.F.diag_mem_Ω hκ_pos
  have hF_pos_p : 0 < fl.F.val W_mat := by rw [fl.F.val_diagonal]; exact fl.hF_pos κ hκ_pos
  have hF_ne_p : fl.F.val W_mat ≠ 0 := ne_of_gt hF_pos_p
  have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
  have hf_ne : fval ≠ 0 := fl.hf_ne p.1 p.2 hp
  have hfval_eq : fval = f_op W_mat := by
    change fl.f p.1 p.2 = _
    rw [fl.hf_eq_basis hp e, hW_p]
  have hpf : fl.p_exp * fval = |fl.p_exp| * c * (fl.F.Φ κ) ^ fl.p_exp := by
    rw [hfval_eq]; simp only [f_op, W_mat, fl.F.val_diagonal]
    calc fl.p_exp * (realSgn fl.p_exp * c * fl.F.Φ κ ^ fl.p_exp)
        = (realSgn fl.p_exp * fl.p_exp) * c * fl.F.Φ κ ^ fl.p_exp := by ring
      _ = |fl.p_exp| * c * fl.F.Φ κ ^ fl.p_exp := by rw [realSgn_mul_self_of_ne_zero fl.hp_ne]
  have hf'_eq : ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      fderiv ℝ f_op W_mat Y = ∑ i : Fin n, f' i * Y i i := fun Y => by
    rw [fl.F.fderiv_speed_apply hW_mem hF_pos_p fl.hp_ne Y,
      fl.F.fderiv_val_apply hW_mem, fl.F.gradOp_diagonal hκ_pos, fl.F.val_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Finset.mul_sum, f']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hF_deriv_ratio : ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      fl.p_exp * (fl.F.val W_mat)⁻¹ * fderiv ℝ fl.F.val W_mat Y =
        fval⁻¹ * fderiv ℝ f_op W_mat Y := fun Y => by
    rw [fl.F.fderiv_speed_apply hW_mem hF_pos_p fl.hp_ne Y, fl.F.val_diagonal]
    have hpow : fl.F.Φ κ ^ (fl.p_exp - 1) = fl.F.Φ κ ^ fl.p_exp * (fl.F.Φ κ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add (fl.hF_pos κ hκ_pos), Real.rpow_neg_one]
    rw [hpow]
    have hFne : fl.F.Φ κ ≠ 0 := ne_of_gt (fl.hF_pos κ hκ_pos)
    have hpf_eq : |fl.p_exp| * c * fl.F.Φ κ ^ fl.p_exp = fl.p_exp * fval := hpf.symm
    calc fl.p_exp * (fl.F.Φ κ)⁻¹ * fderiv ℝ fl.F.val W_mat Y
        = fval⁻¹ * ((fl.p_exp * fval) * (fl.F.Φ κ)⁻¹ * fderiv ℝ fl.F.val W_mat Y) := by
          field_simp [hf_ne, hFne]
      _ = fval⁻¹ * ((|fl.p_exp| * c * fl.F.Φ κ ^ fl.p_exp) * (fl.F.Φ κ)⁻¹ * fderiv ℝ fl.F.val W_mat Y) := by
          rw [hpf]
      _ = fval⁻¹ * (|fl.p_exp| * c * (fl.F.Φ κ ^ fl.p_exp * (fl.F.Φ κ)⁻¹) * fderiv ℝ fl.F.val W_mat Y) := by
          ring
  -- Step 1: Time derivative of `u(p.1, r) = (ln φ)'(s(p.1, r)) ṡ(p.1, r) + p * F'(W(r))(Ẇ(r)) / F(W(r))`!
  let s_t : ℝ → ℝ := fun r => fl.s_fn (p.1, r)
  let W_t : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r => fl.WMat p.1 r e
  have hs_cd : ContDiffAt ℝ ∞ s_t p.2 :=
    contMDiffAt_iff_contDiffAt.mp ((fl.hs_sm p).comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id))
  have hW_cd : ContDiffAt ℝ ∞ W_t p.2 := fl.contDiffAt_WMat_time hp e
  have hφ_pos_ev : ∀ᶠ r in 𝓝 p.2, 0 < fl.φ (s_t r) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hp) fun r hr => fl.hφ_pos (p.1, r) hr
  have hW_mem_ev : ∀ᶠ r in 𝓝 p.2, W_t r ∈ fl.F.Ω :=
    hW_cd.continuousAt.preimage_mem_nhds (by rw [show W_t p.2 = W_mat from hW_p]; exact fl.F.isOpen_Ω.mem_nhds hW_mem)
  have hWt_p : W_t p.2 = W_mat := hW_p
  have hF_pos_ev : ∀ᶠ r in 𝓝 p.2, 0 < fl.F.val (W_t r) :=
    ((fl.F.contDiffAt_val hW_mem).continuousAt.comp_of_eq hW_cd.continuousAt hW_p).eventually
      (isOpen_Ioi.mem_nhds (by change 0 < fl.F.val (W_t p.2); rwa [hWt_p]))
  have hu_ev : fl.u p.1 =ᶠ[𝓝 p.2]
      fun r => deriv (Real.log ∘ fl.φ) (s_t r) * deriv s_t r +
        fl.p_exp * (fl.F.val (W_t r))⁻¹ * fderiv ℝ fl.F.val (W_t r) (deriv W_t r) := by
    have hmem : ∀ᶠ r in 𝓝 p.2, r ∈ Set.Ioo 0 fl.T := isOpen_Ioo.mem_nhds hp
    have hs_ev : ∀ᶠ r in 𝓝 p.2, ContDiffAt ℝ 2 s_t r := (hs_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hW_ev : ∀ᶠ r in 𝓝 p.2, ContDiffAt ℝ 2 W_t r := (hW_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    filter_upwards [hmem, hφ_pos_ev, hW_mem_ev, hF_pos_ev, hs_ev, hW_ev]
      with r hr hφr hWmr hFr hsr hWr
    have hf_ev_r : fl.f p.1 =ᶠ[𝓝 r] fun q =>
        realSgn fl.p_exp * (fl.φ (s_t q) * fl.ψ p.1) * (fl.F.val (W_t q)) ^ fl.p_exp :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun q hq => fl.hf_eq_basis hq e
    have hφ_d : HasDerivAt (fun q => fl.φ (s_t q)) (deriv fl.φ (s_t r) * deriv s_t r) r :=
      (((fl.hφ_sm (p.1, r) hr).differentiableAt (by simp)).hasDerivAt).comp r
        (hsr.differentiableAt (by norm_num)).hasDerivAt
    have hF_d : HasDerivAt (fun q => fl.F.val (W_t q)) (fderiv ℝ fl.F.val (W_t r) (deriv W_t r)) r :=
      ((fl.F.contDiffAt_val hWmr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
        (hWr.differentiableAt (by norm_num)).hasDerivAt
    have hFp_d : HasDerivAt (fun q => (fl.F.val (W_t q)) ^ fl.p_exp)
        (fl.p_exp * (fl.F.val (W_t r)) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.val (W_t r) (deriv W_t r)) r := by
      have h := hF_d.rpow_const (p := fl.p_exp) (Or.inl (ne_of_gt hFr))
      refine h.congr_deriv ?_; ring
    have hf_d := (((hφ_d.mul_const (fl.ψ p.1)).const_mul (realSgn fl.p_exp)).fun_mul hFp_d)
    have hfr_eq : fl.f p.1 r = realSgn fl.p_exp * (fl.φ (s_t r) * fl.ψ p.1) * (fl.F.val (W_t r)) ^ fl.p_exp :=
      fl.hf_eq_basis hr e
    have hlogφ : deriv (Real.log ∘ fl.φ) (s_t r) = deriv fl.φ (s_t r) / fl.φ (s_t r) := by
      have h1 := (Real.hasDerivAt_log (ne_of_gt hφr)).comp (s_t r)
        (((fl.hφ_sm (p.1, r) hr).differentiableAt (by simp)).hasDerivAt)
      rw [h1.deriv]; ring
    have hfr_ne : fl.f p.1 r ≠ 0 := fl.hf_ne p.1 r hr
    have hpow_r : fl.F.val (W_t r) ^ (fl.p_exp - 1) = fl.F.val (W_t r) ^ fl.p_exp * (fl.F.val (W_t r))⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hFr, Real.rpow_neg_one]
    have hFr_ne : fl.F.val (W_t r) ≠ 0 := ne_of_gt hFr
    have hφr_ne : fl.φ (s_t r) ≠ 0 := ne_of_gt hφr
    have hψ_ne : fl.ψ p.1 ≠ 0 := ne_of_gt (fl.hψ_pos p.1)
    have hsgn_ne : realSgn fl.p_exp ≠ 0 := realSgn_ne_zero fl.p_exp
    have hFp_ne : fl.F.val (W_t r) ^ fl.p_exp ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hFr fl.p_exp)
    unfold NormalStaticFlow.u
    rw [hf_ev_r.deriv_eq, hf_d.deriv, hfr_eq, hlogφ, hpow_r]
    field_simp [hFr_ne, hφr_ne, hψ_ne, hsgn_ne, hFp_ne]
  -- Also record `u(p.1, p.2)` explicitly from `hu_ev`:
  have hu_at_p : fl.u p.1 p.2 = lφ' * sdot + fval⁻¹ * fderiv ℝ f_op W_mat Wdot_mat := by
    have h := hu_ev.self_of_nhds
    dsimp only [W_t, s_t] at h
    rw [hW_p, (fl.hasDerivAt_WMat_time hp e).deriv, hW_p] at h
    change fl.u p.1 p.2 = lφ' * sdot + fl.p_exp * (fl.F.val W_mat)⁻¹ * fderiv ℝ fl.F.val W_mat Wdot_mat at h
    rwa [hF_deriv_ratio Wdot_mat] at h
  -- Differentiate `hu_ev` at `p.2`!
  have hlogφ_cd : ContDiffAt ℝ ∞ (Real.log ∘ fl.φ) (s_t p.2) :=
    (Real.contDiffAt_log.mpr (ne_of_gt (fl.hφ_pos p hp))).comp (s_t p.2) (fl.hφ_sm p hp)
  have hlφ'_d : HasDerivAt (fun r => deriv (Real.log ∘ fl.φ) (s_t r)) (lφ'' * sdot) p.2 := by
    have h2 : ContDiffAt ℝ 2 (Real.log ∘ fl.φ) (s_t p.2) := hlogφ_cd.of_le (by simp)
    have h1 : DifferentiableAt ℝ (deriv (Real.log ∘ fl.φ)) (s_t p.2) := by
      have hf1 : DifferentiableAt ℝ (fderiv ℝ (Real.log ∘ fl.φ)) (s_t p.2) :=
        (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact hf1.clm_apply (differentiableAt_const (1 : ℝ))
    exact h1.hasDerivAt.comp p.2 ((hs_cd.differentiableAt (by simp)).hasDerivAt)
  have hsdot_d : HasDerivAt (deriv s_t) sddot p.2 := by
    have h2 : ContDiffAt ℝ 2 s_t p.2 := hs_cd.of_le (by simp)
    have hf1 : DifferentiableAt ℝ (fderiv ℝ s_t) p.2 :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (hf1.clm_apply (differentiableAt_const (1 : ℝ))).hasDerivAt
  have htermA_d : HasDerivAt (fun r => deriv (Real.log ∘ fl.φ) (s_t r) * deriv s_t r)
      (lφ'' * sdot ^ 2 + lφ' * sddot) p.2 := by
    have h := hlφ'_d.fun_mul hsdot_d
    convert h using 1; ring
  have hW_d1 : HasDerivAt W_t Wdot_mat p.2 := by
    have h := fl.hasDerivAt_WMat_time hp e
    rw [hW_p] at h
    exact h
  have hW_d2 : HasDerivAt (deriv W_t) (deriv (deriv W_t) p.2) p.2 := by
    have h2 : ContDiffAt ℝ 2 W_t p.2 := hW_cd.of_le (by simp)
    have hf1 : DifferentiableAt ℝ (fderiv ℝ W_t) p.2 :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (hf1.clm_apply (differentiableAt_const (1 : ℝ))).hasDerivAt
  have hF2 : ContDiffAt ℝ 2 fl.F.val W_mat := (fl.F.contDiffAt_val hW_mem).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ fl.F.val) W_mat :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hFW_d : HasDerivAt (fun r => fl.F.val (W_t r)) (fderiv ℝ fl.F.val W_mat Wdot_mat) p.2 :=
    (hF2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq p.2 hW_d1 hW_p.symm
  have hFinv_d : HasDerivAt (fun r => (fl.F.val (W_t r))⁻¹)
      (-(fl.F.val W_mat)⁻¹ ^ 2 * fderiv ℝ fl.F.val W_mat Wdot_mat) p.2 := by
    have h := hFW_d.inv (by rwa [hWt_p])
    convert h using 1; rw [hWt_p]; field_simp [hF_ne_p]
  have hdF_d : HasDerivAt (fun r => fderiv ℝ fl.F.val (W_t r))
      (fderiv ℝ (fderiv ℝ fl.F.val) W_mat Wdot_mat) p.2 :=
    hF1.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hW_d1 hW_p.symm
  have hdFW_d : HasDerivAt (fun r => fderiv ℝ fl.F.val (W_t r) (deriv W_t r))
      (secondDirDeriv fl.F.val W_mat Wdot_mat + fderiv ℝ fl.F.val W_mat (deriv (deriv W_t) p.2)) p.2 := by
    have h := hdF_d.clm_apply hW_d2
    rw [hWt_p, hW_d1.deriv, ← secondDirDeriv_eq_fderiv2 hF2 Wdot_mat] at h
    exact h
  have htermB_d := (hFinv_d.const_mul fl.p_exp).fun_mul hdFW_d
  have hdtu : deriv (fl.u p.1) p.2 =
      lφ'' * sdot ^ 2 + lφ' * sddot +
        (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
        fval⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
        fval⁻¹ * fderiv ℝ f_op W_mat (deriv (deriv W_t) p.2 - fl.u p.1 p.2 • Wdot_mat) := by
    rw [hu_ev.deriv_eq, (htermA_d.fun_add htermB_d).deriv, hWt_p, hW_d1.deriv]
    rw [fl.F.secondDirDeriv_speed_eq hW_mem hF_pos_p fl.hp_ne hc_pos Wdot_mat,
      map_sub, map_smul, smul_eq_mul, mul_sub, ← hF_deriv_ratio (deriv (deriv W_t) p.2),
      show fval⁻¹ * (fl.u p.1 p.2 * fderiv ℝ f_op W_mat Wdot_mat) =
        fl.u p.1 p.2 * (fval⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) by ring]
    -- Algebra check: compare `p F⁻¹ d²F - p F⁻² (dF)²` with `f⁻¹ (d²f - u df) + (sdot/f) lφ' df`!
    have hfac : fval⁻¹ * (|fl.p_exp| * c * fl.F.val W_mat ^ (fl.p_exp - 1)) = fl.p_exp * (fl.F.val W_mat)⁻¹ := by
      have hpow : fl.F.val W_mat ^ (fl.p_exp - 1) = fl.F.val W_mat ^ fl.p_exp * (fl.F.val W_mat)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hF_pos_p, Real.rpow_neg_one]
      rw [hpow, fl.F.val_diagonal] at *
      have hpf' : |fl.p_exp| * c * fl.F.Φ κ ^ fl.p_exp = fl.p_exp * fval := hpf.symm
      calc fval⁻¹ * (|fl.p_exp| * c * (fl.F.Φ κ ^ fl.p_exp * (fl.F.Φ κ)⁻¹))
          = fval⁻¹ * ((|fl.p_exp| * c * fl.F.Φ κ ^ fl.p_exp) * (fl.F.Φ κ)⁻¹) := by ring
        _ = fval⁻¹ * ((fl.p_exp * fval) * (fl.F.Φ κ)⁻¹) := by rw [hpf']
        _ = fl.p_exp * (fl.F.Φ κ)⁻¹ := by field_simp [hf_ne]
    have hsq : fval⁻¹ * (((fl.p_exp - 1) / (fl.p_exp * f_op W_mat)) * fderiv ℝ f_op W_mat Wdot_mat ^ 2) =
        fl.p_exp * (fl.p_exp - 1) * (fl.F.val W_mat)⁻¹ ^ 2 * fderiv ℝ fl.F.val W_mat Wdot_mat ^ 2 := by
      rw [← hfval_eq]
      have h1 : fderiv ℝ f_op W_mat Wdot_mat = fval * (fl.p_exp * (fl.F.val W_mat)⁻¹ * fderiv ℝ fl.F.val W_mat Wdot_mat) := by
        rw [hF_deriv_ratio Wdot_mat]; field_simp [hf_ne]
      rw [h1]; field_simp [hf_ne, fl.hp_ne, hF_ne_p]
    have hu_sub : fl.u p.1 p.2 * (fl.p_exp * (fl.F.val W_mat)⁻¹ * fderiv ℝ fl.F.val W_mat Wdot_mat) =
        (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
          fl.p_exp ^ 2 * (fl.F.val W_mat)⁻¹ ^ 2 * fderiv ℝ fl.F.val W_mat Wdot_mat ^ 2 := by
      rw [hu_at_p, hF_deriv_ratio Wdot_mat]
      have h1 : fval⁻¹ * fderiv ℝ f_op W_mat Wdot_mat =
          fl.p_exp * (fl.F.val W_mat)⁻¹ * fderiv ℝ fl.F.val W_mat Wdot_mat := (hF_deriv_ratio Wdot_mat).symm
      calc (lφ' * sdot + fval⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) * (fval⁻¹ * fderiv ℝ f_op W_mat Wdot_mat)
          = (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
              (fval⁻¹ * fderiv ℝ f_op W_mat Wdot_mat) ^ 2 := by field_simp [hf_ne]
        _ = (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
              (fl.p_exp * (fl.F.val W_mat)⁻¹ * fderiv ℝ fl.F.val W_mat Wdot_mat) ^ 2 := by rw [h1]
        _ = _ := by ring
    have hsplit : fval⁻¹ * (|fl.p_exp| * c * fl.F.val W_mat ^ (fl.p_exp - 1) * secondDirDeriv fl.F.val W_mat Wdot_mat +
          (fl.p_exp - 1) / (fl.p_exp * f_op W_mat) * fderiv ℝ f_op W_mat Wdot_mat ^ 2) =
        fl.p_exp * (fl.F.val W_mat)⁻¹ * secondDirDeriv fl.F.val W_mat Wdot_mat +
        fl.p_exp * (fl.p_exp - 1) * (fl.F.val W_mat)⁻¹ ^ 2 * fderiv ℝ fl.F.val W_mat Wdot_mat ^ 2 := by
      rw [mul_add, ← mul_assoc, hfac, hsq]
    rw [hsplit, ← hF_deriv_ratio Wdot_mat]
    linarith [hu_sub]
  -- Step 2: Compute `(deriv (deriv W_t) p.2 - u • Wdot_mat) i i` for each `i : Fin n`!
  -- Using `deriv W_t r = AMat p.1 r e * W_t r + LambdaMat hr e` near `p.2`!
  let A_t : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r => fl.AMat p.1 r e
  let Λf_t : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r =>
    fun a b => e.repr ((fl.f p.1 r)⁻¹ • fl.LambdaSharpField (E_i b) (p.1, r)) a
  have hA_cd : ContDiffAt ℝ ∞ A_t p.2 := by
    refine contDiffAt_matrix_of_entries fun i j => ?_
    have hA_fiber := contDiffAt_timeFiber I (fl.contMDiffAt_A hp (hE_sm j p.1))
    let L : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
    have hfun : (fun r => A_t r i j) = fun r => L (fl.A (p.1, r) (E_i j p.1)) := by
      funext r; simp only [A_t, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk,
        hE_val j]; rfl
    rw [hfun]; exact L.contDiff.contDiffAt.comp p.2 hA_fiber
  have hΛf_cd : ContDiffAt ℝ ∞ Λf_t p.2 := by
    refine contDiffAt_matrix_of_entries fun i j => ?_
    have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
      (contDiffAt_inv (𝕜 := ℝ) hf_ne).contMDiffAt.comp p (fl.hf_sm p)
    have hL_fiber := contDiffAt_timeFiber I
      (fl.contMDiffAt_smul_timeField hp hinv (fl.contMDiffAt_LambdaSharpField hp (hE_sm j p.1)))
    let L : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
    exact L.contDiff.contDiffAt.comp p.2 hL_fiber
  have hf_cd : ContDiffAt ℝ ∞ (fl.f p.1) p.2 :=
    contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (g := fun q : M × ℝ => fl.f q.1 q.2) p.2 (fl.hf_sm p)
        ((contMDiffAt_const (c := p.1)).prodMk contMDiffAt_id))
  have hdW_ev : deriv W_t =ᶠ[𝓝 p.2] fun r => A_t r * W_t r + fl.f p.1 r • Λf_t r := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with r hr
    rw [(fl.hasDerivAt_WMat_time (p := (p.1, r)) hr e).deriv]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Λf_t, LambdaMat, fl.LambdaSharpField_eq (q := (p.1, r)) hr, hE_val b,
      map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (fl.hf_ne p.1 r hr), one_mul]
  have hA_d := (hA_cd.differentiableAt (by simp)).hasDerivAt
  have hΛf_d := (hΛf_cd.differentiableAt (by simp)).hasDerivAt
  have hf_d := (hf_cd.differentiableAt (by simp)).hasDerivAt
  have hΛf_p : Λf_t p.2 = fval⁻¹ • Λ_mat := by
    ext a b
    simp only [Λf_t, Λ_mat, Matrix.smul_apply, LambdaMat, fl.LambdaSharpField_eq hp, hE_val b,
      map_smul, smul_apply, smul_eq_mul, fval]
  have hddW_eq : deriv (deriv W_t) p.2 - fl.u p.1 p.2 • Wdot_mat =
      (deriv A_t p.2 + A_mat * A_mat - fl.u p.1 p.2 • A_mat) * W_mat +
        A_mat * Λ_mat + fval • deriv Λf_t p.2 := by
    have hprod1 := hA_d.fun_mul hW_d1
    have hprod2 := hf_d.fun_smul hΛf_d
    rw [hdW_ev.deriv_eq, (hprod1.fun_add hprod2).deriv, hWt_p, hΛf_p]
    have hdtf : deriv (fl.f p.1) p.2 = fl.u p.1 p.2 * fval := by
      change deriv (fl.f p.1) p.2 = deriv (fl.f p.1) p.2 / fval * fval
      field_simp [hf_ne]
    rw [hdtf, smul_smul, show fl.u p.1 p.2 * fval * fval⁻¹ = fl.u p.1 p.2 by field_simp [hf_ne]]
    simp only [Wdot_mat, A_t, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      smul_add, Matrix.mul_assoc]
    abel
  -- Expand `fval⁻¹ * fderiv f_op W_mat (deriv (deriv W_t) p.2 - u • Wdot_mat)` using `hf'_eq`!
  rw [hddW_eq] at hdtu
  rw [hf'_eq ((deriv A_t p.2 + A_mat * A_mat - fl.u p.1 p.2 • A_mat) * W_mat +
    A_mat * Λ_mat + fval • deriv Λf_t p.2)] at hdtu
  -- Now evaluate each diagonal entry `i` using Lemma 3.3, Lemma 3.4, Lemma 3.5, and Lemma 3.6!
  -- Entry `(deriv A_t p.2) i i`:
  have hdA_ii : ∀ i : Fin n, deriv A_t p.2 i i =
      fl.gMetric p.2 hp p.1 (deriv (fun s : ℝ => (fl.A (p.1, s) (e i) : E)) p.2 : TangentSpace I p.1) (e i) := by
    intro i
    rw [deriv_matrix_apply hA_d.differentiableAt i i]
    have hA_fiber := differentiableAt_timeFiber I (fl.contMDiffAt_A hp (hE_sm i p.1))
    let L : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
    have hfun : (fun r => A_t r i i) = fun r => L (fl.A (p.1, r) (E_i i p.1)) := by
      funext r; simp only [A_t, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk,
        hE_val i]; rfl
    rw [hfun]
    have hLd := (L.hasFDerivAt.comp_hasDerivAt p.2 hA_fiber.hasDerivAt).deriv
    rw [show (fun r => L (fl.A (p.1, r) (E_i i p.1))) = (⇑L ∘ fun s => fl.A (p.1, s) (E_i i (p.1, s).1)) from rfl, hLd]
    change e.repr (deriv (fun s : ℝ => (fl.A (p.1, s) (E_i i p.1) : E)) p.2 : TangentSpace I p.1) i = _
    rw [hE_val i]
    have hrepr_g : ∀ u : TangentSpace I p.1, e.repr u i = fl.gMetric p.2 hp p.1 u (e i) := fun u => by
      have hu := (e.sum_repr u).symm
      conv_rhs => rw [hu]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      have ht : ∀ k : Fin n, fl.gMetric p.2 hp p.1 (e.repr u k • e k) (e i) =
          if k = i then e.repr u k else 0 := fun k => by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth k i]; split_ifs <;> ring
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hrepr_g _
  -- Entry `(deriv Λf_t p.2) i i`:
  have hdΛf_ii : ∀ i : Fin n, deriv Λf_t p.2 i i =
      fl.gMetric p.2 hp p.1
        (deriv (fun s : ℝ => (((fl.f p.1 s)⁻¹ • fl.LambdaSharpField (E_i i) (p.1, s)) : E)) p.2 : TangentSpace I p.1)
        (e i) := by
    intro i
    rw [deriv_matrix_apply hΛf_d.differentiableAt i i]
    have hinv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ => (fl.f q.1 q.2)⁻¹) p :=
      (contDiffAt_inv (𝕜 := ℝ) hf_ne).contMDiffAt.comp p (fl.hf_sm p)
    have hL_fiber := differentiableAt_timeFiber I
      (fl.contMDiffAt_smul_timeField hp hinv (fl.contMDiffAt_LambdaSharpField hp (hE_sm i p.1)))
    let L : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
    have hfun : (fun r => Λf_t r i i) =
        fun r => L (((fl.f p.1 r)⁻¹ • fl.LambdaSharpField (E_i i) (p.1, r) : TangentSpace I p.1)) := rfl
    rw [hfun]
    have hLd := (L.hasFDerivAt.comp_hasDerivAt p.2 hL_fiber.hasDerivAt).deriv
    rw [show (fun r => L (((fl.f p.1 r)⁻¹ • fl.LambdaSharpField (E_i i) (p.1, r) : TangentSpace I p.1))) =
      (⇑L ∘ fun s => (fl.f (p.1, s).1 (p.1, s).2)⁻¹ • fl.LambdaSharpField (E_i i) (p.1, s)) from rfl, hLd]
    have hrepr_g : ∀ u : TangentSpace I p.1, e.repr u i = fl.gMetric p.2 hp p.1 u (e i) := fun u => by
      have hu := (e.sum_repr u).symm
      conv_rhs => rw [hu]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      have ht : ∀ k : Fin n, fl.gMetric p.2 hp p.1 (e.repr u k • e k) (e i) =
          if k = i then e.repr u k else 0 := fun k => by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth k i]; split_ifs <;> ring
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hrepr_g _
  -- Helper: `e.repr u i = g_t(u, e i)` for any `u ∈ T_{p.1} M`:
  have hrepr_g : ∀ (i : Fin n) (u : TangentSpace I p.1),
      e.repr u i = fl.gMetric p.2 hp p.1 u (e i) := fun i u => by
    have hu := (e.sum_repr u).symm
    conv_rhs => rw [hu]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    have ht : ∀ k : Fin n, fl.gMetric p.2 hp p.1 (e.repr u k • e k) (e i) =
        if k = i then e.repr u k else 0 := fun k => by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth k i]; split_ifs <;> ring
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Entry formulas for `(A_mat * A_mat) i i`, `(A_mat * Λ_mat) i i`, `(Λ_mat * A_mat) i i`:
  have hAA_ii : ∀ i : Fin n, (A_mat * A_mat) i i = fl.gMetric p.2 hp p.1 (fl.A p (fl.A p (e i))) (e i) := fun i => by
    rw [← hrepr_g i]
    have hexp : fl.A p (e i) = ∑ k : Fin n, A_mat k i • e k := by
      simpa only [A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk] using
        (e.sum_repr (fl.A p (e i))).symm
    conv_rhs => rw [hexp, fl.A_sum, map_sum, finsupp_sum_apply]
    simp only [Matrix.mul_apply, A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun k _ => by rw [fl.A_smul, map_smul, smul_apply, smul_eq_mul, mul_comm]
  have hAΛ_ii : ∀ i : Fin n, (A_mat * Λ_mat) i i = fl.gMetric p.2 hp p.1 (fl.A p (fl.LambdaSharp hp (e i))) (e i) := fun i => by
    rw [← hrepr_g i]
    have hexp : fl.LambdaSharp hp (e i) = ∑ k : Fin n, Λ_mat k i • e k := (e.sum_repr _).symm
    conv_rhs => rw [hexp, fl.A_sum, map_sum, finsupp_sum_apply]
    simp only [Matrix.mul_apply, A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun k _ => by rw [fl.A_smul, map_smul, smul_apply, smul_eq_mul, mul_comm]
  have hΛA_ii : ∀ i : Fin n, (Λ_mat * A_mat) i i = fl.Lambda p (fl.A p (e i)) (e i) := fun i => by
    rw [← fl.g_LambdaSharp hp, ← hrepr_g i]
    have hexp : fl.A p (e i) = ∑ k : Fin n, A_mat k i • e k := by
      simpa only [A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk] using
        (e.sum_repr (fl.A p (e i))).symm
    have hL_lin : fl.LambdaSharp hp (∑ k : Fin n, A_mat k i • e k) =
        ∑ k : Fin n, A_mat k i • fl.LambdaSharp hp (e k) := by
      apply fl.g_eq_of_eq_all hp; intro w
      rw [fl.g_LambdaSharp hp, map_sum, FunLike.coe_sum, Finset.sum_apply]
      unfold NormalStaticFlow.Lambda nondegRm
      rw [fl.dx_sum]
      have hcurv_sum :
          gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (∑ k, fl.dx p (A_mat k i • e k)) =
            ∑ k, gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p) (fl.dx p (A_mat k i • e k)) :=
        map_sum (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.xdot p)) _ _
      rw [hcurv_sum, LinearMap.sum_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fl.dx_smul, map_smul, LinearMap.smul_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fl.g_LambdaSharp hp]
      rfl
    conv_rhs => rw [hexp, hL_lin, map_sum, finsupp_sum_apply]
    simp only [Matrix.mul_apply, Λ_mat, LambdaMat]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  -- Entry of `M * W_mat` on diagonal `i`: `(M * W_mat) i i = M i i * κ i`!
  have hMW_ii : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      (M * W_mat) i i = M i i * κ i := fun M i => by
    simp only [Matrix.mul_apply, W_mat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  -- Evaluate `fval⁻¹ * ∑_i f'_i * (diag entry i)` by splitting into the 3 big pieces!
  have hTerm_i : ∀ i : Fin n,
      fval⁻¹ * (f' i * (((deriv A_t p.2 + A_mat * A_mat - fl.u p.1 p.2 • A_mat) * W_mat +
        A_mat * Λ_mat + fval • deriv Λf_t p.2) i i)) =
      f' i * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) +
      f' i * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) -
      fval⁻¹ * (f' i * fl.gMetric p.2 hp p.1
        (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 (e i)) (fl.W p (e i))) +
      fval⁻¹ * (f' i * nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i)))) +
      2 * fval⁻¹ * (f' i * fl.gMetric p.2 hp p.1 (fl.W p (fl.A p (fl.A p (e i)))) (e i)) +
      fval⁻¹ * (f' i * (2 * (A_mat * Λ_mat) i i - (Λ_mat * A_mat) i i)) -
      fval⁻¹ * (f' i * nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i))) +
      fval⁻¹ ^ 2 * (f' i * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i))) +
      fval⁻¹ * (f' i * nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i))) := by
    intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hMW_ii]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hdA_ii i, hAA_ii i, hdΛf_ii i, fl.lemma_3_3 hp (e i),
      fl.lemma_3_4 hp (e i) (e i) (hE_sm i) (hE_val i)]
    have hA_ii : A_mat i i = fl.gMetric p.2 hp p.1 (fl.A p (e i)) (e i) := by
      simp only [A_mat, AMat, LinearMap.toMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact hrepr_g i _
    rw [hA_ii]
    -- Distribute `gMetric` over Lemma 3.3's sum!
    simp only [map_add, map_sub, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    -- Convert `fval⁻¹ * g(·, e i) * κ i` into `g̃(·, e i)` and `g(·, W e i)`!
    have hκ_W : ∀ u : TangentSpace I p.1,
        fl.gMetric p.2 hp p.1 u (e i) * κ i = fl.gMetric p.2 hp p.1 u (fl.W p (e i)) := fun u => by
      rw [heig i, map_smul, smul_eq_mul, mul_comm]
    have hκ_gTilde : ∀ u : TangentSpace I p.1,
        fval⁻¹ * (fl.gMetric p.2 hp p.1 u (e i) * κ i) = fl.gTilde p u (e i) := fun u => by
      rw [hκ_W u, (fl.gMetric p.2 hp).apply_comm p.1, fl.g_W_eq_h hp, fl.h_symm hp]; rfl
    have hhess : fl.gTilde p (fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 (e i)) (e i) =
        connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) := by
      have hfu : (fun y => fl.gradGTildeU (y, p.2)) = fun y => fl.gradGTilde (p := (y, p.2)) hp (fun z => fl.u z p.2) :=
        funext fun y => fl.gradGTildeU_eq (q := (y, p.2)) hp
      rw [hfu]
      have hu_t_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y => fl.u y p.2) := fun y =>
        ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) y (fl.contMDiffAt_u (p := (y, p.2)) hp)
          (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
      exact fl.gTilde_covTilde_gradGTilde_eq_connHessian hp hu_t_sm (e i) (e i)
    have hWAA : fl.gMetric p.2 hp p.1 (fl.A p (fl.A p (e i))) (e i) * κ i =
        fl.gMetric p.2 hp p.1 (fl.W p (fl.A p (fl.A p (e i)))) (e i) := by
      rw [hκ_W, fl.g_W_symm hp]
    have hRm_W : fl.gMetric p.2 hp p.1
          (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p))) (e i) * κ i =
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) := by
      rw [hκ_W, fl.g_tanProj_eq hp]; rfl
    rw [← hAΛ_ii i, ← hΛA_ii i]
    have hsq_inv : (fval ^ 2)⁻¹ = fval⁻¹ ^ 2 := (inv_pow fval 2).symm
    rw [hsq_inv]
    have h1 := hκ_gTilde (fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 (e i))
    have h2 := hκ_gTilde (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i))
    have h3 := hκ_W (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 (e i))
    rw [hhess] at h1
    have h1' : fl.gMetric p.2 hp p.1 (fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 (e i)) (e i) * κ i =
        fval * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) := by
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ hf_ne, one_mul]
    have h2' : fl.gMetric p.2 hp p.1 (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) * κ i =
        fval * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) := by
      rw [← h2, ← mul_assoc, mul_inv_cancel₀ hf_ne, one_mul]
    have hlin : (fl.gMetric p.2 hp p.1 (fl.A p (fl.A p (e i))) (e i) +
          fl.u p.1 p.2 * fl.gMetric p.2 hp p.1 (fl.A p (e i)) (e i) +
          fl.gMetric p.2 hp p.1 (fl.covTilde p.2 hp (fun y => fl.gradGTildeU (y, p.2)) p.1 (e i)) (e i) +
          fl.gMetric p.2 hp p.1 (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) -
          fl.gMetric p.2 hp p.1 (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 (e i)) (e i) +
          fl.gMetric p.2 hp p.1 (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p))) (e i) +
          fl.gMetric p.2 hp p.1 (fl.A p (fl.A p (e i))) (e i) -
          fl.u p.1 p.2 * fl.gMetric p.2 hp p.1 (fl.A p (e i)) (e i)) * κ i =
        2 * fl.gMetric p.2 hp p.1 (fl.W p (fl.A p (fl.A p (e i)))) (e i) +
        fval * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) +
        fval * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) -
        fl.gMetric p.2 hp p.1 (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 (e i)) (fl.W p (e i)) +
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) := by
      linear_combination 2 * hWAA + h1' + h2' - h3 + hRm_W
    rw [hlin]
    have hf_val_eq : fl.f p.1 p.2 = fval := rfl
    rw [hf_val_eq]
    field_simp [hf_ne]
    ring
  -- Step 3: Evaluate `-fval⁻¹ ∑_i f'_i g(∇_{e_i}(invFLambdaTildeSharpV), W e_i)` via Lemma 3.5 + Footnote 8!
  have hSum_3_5 :
      fval⁻¹ * ∑ i : Fin n, f' i * fl.gMetric p.2 hp p.1
        (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 (e i)) (fl.W p (e i)) =
      -fval⁻¹ * ∑ i : Fin n, f' i *
        nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p) -
      fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) -
      fl.σ * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      fval⁻¹ ^ 2 * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
      fl.σ * (fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) -
      fval⁻¹ * ∑ i : Fin n, f' i * (Λ_mat * A_mat) i i +
      2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.Lambda p (e i) (fl.A p (e i)) -
      fl.weightCurvature hp / c := by
    -- Apply `lemma_3_5` to each `i` with `X_Z := E_i i` and `Y := fun y => κ i • E_i i y` (so `WInv (Y p.1) = e i`)!
    have hpt : ∀ i : Fin n,
        fl.gMetric p.2 hp p.1
          (fl.cov p.2 hp (fun y => fl.invFLambdaTildeSharpV (y, p.2)) p.1 (e i)) (fl.W p (e i)) =
        -nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p) -
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) +
        ∑ k : Fin n, fl.covDerivH hp (e k) (E_i i) (E_i i) *
          nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p) +
        fval⁻¹ * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
        fl.σ * fl.h p (e i) (e i) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) -
        (Λ_mat * A_mat) i i + 2 * fl.Lambda p (e i) (fl.A p (e i)) := by
      intro i
      let Y_W : ∀ y : M, TangentSpace I y := fun y => fl.W (y, p.2) (E_i i y)
      have hYW_sm : CMDiff ∞ (T% Y_W) := fun y =>
        (fl.contMDiffAt_W (p := (y, p.2)) hp (hE_sm i y)).comp y
          (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
      have hYW_p : Y_W p.1 = fl.W p (e i) := by simp only [Y_W, hE_val i]
      have hWInv_fun : (fun y => fl.WInvField Y_W (y, p.2)) = E_i i := funext fun y => by
        rw [fl.WInvField_eq (q := (y, p.2)) hp]
        exact fl.WInv_W (p := (y, p.2)) hp (E_i i y)
      have hWInv_p : fl.WInv hp (Y_W p.1) = e i := by rw [hYW_p, fl.WInv_W hp]
      have h35 := fl.lemma_3_5 hp e horth E_i hE_sm hE_val (hE_sm i) hYW_sm
      dsimp only at h35
      rw [hE_val i, hWInv_p, hYW_p, hWInv_fun] at h35
      rw [h35]
      have ha : nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (fl.W p (e i))) =
          -nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) :=
        nondegRm_skew_first gN (fl.x p) _ _ _ _
      have hc : nondegRm gN (fl.x p) (fl.xdot p)
            (fl.dx p (fl.WInv hp (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p)
              (fl.ν p) (fl.dx p (e i)) (fl.dx p (e i)))))) (fl.ν p) (fl.xdot p) =
          fval⁻¹ * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) := by
        have h1 := fl.g_invFLambdaTildeSharpV_eq hp
          (fl.tanProj p (gN.leviCivitaConnection.curvatureTensor (fl.x p) (fl.ν p) (fl.dx p (e i)) (fl.dx p (e i))))
        rw [(fl.gMetric p.2 hp).apply_comm p.1, fl.g_tanProj_eq hp,
          fl.invFLambdaTildeSharpV_eq hp, fl.dx_smul, map_smul, smul_eq_mul,
          ← fl.LambdaTildeSharpV_eq hp] at h1
        have h2 : nondegRm gN (fl.x p) (fl.ν p) (fl.dx p (e i)) (fl.dx p (e i)) (fl.dx p (fl.LambdaTildeSharpV p)) =
            -nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) := by
          rw [nondegRm_skew_last gN (fl.x p), nondegRm_pair_symm gN (fl.x p)]
        change (fl.f p.1 p.2)⁻¹ * nondegRm gN (fl.x p) (fl.ν p) (fl.dx p (e i)) (fl.dx p (e i))
          (fl.dx p (fl.LambdaTildeSharpV p)) = _ at h1
        rw [h2] at h1
        change _ = (fl.f p.1 p.2)⁻¹ * _
        linarith
      rw [ha, hc, ← hΛA_ii i]
      ring
    simp_rw [hpt]
    -- The double sum of footnote 8 includes the spatial derivative of c.
    have hFoot8 : fval⁻¹ * ∑ i : Fin n, f' i *
        (∑ k : Fin n, fl.covDerivH hp (e k) (E_i i) (E_i i) *
          nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p)) =
        -fl.σ * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) -
          fl.weightCurvature hp / c := by
      -- Swap `i` and `k` sums!
      have hswap : ∑ i : Fin n, f' i * (∑ k : Fin n, fl.covDerivH hp (e k) (E_i i) (E_i i) *
            nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p)) =
          ∑ k : Fin n, (∑ i : Fin n, f' i * fl.covDerivH hp (e k) (E_i i) (E_i i)) *
            nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      -- Substitute `sum_fDeriv_covDerivH_eq` for each `k`!
      have hinner : ∀ k : Fin n,
          ∑ i : Fin n, f' i * fl.covDerivH hp (e k) (E_i i) (E_i i) =
            mvfderiv I (fun y => fl.f y p.2) p.1 (e k) -
              (fval / c) * mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 (e k) :=
        fun k => fl.sum_fDeriv_covDerivH_eq hp e κ hκ_pos horth heig E_i hE_sm hE_val (e k)
      simp_rw [hinner]
      -- Recombine `∑ k, df(e_k) • WInv(e_k) = V_field` and `∑ k, d(φψ)(e_k) • WInv(e_k) = WInv(grad_g (φψ))`!
      have hV_exp : fl.V_field p.1 p.2 =
          ∑ k : Fin n, mvfderiv I (fun y => fl.f y p.2) p.1 (e k) • fl.WInv hp (e k) := by
        apply fl.gTilde_eq_of_eq_all hp; intro u
        have hgt : ∀ a b, fl.gTilde p a b = fval⁻¹ * fl.h p a b := fun _ _ => rfl
        rw [hgt, hgt]; congr 1
        have hgrad : fl.h p (fl.V_field p.1 p.2) u = mvfderiv I (fun y => fl.f y p.2) p.1 u :=
          fl.hV_grad p hp u
        rw [hgrad]
        have hu : u = ∑ k : Fin n, fl.gMetric p.2 hp p.1 u (e k) • e k := by
          have h1 := (e.sum_repr u).symm
          conv_lhs => rw [h1]
          refine Finset.sum_congr rfl fun k _ => ?_; congr 1
          exact hrepr_g k u
        have hRHS_h : fl.h p (∑ k : Fin n, mvfderiv I (fun y => fl.f y p.2) p.1 (e k) • fl.WInv hp (e k)) u =
            ∑ k : Fin n, mvfderiv I (fun y => fl.f y p.2) p.1 (e k) * fl.gMetric p.2 hp p.1 (e k) u := by
          rw [fl.h_symm hp]
          unfold NormalStaticFlow.h
          rw [fl.dx_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [fl.dx_smul, map_smul, smul_eq_mul]
          congr 1
          change fl.h p u (fl.WInv hp (e k)) = _
          rw [fl.h_symm hp, fl.h_WInv hp]
        rw [hRHS_h]
        conv_lhs => rw [hu, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, (fl.gMetric p.2 hp).apply_comm p.1, mul_comm]
      have hgradC_exp : fl.WInv hp (fl.gSharp hp (mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1)) =
          ∑ k : Fin n, mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 (e k) • fl.WInv hp (e k) := by
        have h1 : fl.gSharp hp (mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1) =
            ∑ k : Fin n, mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 (e k) • e k := by
          have h := (e.sum_repr (fl.gSharp hp (mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1))).symm
          conv_lhs => rw [h]
          refine Finset.sum_congr rfl fun k _ => ?_; congr 1
          rw [hrepr_g k, fl.g_gSharp hp]
        rw [h1]
        -- Linearity of `WInv`!
        apply fl.gTilde_eq_of_eq_all hp; intro u
        have hgt : ∀ a b, fl.gTilde p a b = fval⁻¹ * fl.h p a b := fun _ _ => rfl
        rw [hgt, hgt]; congr 1
        rw [fl.h_WInv hp, fl.h_symm hp]
        unfold NormalStaticFlow.h
        rw [fl.dx_sum, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fl.dx_smul, map_smul, map_smul]
        change _ * fl.gMetric p.2 hp p.1 (e k) u = _ * _
        congr 1
        change fl.gMetric p.2 hp p.1 (e k) u = fl.h p u (fl.WInv hp (e k))
        rw [fl.h_symm hp, fl.h_WInv hp]
      have hRm_lin_sum : ∀ (a : Fin n → ℝ),
          ∑ k : Fin n, a k * nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (fl.WInv hp (e k))) (fl.ν p) (fl.xdot p) =
            nondegRm gN (fl.x p) (fl.xdot p) (fl.dx p (∑ k : Fin n, a k • fl.WInv hp (e k))) (fl.ν p) (fl.xdot p) := fun a => by
        rw [fl.dx_sum]
        have hsm : ∑ k : Fin n, fl.dx p (a k • fl.WInv hp (e k)) = ∑ k : Fin n, a k • fl.dx p (fl.WInv hp (e k)) :=
          Finset.sum_congr rfl fun k _ => fl.dx_smul p _ _
        rw [hsm]
        unfold nondegRm
        simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_sum,
          map_smul, FunLike.coe_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hRm_lin_sum, hRm_lin_sum, ← hV_exp, ← hgradC_exp]
      -- Now `fval⁻¹ * Rm(ẋ, dx V, ν, ẋ) = -σ Rm(ẋ, ν, ν, ẋ)` using `dx V = -σ f ν - ẋ`!
      have hV_flow : fl.dx p (fl.V_field p.1 p.2) = (-fl.σ * fval) • fl.ν p - fl.xdot p := by
        have hfl := fl.hflow p hp
        change fl.xdot p = (-fl.σ * fval) • fl.ν p - fl.dx p (fl.V_field p.1 p.2) at hfl
        exact eq_sub_of_add_eq (by rw [hfl]; abel)
      rw [hV_flow]
      have hself : nondegRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.ν p) (fl.xdot p) = 0 :=
        nondegRm_self_first gN (fl.x p) _ _ _
      have hsub_rm : nondegRm gN (fl.x p) (fl.xdot p) ((-fl.σ * fval) • fl.ν p - fl.xdot p) (fl.ν p) (fl.xdot p) =
          (-fl.σ * fval) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) -
            nondegRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.ν p) (fl.xdot p) := by
        unfold nondegRm
        simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsub_rm, hself, sub_zero]
      unfold weightCurvature
      field_simp [hf_ne, hc_pos.ne']
    -- Collect all 7 sums in `hSum_3_5`:
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_neg, Finset.sum_neg_distrib]
    rw [hFoot8]
    have h4 : fval⁻¹ * ∑ i : Fin n, f' i * (fval⁻¹ * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i))) =
        fval⁻¹ ^ 2 * ∑ i : Fin n, f' i * nondegRm gN (fl.x p) (fl.dx p (fl.LambdaTildeSharpV p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h5 : fval⁻¹ * ∑ i : Fin n, f' i * (fl.σ * fl.h p (e i) (e i) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p)) =
        fl.σ * (fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) * nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have h7 : fval⁻¹ * ∑ i : Fin n, f' i * (2 * fl.Lambda p (e i) (fl.A p (e i))) =
        2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.Lambda p (e i) (fl.A p (e i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h4, h5, h7]
    ring
  -- Step 4: Lemma 3.6 + trace of `f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)`!
  have hSum_3_6 := fl.lemma_3_6 hp e f'
  have htr_comm : (f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)).trace =
      ∑ i : Fin n, f' i * (A_mat * Λ_mat) i i - ∑ i : Fin n, f' i * (Λ_mat * A_mat) i i := by
    rw [Matrix.trace, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [f'_mat, Matrix.diagonal_apply, ↓reduceIte, Matrix.sub_apply]; ring
    · intro k _ hki; simp only [f'_mat, Matrix.diagonal_apply, Ne.symm hki, ↓reduceIte, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  -- Step 5: Assemble the grand sum and cancel every intermediate term!
  have hSum_all : fval⁻¹ * ∑ i : Fin n, f' i *
      (((deriv A_t p.2 + A_mat * A_mat - fl.u p.1 p.2 • A_mat) * W_mat +
        A_mat * Λ_mat + fval • deriv Λf_t p.2) i i) =
      ∑ i : Fin n, f' i * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) +
      ∑ i : Fin n, f' i * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) -
      fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
      2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) +
      2 * fval⁻¹ * (f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)).trace +
      fl.σ * (1 - fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
          nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) +
      fl.weightCurvature hp / c := by
    rw [Finset.mul_sum]
    simp_rw [hTerm_i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Rewrite `∑ i, f' i * Λ(A (e i), e i) = ∑ i, f' i * (Λ_mat * A_mat) i i` in `hSum_3_6`!
    have hΛA_sum : ∑ i : Fin n, f' i * fl.Lambda p (fl.A p (e i)) (e i) =
        ∑ i : Fin n, f' i * (Λ_mat * A_mat) i i :=
      Finset.sum_congr rfl fun i _ => by rw [hΛA_ii i]
    rw [hΛA_sum] at hSum_3_6
    have h2AΛ : ∑ i : Fin n, f' i * (2 * (A_mat * Λ_mat) i i - (Λ_mat * A_mat) i i) =
        2 * ∑ i : Fin n, f' i * (A_mat * Λ_mat) i i - ∑ i : Fin n, f' i * (Λ_mat * A_mat) i i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hDRm_split : ∑ i : Fin n, f' i *
        (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
          nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) =
        ∑ i : Fin n, f' i * nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
        ∑ i : Fin n, f' i * nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hSum_3_5, h2AΛ, htr_comm, hDRm_split]
    have h36 : 2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.gMetric p.2 hp p.1 (fl.W p (fl.A p (fl.A p (e i)))) (e i) =
        2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.Lambda p (e i) (fl.A p (e i)) -
        2 * fval⁻¹ * ∑ i : Fin n, f' i * (Λ_mat * A_mat) i i +
        2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) := by
      linear_combination 2 * hSum_3_6
    linarith [h36]
  rw [hSum_all] at hdtu
  linarith

end SpeedData

namespace CurvatureSpeedFlow

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {n : ℕ}
  (fl : CurvatureSpeedFlow I M gN n)

/-- Matrix of `W(y, t)` with respect to any basis `b` of `T_y M`. -/
def WMat (y : M) (t : ℝ) (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix b b
    { toFun := fl.W (y, t)
      map_add' := fl.W_add (y, t)
      map_smul' := fl.W_smul (y, t) }

/-- Matrix of `A(y, t)` with respect to any basis `b` of `T_y M`. -/
def AMat (y : M) (t : ℝ) (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix b b
    { toFun := fl.A (y, t)
      map_add' := fl.A_add (y, t)
      map_smul' := fl.A_smul (y, t) }

/-- Matrix of `Λ^♯(y, t)` with respect to any basis `b` of `T_y M`. -/
def LambdaMat {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => b.repr (fl.LambdaSharp (p := (y, t)) ht (b j)) i

omit [T2Space M] [BoundarylessManifold I M] in
theorem hf_eq_basis {y : M} {t : ℝ} (ht : t ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    fl.f y t = realSgn fl.p_exp * (fl.φ (fl.s_fn (y, t)) * fl.ψ y) *
      (fl.F.val (fl.WMat y t b)) ^ fl.p_exp :=
  fl.toSpeedData.hf_eq_basis ht b

omit [BoundarylessManifold I M] in
lemma contDiffAt_WMat_time {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) :
    ContDiffAt ℝ ∞ (fun s : ℝ => fl.WMat p.1 s b) p.2 :=
  fl.toSpeedData.contDiffAt_WMat_time hp b

omit [BoundarylessManifold I M] in
theorem hasDerivAt_WMat_time {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) :
    HasDerivAt (fun s : ℝ => fl.WMat p.1 s b)
      (fl.AMat p.1 p.2 b * fl.WMat p.1 p.2 b + fl.LambdaMat hp b) p.2 :=
  fl.toSpeedData.hasDerivAt_WMat_time hp b

theorem sum_fDeriv_covDerivH_eq {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i)
    (E_i : Fin n → ∀ y : M, TangentSpace I y)
    (hE_sm : ∀ i, CMDiff ∞ (T% (E_i i))) (hE_val : ∀ i, E_i i p.1 = e i)
    (U : TangentSpace I p.1) :
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    ∑ i : Fin n, f' i * fl.covDerivH hp U (E_i i) (E_i i) =
      mvfderiv I (fun y => fl.f y p.2) p.1 U -
        (fl.f p.1 p.2 / c) * mvfderiv I (fun y => fl.φ (fl.s_fn (y, p.2)) * fl.ψ y) p.1 U :=
  fl.toSpeedData.sum_fDeriv_covDerivH_eq hp e κ hκ_pos horth heig E_i hE_sm hE_val U

/-- Equation (3.12) follows from the general evolution by the vanishing
of the weight contraction in footnote 8. -/
theorem lemma_3_7_master_evolution {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
    let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let f'_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal f'
    let sdot : ℝ := deriv (fun r : ℝ => fl.s_fn (p.1, r)) p.2
    let sddot : ℝ := deriv (deriv (fun r : ℝ => fl.s_fn (p.1, r))) p.2
    let lφ' : ℝ := deriv (Real.log ∘ fl.φ) (fl.s_fn p)
    let lφ'' : ℝ := deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p)
    let fval : ℝ := fl.f p.1 p.2
    deriv (fl.u p.1) p.2 -
      ∑ i : Fin n, f' i * connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) -
      ∑ i : Fin n, f' i * fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) =
      lφ'' * sdot ^ 2 + lφ' * sddot +
      (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
      fval⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
      2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) +
      2 * fval⁻¹ * (f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)).trace +
      fl.σ * (1 - fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
          nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) := by
  have he := fl.toSpeedData.lemma_3_7_master_evolution hp e κ hκ_pos horth heig
  have hz : fl.toSpeedData.weightCurvature hp = 0 := fl.hRm_grad_weight p hp
  dsimp only at he
  rw [hz, zero_div, add_zero] at he
  exact he

/-! ## 4. Spatial-Extremum PDE Bridge (`master_evolution_at_localMin` & `_localMax`) -/

/-- **Spatial Minimum Inequality from Lemma 3.7**:
at any point `p = (y, t)` (`t ∈ (0, T)`) where `y` is a spatial local minimum of `z ↦ u z t`:
- `grad_{g̃} u(y, t) = 0` (so BOTH first-order terms in Eq. (3.12) vanish!),
- `∑_i f'_i (∇̃² u)(e_i, e_i) ≥ 0` (since `f'_i > 0` for ALL `p ≠ 0`!),
- hence **`RHS(3.12) ≤ ∂_t u(y, t)`**! -/
theorem master_evolution_at_localMin {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmin : IsLocalMin (fun y : M => fl.u y p.2) p.1)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
    let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let f'_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal f'
    let sdot : ℝ := deriv (fun r : ℝ => fl.s_fn (p.1, r)) p.2
    let sddot : ℝ := deriv (deriv (fun r : ℝ => fl.s_fn (p.1, r))) p.2
    let lφ' : ℝ := deriv (Real.log ∘ fl.φ) (fl.s_fn p)
    let lφ'' : ℝ := deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p)
    let fval : ℝ := fl.f p.1 p.2
    lφ'' * sdot ^ 2 + lφ' * sddot +
      (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
      fval⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
      2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) +
      2 * fval⁻¹ * (f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)).trace +
      fl.σ * (1 - fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
          nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) ≤
      deriv (fl.u p.1) p.2 := by
  intro W_mat A_mat Λ_mat Wdot_mat c f_op f' f'_mat sdot sddot lφ' lφ'' fval
  have h37 := fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig
  dsimp only at h37
  have hu_t_sm : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => fl.u y p.2) p.1 :=
    ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) p.1 (fl.contMDiffAt_u hp)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
  have hdu0 : mvfderiv I (fun y => fl.u y p.2) p.1 = 0 :=
    mvfderiv_eq_zero_of_isLocalMin I (hu_t_sm.mdifferentiableAt (by simp)) hmin
  have hgrad0 : fl.gradGTildeU p = 0 := by
    rw [fl.gradGTildeU_eq hp]
    unfold NormalStaticFlow.gradGTilde NormalStaticFlow.gTildeSharp
    rw [hdu0, map_zero]
  -- Both first-order terms vanish at `p` because `gradGTildeU p = 0`!
  have hdiff0 : ∀ i : Fin n, fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i) = 0 := by
    intro i
    -- `diffTensor` is tensorial (`C^∞(M)`-linear in `Y`), so since `gradGTildeU (p.1, p.2) = 0`, it vanishes!
    -- Specifically, expand `y ↦ gradGTildeU (y, p.2)` in a local frame `F_k` near `p.1` with coefficients `c_k p.1 = 0`!
    let tr := trivializationAt E (TangentSpace I) p.1
    let β := Module.finBasis ℝ E
    have htr := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
    let Zt : ∀ y : M, TangentSpace I y := fun y => fl.gradGTildeU (y, p.2)
    have hZt_at : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Zt y)) p.1 :=
      (fl.contMDiffAt_gradGTildeU hp).comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
    let Fb : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y :=
      fun k => FiberBundle.contMDiffExtend I E (tr.symmL ℝ p.1 (β k))
    have hFb_sm : ∀ k, CMDiff ∞ (T% (Fb k)) := fun k => FiberBundle.contMDiff_contMDiffExtend I E _
    have hFb_ev : ∀ k, Fb k =ᶠ[𝓝 p.1] tr.localFrame β k := by
      intro k
      have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend I E (tr.symmL ℝ p.1 (β k))
      filter_upwards [h1, tr.open_baseSet.mem_nhds htr] with y hy hyb
      change FiberBundle.contMDiffExtend I E (tr.symmL ℝ p.1 (β k)) y = _
      rw [hy]; simp only [FiberBundle.extend, Trivialization.localFrame, hyb, dite_true, tr]
      congr 1; rw [← tr.continuousLinearMapAt_apply_of_mem ℝ htr]
      exact tr.continuousLinearMapAt_symmL (R := ℝ) htr (β k)
    let cc : Fin (Module.finrank ℝ E) → M → ℝ :=
      fun k y => β.repr (sectionCoord ℝ (F := E) id Zt p.1 y) k
    have hcc_at : ∀ k, ContMDiffAt I 𝓘(ℝ) ∞ (cc k) p.1 := fun k =>
      ((β.coord k).toContinuousLinearMap.contMDiff.contMDiffAt).comp p.1
        (contMDiffAt_sectionCoord id Zt hZt_at htr)
    have hcc_p : ∀ k, cc k p.1 = 0 := fun k => by
      simp only [cc, sectionCoord_apply, id_eq, Zt, hgrad0, map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hZt_ev : (fun y => ∑ k, cc k y • Fb k y) =ᶠ[𝓝 p.1] Zt := by
      have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame id Zt β continuousAt_id htr
      filter_upwards [h1, Filter.eventually_all.mpr hFb_ev] with y hy1 hyF
      rw [hy1]; refine Finset.sum_congr rfl fun k _ => by rw [hyF k]; rfl
    have hcov_eq : ∀ (D : CovariantDerivative I E (fun y : M => TangentSpace I y)),
        D Zt p.1 (e i) = ∑ k, mvfderiv I (cc k) p.1 (e i) • Fb k p.1 := by
      intro D
      have h1 : D Zt p.1 = D (fun y => ∑ k, cc k y • Fb k y) p.1 :=
        (D.isCovariantDerivativeOn (s := Set.univ)).congr_of_eventuallyEq_of_mem
          (hZt_at.mdifferentiableAt (by simp)) hZt_ev.symm (Set.mem_univ p.1)
      have h2 : D (fun y => ∑ k, cc k y • Fb k y) p.1 = ∑ k, D (fun y => cc k y • Fb k y) p.1 := by
        have h := (D.isCovariantDerivativeOn (s := Set.univ)).sum (s := Finset.univ)
          (τ := fun k y => cc k y • Fb k y)
          (fun k _ => ((hcc_at k).mdifferentiableAt (by simp)).smul_section ((hFb_sm k).mdifferentiable (by simp) p.1))
          (Set.mem_univ p.1)
        simpa only [Finset.sum_fn] using h
      rw [h1, h2]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hL := (D.isCovariantDerivativeOn (s := Set.univ)).leibniz_apply
        ((hFb_sm k).mdifferentiable (by simp) p.1) ((hcc_at k).mdifferentiableAt (by simp)) (e i) (Set.mem_univ p.1)
      change D (cc k • Fb k) p.1 (e i) = _
      rw [hL, hcc_p k, zero_smul, zero_add]
    unfold NormalStaticFlow.diffTensor NormalStaticFlow.affineConn
    change fl.cov p.2 hp Zt p.1 (e i) + fl.gTilde p (e i) (Zt p.1) • fl.V_field p.1 p.2 -
      fl.covTilde p.2 hp Zt p.1 (e i) = 0
    have hgt0 : fl.gTilde p (e i) (Zt p.1) = 0 := by
      change fl.gTilde p (e i) (fl.gradGTildeU p) = 0
      rw [hgrad0, show fl.gTilde p (e i) 0 = fl.gTildeMetric p.2 hp p.1 (e i) 0 from
        (fl.hgTilde_eq p.2 hp p.1 (e i) 0).symm, map_zero]
    rw [hcov_eq (fl.cov p.2 hp), hcov_eq (fl.covTilde p.2 hp), hgt0, zero_smul, add_zero, sub_self]
  have hsum_diff0 : ∑ i : Fin n, f' i *
      fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hdiff0 i, show fl.gTilde p 0 (e i) = fl.gTildeMetric p.2 hp p.1 0 (e i) from
        (fl.hgTilde_eq p.2 hp p.1 0 (e i)).symm, map_zero, FunLike.coe_zero, Pi.zero_apply, mul_zero]
  have hsum_rm0 : ∑ i : Fin n, f' i *
      nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hgrad0, fl.dx_zero]; unfold nondegRm; simp
  -- Every weight `f' i > 0` and every diagonal Hessian `(∇̃² u)(e i, e i) ≥ 0`!
  have hsum_hess_nn : 0 ≤ ∑ i : Fin n, f' i *
      connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
      have h1 : 0 < |fl.p_exp| := abs_pos.mpr fl.hp_ne
      have h2 : 0 < (fl.F.Φ κ) ^ (fl.p_exp - 1) := Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) _
      have h3 : 0 < fderiv ℝ fl.F.Φ κ (Pi.single i 1) := fl.hF_mono κ hκ_pos i
      exact le_of_lt (mul_pos (mul_pos (mul_pos h1 hc_pos) h2) h3)
    · exact connHessian_self_nonneg_of_isLocalMin I (fl.covTilde p.2 hp)
        (hu_t_sm.of_le (by simp)) hmin (e i)
  rw [hsum_diff0, hsum_rm0, mul_zero, sub_zero, add_zero] at h37
  linarith

/-- **Spatial Maximum Inequality from Lemma 3.7**:
at any point `p = (y, t)` (`t ∈ (0, T)`) where `y` is a spatial local maximum of `z ↦ u z t`:
- `grad_{g̃} u(y, t) = 0`,
- `∑_i f'_i (∇̃² u)(e_i, e_i) ≤ 0` (since `f'_i > 0` for ALL `p ≠ 0`!),
- hence **`∂_t u(y, t) ≤ RHS(3.12)`**! -/
theorem master_evolution_at_localMax {p : M × ℝ} (hp : p.2 ∈ Set.Ioo 0 fl.T)
    (hmax : IsLocalMax (fun y : M => fl.u y p.2) p.1)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I p.1)) (κ : Fin n → ℝ)
    (hκ_pos : ∀ i, 0 < κ i)
    (horth : ∀ i j, fl.gMetric p.2 hp p.1 (e i) (e j) = if i = j then 1 else 0)
    (heig : ∀ i, fl.W p (e i) = κ i • e i) :
    let W_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal κ
    let A_mat : Matrix (Fin n) (Fin n) ℝ := fl.AMat p.1 p.2 e
    let Λ_mat : Matrix (Fin n) (Fin n) ℝ := fl.LambdaMat hp e
    let Wdot_mat : Matrix (Fin n) (Fin n) ℝ := A_mat * W_mat + Λ_mat
    let c : ℝ := fl.φ (fl.s_fn p) * fl.ψ p.1
    let f_op : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => realSgn fl.p_exp * c * (fl.F.val X) ^ fl.p_exp
    let f' : Fin n → ℝ := fun i =>
      |fl.p_exp| * c * (fl.F.Φ κ) ^ (fl.p_exp - 1) * fderiv ℝ fl.F.Φ κ (Pi.single i 1)
    let f'_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal f'
    let sdot : ℝ := deriv (fun r : ℝ => fl.s_fn (p.1, r)) p.2
    let sddot : ℝ := deriv (deriv (fun r : ℝ => fl.s_fn (p.1, r))) p.2
    let lφ' : ℝ := deriv (Real.log ∘ fl.φ) (fl.s_fn p)
    let lφ'' : ℝ := deriv (deriv (Real.log ∘ fl.φ)) (fl.s_fn p)
    let fval : ℝ := fl.f p.1 p.2
    deriv (fl.u p.1) p.2 ≤
      lφ'' * sdot ^ 2 + lφ' * sddot +
      (sdot / fval) * lφ' * fderiv ℝ f_op W_mat Wdot_mat +
      fval⁻¹ * secondDirDeriv f_op W_mat Wdot_mat +
      2 * fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (fl.A p (e i)) (fl.A p (e i)) +
      2 * fval⁻¹ * (f'_mat * (A_mat * Λ_mat - Λ_mat * A_mat)).trace +
      fl.σ * (1 - fval⁻¹ * ∑ i : Fin n, f' i * fl.h p (e i) (e i)) *
        nondegRm gN (fl.x p) (fl.xdot p) (fl.ν p) (fl.ν p) (fl.xdot p) +
      2 * fval⁻¹ * ∑ i : Fin n, f' i *
        nondegRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.xdot p) (fl.dx p (fl.W p (e i))) +
      fval⁻¹ * ∑ i : Fin n, f' i *
        (nondegDRm gN (fl.x p) (fl.xdot p) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) +
          nondegDRm gN (fl.x p) (fl.dx p (e i)) (fl.xdot p) (fl.dx p (e i)) (fl.ν p) (fl.xdot p)) := by
  intro W_mat A_mat Λ_mat Wdot_mat c f_op f' f'_mat sdot sddot lφ' lφ'' fval
  have h37 := fl.lemma_3_7_master_evolution hp e κ hκ_pos horth heig
  dsimp only at h37
  have hu_t_sm : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => fl.u y p.2) p.1 :=
    ContMDiffAt.comp (g := fun q : M × ℝ => fl.u q.1 q.2) p.1 (fl.contMDiffAt_u hp)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))
  have hdu0 : mvfderiv I (fun y => fl.u y p.2) p.1 = 0 :=
    mvfderiv_eq_zero_of_isLocalMax I (hu_t_sm.mdifferentiableAt (by simp)) hmax
  have hgrad0 : fl.gradGTildeU p = 0 := by
    rw [fl.gradGTildeU_eq hp]
    unfold NormalStaticFlow.gradGTilde NormalStaticFlow.gTildeSharp
    rw [hdu0, map_zero]
  have hdiff0 : ∀ i : Fin n, fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i) = 0 := by
    intro i
    let tr := trivializationAt E (TangentSpace I) p.1
    let β := Module.finBasis ℝ E
    have htr := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
    let Zt : ∀ y : M, TangentSpace I y := fun y => fl.gradGTildeU (y, p.2)
    have hZt_at : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Zt y)) p.1 :=
      (fl.contMDiffAt_gradGTildeU hp).comp p.1 (contMDiffAt_id.prodMk contMDiffAt_const)
    let Fb : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y :=
      fun k => FiberBundle.contMDiffExtend I E (tr.symmL ℝ p.1 (β k))
    have hFb_sm : ∀ k, CMDiff ∞ (T% (Fb k)) := fun k => FiberBundle.contMDiff_contMDiffExtend I E _
    have hFb_ev : ∀ k, Fb k =ᶠ[𝓝 p.1] tr.localFrame β k := by
      intro k
      have h1 := FiberBundle.eventually_contMDiffExtend_eq_extend I E (tr.symmL ℝ p.1 (β k))
      filter_upwards [h1, tr.open_baseSet.mem_nhds htr] with y hy hyb
      change FiberBundle.contMDiffExtend I E (tr.symmL ℝ p.1 (β k)) y = _
      rw [hy]; simp only [FiberBundle.extend, Trivialization.localFrame, hyb, dite_true, tr]
      congr 1; rw [← tr.continuousLinearMapAt_apply_of_mem ℝ htr]
      exact tr.continuousLinearMapAt_symmL (R := ℝ) htr (β k)
    let cc : Fin (Module.finrank ℝ E) → M → ℝ :=
      fun k y => β.repr (sectionCoord ℝ (F := E) id Zt p.1 y) k
    have hcc_at : ∀ k, ContMDiffAt I 𝓘(ℝ) ∞ (cc k) p.1 := fun k =>
      ((β.coord k).toContinuousLinearMap.contMDiff.contMDiffAt).comp p.1
        (contMDiffAt_sectionCoord id Zt hZt_at htr)
    have hcc_p : ∀ k, cc k p.1 = 0 := fun k => by
      simp only [cc, sectionCoord_apply, id_eq, Zt, hgrad0, map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hZt_ev : (fun y => ∑ k, cc k y • Fb k y) =ᶠ[𝓝 p.1] Zt := by
      have h1 := eventually_eq_sum_repr_sectionCoord_smul_localFrame id Zt β continuousAt_id htr
      filter_upwards [h1, Filter.eventually_all.mpr hFb_ev] with y hy1 hyF
      rw [hy1]; refine Finset.sum_congr rfl fun k _ => by rw [hyF k]; rfl
    have hcov_eq : ∀ (D : CovariantDerivative I E (fun y : M => TangentSpace I y)),
        D Zt p.1 (e i) = ∑ k, mvfderiv I (cc k) p.1 (e i) • Fb k p.1 := by
      intro D
      have h1 : D Zt p.1 = D (fun y => ∑ k, cc k y • Fb k y) p.1 :=
        (D.isCovariantDerivativeOn (s := Set.univ)).congr_of_eventuallyEq_of_mem
          (hZt_at.mdifferentiableAt (by simp)) hZt_ev.symm (Set.mem_univ p.1)
      have h2 : D (fun y => ∑ k, cc k y • Fb k y) p.1 = ∑ k, D (fun y => cc k y • Fb k y) p.1 := by
        have h := (D.isCovariantDerivativeOn (s := Set.univ)).sum (s := Finset.univ)
          (τ := fun k y => cc k y • Fb k y)
          (fun k _ => ((hcc_at k).mdifferentiableAt (by simp)).smul_section ((hFb_sm k).mdifferentiable (by simp) p.1))
          (Set.mem_univ p.1)
        simpa only [Finset.sum_fn] using h
      rw [h1, h2]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hL := (D.isCovariantDerivativeOn (s := Set.univ)).leibniz_apply
        ((hFb_sm k).mdifferentiable (by simp) p.1) ((hcc_at k).mdifferentiableAt (by simp)) (e i) (Set.mem_univ p.1)
      change D (cc k • Fb k) p.1 (e i) = _
      rw [hL, hcc_p k, zero_smul, zero_add]
    unfold NormalStaticFlow.diffTensor NormalStaticFlow.affineConn
    change fl.cov p.2 hp Zt p.1 (e i) + fl.gTilde p (e i) (Zt p.1) • fl.V_field p.1 p.2 -
      fl.covTilde p.2 hp Zt p.1 (e i) = 0
    have hgt0 : fl.gTilde p (e i) (Zt p.1) = 0 := by
      change fl.gTilde p (e i) (fl.gradGTildeU p) = 0
      rw [hgrad0, show fl.gTilde p (e i) 0 = fl.gTildeMetric p.2 hp p.1 (e i) 0 from
        (fl.hgTilde_eq p.2 hp p.1 (e i) 0).symm, map_zero]
    rw [hcov_eq (fl.cov p.2 hp), hcov_eq (fl.covTilde p.2 hp), hgt0, zero_smul, add_zero, sub_self]
  have hsum_diff0 : ∑ i : Fin n, f' i *
      fl.gTilde p (fl.diffTensor hp (fun y => fl.gradGTildeU (y, p.2)) (e i)) (e i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hdiff0 i, show fl.gTilde p 0 (e i) = fl.gTildeMetric p.2 hp p.1 0 (e i) from
        (fl.hgTilde_eq p.2 hp p.1 0 (e i)).symm, map_zero, FunLike.coe_zero, Pi.zero_apply, mul_zero]
  have hsum_rm0 : ∑ i : Fin n, f' i *
      nondegRm gN (fl.x p) (fl.dx p (fl.gradGTildeU p)) (fl.dx p (e i)) (fl.ν p) (fl.dx p (e i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hgrad0, fl.dx_zero]; unfold nondegRm; simp
  have hsum_hess_np : ∑ i : Fin n, f' i *
      connHessian I (fl.covTilde p.2 hp) (fun y => fl.u y p.2) p.1 (e i) (e i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ?_ ?_
    · have hc_pos : 0 < c := mul_pos (fl.hφ_pos p hp) (fl.hψ_pos p.1)
      have h1 : 0 < |fl.p_exp| := abs_pos.mpr fl.hp_ne
      have h2 : 0 < (fl.F.Φ κ) ^ (fl.p_exp - 1) := Real.rpow_pos_of_pos (fl.hF_pos κ hκ_pos) _
      have h3 : 0 < fderiv ℝ fl.F.Φ κ (Pi.single i 1) := fl.hF_mono κ hκ_pos i
      exact le_of_lt (mul_pos (mul_pos (mul_pos h1 hc_pos) h2) h3)
    · exact connHessian_self_nonpos_of_isLocalMax I (fl.covTilde p.2 hp)
        (hu_t_sm.of_le (by simp)) hmax (e i)
  rw [hsum_diff0, hsum_rm0, mul_zero, sub_zero, add_zero] at h37
  linarith

end CurvatureSpeedFlow

end MasterEvolution

end HarnackFlows
