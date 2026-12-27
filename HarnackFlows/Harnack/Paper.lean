import HarnackFlows.Geometry.Anisotropy
import HarnackFlows.Harnack.Pseudo
import HarnackFlows.Harnack.Support

/-!
# The main inequalities from the prescribed speed

We start with a solution of (1.1). We prescribe its speed in an orthonormal
principal frame and evaluate the weight on the moving normal. In the flat
case and in the two space forms the equations of the ambient metric imply
the curvature identity used in §3. For mean curvature flow the trace formula
suffices. The conclusions use the standard parametrization (1.2).
-/

open Bundle Filter Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.NormalStaticFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ} (x : NormalStaticFlow I M gN)

/-- Assumption 2.13, with support variable a, weight A and exponent p. -/
structure SpeedLaw (F : OperatorCurvatureFn n (posCone n)) (p : ℝ)
    (φ : ℝ → ℝ) (a : M × ℝ → ℝ) (A : ParallelWeight gN) : Prop where
  dimension : Module.finrank ℝ E = n
  pos : ∀ κ ∈ posCone n, 0 < F.Φ κ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1)
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → F.Φ (r • κ) = r * F.Φ κ
  ne : p ≠ 0
  smooth : ∀ z : M × ℝ, z.2 ∈ Ioo 0 x.T → ContDiffAt ℝ ∞ φ (a z)
  support_pos : ∀ z : M × ℝ, z.2 ∈ Ioo 0 x.T → 0 < φ (a z)
  weight_pos : ∀ y, ∀ t ∈ Ioo 0 x.T, 0 < x.normalWeight A t y
  equation : ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T,
    ∀ (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (κ : Fin n → ℝ),
      (∀ i j, x.gMetric t ht y (e i) (e j) = if i = j then 1 else 0) →
      (∀ i, x.W (y,t) (e i) = κ i • e i) →
      x.f y t = realSgn p * (φ (a (y,t)) * x.normalWeight A t y) * F.Φ κ ^ p

variable {x} {F : OperatorCurvatureFn n (posCone n)} {p : ℝ}
  {φ : ℝ → ℝ} {a : M × ℝ → ℝ} {A : ParallelWeight gN}

/-- Passage from principal curvatures to the matrix of W in an arbitrary basis. -/
def SpeedLaw.data (h : x.SpeedLaw F p φ a A) {s : ℝ} (hs : s ∈ Ioo 0 x.T)
    (ha : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ a) : SpeedData I M gN n where
  toNormalStaticFlow := x
  hn := h.dimension
  F := F
  hF_pos := h.pos
  hF_mono := h.mono
  hF_hom := h.hom
  p_exp := p
  hp_ne := h.ne
  φ := φ
  hφ_sm := h.smooth
  s_fn := a
  hs_sm := ha
  hφ_pos := h.support_pos
  ψ := x.normalWeight A s
  hψ_sm := x.normalWeight_smooth A hs
  hψ_pos := fun y => h.weight_pos y s hs
  hf_eq := by
    intro y t ht B W
    obtain ⟨e, κ, _, ho, hw⟩ := x.exists_orthonormal_eigenbasis_W h.dimension (p := (y,t)) ht
    rw [F.spectral_value W B e κ hw, x.normalWeight_time_eq A hs ht]
    exact h.equation y t ht e κ ho hw

/-- In the geometries of Theorems 1.1 and 1.7 the contraction of the
spatial weight with the curvature tensor vanishes. -/
def SpeedLaw.flow (h : x.SpeedLaw F p φ a A) {s : ℝ} (hs : s ∈ Ioo 0 x.T)
    (ha : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ a)
    (hcase : IsFlatMetric gN ∨ (φ = fun _ => 1) ∧ HasConstSectCurv gN 1) :
    CurvatureSpeedFlow I M gN n where
  toSpeedData := h.data hs ha
  hRm_grad_weight := by
    rcases hcase with hf | ⟨hφ, hc⟩
    · exact x.hRm_grad_weight_flat hf φ a _
    · exact x.hRm_grad_weight_spaceform A hc hs hφ a

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- The signed support variable in the flat theorem is smooth. -/
theorem Position.support_smooth (X : x.Position) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ X.support :=
  contMDiff_const.mul (fun z => nondeg_contMDiffAt_alongMap gN (x.hx_sm z) (X.smooth z) (x.hν_sm z))

/-- Theorem 1.1 for the signed support variable, in either signature. -/
theorem theorem_1_1 (X : x.Position) (h : x.SpeedLaw F p φ X.support A)
    (hflat : IsFlatMetric gN) {K : Set M} (hK : x.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 x.T)
    (hφ : ∀ y, ∀ t ∈ Ioo 0 x.T, x.σ * deriv φ (X.support (y,t)) ≤ 0)
    (hφ₂ : ∀ y, ∀ t ∈ Ioo 0 x.T, let r := X.support (y,t)
      0 ≤ realSgn (p * (p + 1)) * (((1 - p) / p) * (deriv φ r) ^ 2 + deriv (deriv φ) r * φ r))
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ)) :
    let P := hK.standardParam hs
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T),
      let Q := deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        p / ((p + 1) * t) * P.f y t
      if -1 < p then 0 ≤ Q else Q ≤ 0 :=
  (h.flow hs X.support_smooth (.inl hflat)).theorem_1_1_signed_support
    hflat hK hs X (fun _ _ => rfl) hφ hφ₂ hF

/-- Theorem 1.1 at p = −1, with the comparison directions obtained from (3.12). -/
theorem theorem_1_1_critical [Nonempty M]
    (h : x.SpeedLaw F (-1) (fun _ => 1) (fun _ => 0) A)
    (hflat : IsFlatMetric gN) {K : Set M} (hK : x.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 x.T)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < x.T) :
    let P := hK.standardParam hs
    let r₁ := fun y => P.ratio y (t := t₁) ⟨ht₁, ht₁₂.trans_lt ht₂⟩
    let r₂ := fun y => P.ratio y (t := t₂) ⟨ht₁.trans_le ht₁₂, ht₂⟩
    (ConcaveOn ℝ (posCone n) F.dualΦ → iSup r₂ ≤ iSup r₁) ∧
    (ConvexOn ℝ (posCone n) F.dualΦ → iInf r₁ ≤ iInf r₂) :=
  (h.flow hs contMDiff_const (.inl hflat)).theorem_1_1_standard_critical
    hflat hK hs rfl rfl ht₁ ht₁₂ ht₂

/-- Theorem 1.7 for the sphere and de Sitter space. The second case requires
the bound h ≤ g on every tangent space. -/
theorem theorem_1_7 [CompactSpace M]
    (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A) (hc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hσ : x.σ = 1 ∨ (x.σ = -1 ∧ ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y,
      x.h (y,t) v v ≤ x.gMetric t ht y v v)) {s : ℝ} (hs : s ∈ Ioo 0 x.T) :
    let P := x.standardParam s
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) + p / ((p + 1) * t) * P.f y t := by
  let L := h.flow hs contMDiff_const (.inr ⟨rfl, hc⟩)
  rcases hσ with hr | ⟨hl, hk⟩
  · exact L.theorem_1_7_i_standard (x.standardParam s) hc hr hp hp₁ rfl hF
  · exact L.theorem_1_7_ii_standard (x.standardParam s) hc hl hp hp₁ rfl hF hk

/-- The flat case without a support weight also applies on a flat quotient. -/
theorem theorem_1_1_flat (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A)
    (hflat : IsFlatMetric gN) {K : Set M} (hK : x.CompactRepresentatives K)
    {s : ℝ} (hs : s ∈ Ioo 0 x.T)
    (hF : (-1 < p ∧ ConcaveOn ℝ (posCone n) F.dualΦ) ∨
      (p < -1 ∧ ConvexOn ℝ (posCone n) F.dualΦ)) :
    let P := hK.standardParam hs
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T),
      let Q := deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) +
        p / ((p + 1) * t) * P.f y t
      if -1 < p then 0 ≤ Q else Q ≤ 0 := by
  refine (h.flow hs contMDiff_const (.inl hflat)).theorem_1_1_standard
    hflat hK hs (.inr rfl) ?_ ?_ hF
  · intro y t _
    change deriv (fun _ : ℝ => (1 : ℝ)) 0 ≤ 0
    simp
  · intro y t _
    simp [SpeedLaw.flow, SpeedLaw.data]

/-- Mean curvature is the trace of the Weingarten operator. -/
def meanCurvature (x : NormalStaticFlow I M gN) (y : M) (t : ℝ) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I y)
    { toFun := x.W (y,t), map_add' := x.W_add (y,t), map_smul' := x.W_smul (y,t) }

theorem mean_mono (κ : Fin n → ℝ) (hk : κ ∈ posCone n) (i : Fin n) :
    0 < fderiv ℝ (meanCurvatureOp n).Φ κ (Pi.single i 1) := by
  have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i)
    ((meanCurvatureOp n).gradOp_diagonal hk)
  simp only [meanCurvatureOp_gradOp, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at he
  exact he ▸ one_pos

/-- All operator and weight assumptions for a positive constant multiple of H. -/
def ofMeanCurvature (x : NormalStaticFlow I M gN) (hn : Module.finrank ℝ E = n)
    (hd : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = c * x.meanCurvature y t) :
    CurvatureSpeedFlow I M gN n where
  toNormalStaticFlow := x
  hn := hn
  F := meanCurvatureOp n
  hF_pos := fun _ h => meanCurvatureOp_pos hd h
  hF_mono := mean_mono
  hF_hom := by
    intro κ _ r _
    simp [meanCurvatureOp_Φ, Finset.mul_sum]
  p_exp := 1
  hp_ne := one_ne_zero
  φ := fun _ => 1
  hφ_sm := fun _ _ => contDiffAt_const
  s_fn := fun _ => 0
  hs_sm := contMDiff_const
  hφ_pos := fun _ _ => one_pos
  ψ := fun _ => c
  hψ_sm := contMDiff_const
  hψ_pos := fun _ => hc
  hf_eq := by
    intro y t ht B W
    rw [realSgn_pos_of_pos one_pos, one_mul, one_mul, meanCurvatureOp_val,
      Real.rpow_one, ← LinearMap.trace_eq_matrix_trace]
    exact hf y t ht
  hRm_grad_weight := x.hRm_grad_weight_const rfl (fun _ => 0) c

/-- Theorem 1.6. No condition on the contraction in footnote 8 is needed here. -/
theorem theorem_1_6 [CompactSpace M] {R : ℝ}
    (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = x.meanCurvature y t)
    (s : ℝ) :
    let P := x.standardParam s
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) -
        R / (n + 1 : ℝ) * P.f y t + 1 / (2 * t) * P.f y t :=
  (x.ofMeanCurvature hn hd one_pos (fun y t ht => by rw [one_mul, hf y t ht])).theorem_1_6_standard
    (x.standardParam s) he hσ rfl rfl rfl rfl

/-- Equation (5.7) with the time scale of the speed cH. -/
theorem theorem_5_4_constant {R c : ℝ}
    (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (hc : 0 < c)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = c * x.meanCurvature y t)
    {K : Set M} (hK : x.CompactRepresentatives K) :
    ∀ y, ∀ t ∈ Ioo 0 x.T, 0 ≤ t * (x.u y t - c * R / (n + 1 : ℝ)) + 1 / 2 :=
  (x.ofMeanCurvature hn hd hc hf).theorem_5_4_mcf_einstein
    he hK.compact hK.fundamental hσ rfl rfl rfl rfl

end HarnackFlows.NormalStaticFlow
