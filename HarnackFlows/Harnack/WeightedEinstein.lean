import HarnackFlows.Harnack.WeightedMinimum
import HarnackFlows.Harnack.Paper

/-!
# Anisotropic mean curvature flow in an Einstein manifold

The curvature term in the general evolution equation is continuous
on each compact time interval, including the initial time. Its negative part
enters the constant in the Harnack inequality. When the contraction
vanishes this recovers the infimum of $ψ\bar R/(n+1)$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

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

variable {n : ℕ} (x : NormalStaticFlow I M gN) (A : ParallelWeight gN)

private theorem extend_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hc : ContinuousAt f a) (hf : ∀ s ∈ Ioo a b, f s = d) : f a = d :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hab] with s hs using (hf s hs).symm))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem normal_nonnull_Ico {p : M × ℝ} (hp : p.2 ∈ Ico 0 x.T) :
    gN (x.x p) (x.ν p) (x.ν p) ≠ 0 := by
  have he : gN (x.x p) (x.ν p) (x.ν p) = x.σ := by
    refine extend_right (f := fun s => gN (x.x (p.1,s)) (x.ν (p.1,s)) (x.ν (p.1,s)))
      hp.2 ?_ (fun s hs => x.hν_unit _ ⟨hp.1.trans_lt hs.1, hs.2⟩)
    exact (nondeg_contMDiffAt_alongMap gN (x.hx_sm p) (x.hν_sm p) (x.hν_sm p)).continuousAt.comp
      (f := fun s => (p.1,s)) (continuousAt_const.prodMk continuousAt_id)
  rw [he]
  intro hh
  have hh' := x.hσ
  rw [hh] at hh'
  norm_num at hh'

/-- The tangential projection is written in ambient coordinates, so the
expression at time zero does not require the inverse shape operator. -/
def contraction (p : M × ℝ) :=
  nondegRm gN (x.x p) (x.xdot p) (x.verticalGrad A p) (x.ν p) (x.xdot p) -
    x.σ * gN (x.x p) (x.verticalGrad A p) (x.ν p) *
      nondegRm gN (x.x p) (x.xdot p) (x.ν p) (x.ν p) (x.xdot p)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem contraction_projected {p : M × ℝ} (hp : p.2 ∈ Ioo 0 x.T) :
    x.contraction A p = nondegRm gN (x.x p) (x.xdot p)
      (x.dx p (x.tanProj p (x.verticalGrad A p))) (x.ν p) (x.xdot p) := by
  have hd : x.verticalGrad A p = x.dx p (x.tanProj p (x.verticalGrad A p)) +
      (x.σ * gN (x.x p) (x.verticalGrad A p) (x.ν p)) • x.ν p :=
    x.htanProj_decomp p hp _
  unfold contraction
  rw [nondegRm_pair_symm, nondegRm_pair_symm gN _ _ (x.ν p),
    nondegRm_pair_symm gN _ _ (x.dx p _)]
  conv_lhs => lhs; rw [hd]
  unfold nondegRm
  rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_right]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem contraction_smooth {p : M × ℝ} (hp : p.2 ∈ Ico 0 x.T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (x.contraction A) p := by
  have hz : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun q => TotalSpace.mk' EN (x.x q) (x.verticalGrad A q)) p :=
    (A.grad_smooth ⟨x.x p, x.ν p⟩ (x.normal_nonnull_Ico hp)).comp p (x.hν_sm p)
  have hc := nondeg_contMDiffAt_alongMap gN (x.hx_sm p) hz (x.hν_sm p)
  have hu := nondeg_contMDiffAt_Rm_alongMap gN (x.hx_sm p) (x.contMDiff_xdot p)
    hz (x.hν_sm p) (x.contMDiff_xdot p)
  have hv := nondeg_contMDiffAt_Rm_alongMap gN (x.hx_sm p) (x.contMDiff_xdot p)
    (x.hν_sm p) (x.hν_sm p) (x.contMDiff_xdot p)
  exact hu.sub (((contMDiffAt_const (c := x.σ)).mul hc).mul hv)

theorem contraction_eq {p : M × ℝ} (hp : p.2 ∈ Ioo 0 x.T) :
    let V := x.dx p (x.V_field p.1 p.2)
    x.contraction A p = nondegRm gN (x.x p) V
      (x.dx p (x.tanProj p (x.verticalGrad A p))) (x.ν p) V := by
  have hh := x.Rm_grad_normalWeight_eq A hp
  dsimp only at hh
  rw [x.normalWeight_WInv_grad A hp] at hh
  rw [x.contraction_projected A hp]
  exact hh

def weightedRate (n : ℕ) (R : ℝ) (p : M × ℝ) : ℝ :=
  let c := x.normalWeight A p.2 p.1
  c * R / (n+1 : ℝ) - Real.sqrt (-(x.contraction A p / c)/2)

variable {x A}
  (h : x.SpeedLaw (meanCurvatureOp n) 1 (fun _ => 1) (fun _ => 0) A)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem normalWeight_continuous {p : M × ℝ} (hp : p.2 ∈ Ico 0 x.T) :
    ContinuousAt (fun q : M × ℝ => x.normalWeight A q.2 q.1) p :=
  ((A.smooth ⟨x.x p,x.ν p⟩ (x.normal_nonnull_Ico hp)).comp p (x.hν_sm p)).continuousAt

omit [BoundarylessManifold I M] in
theorem normalWeight_time_eq_Ico {t s : ℝ} (ht : t ∈ Ico 0 x.T) (hs : s ∈ Ioo 0 x.T) :
    x.normalWeight A t = x.normalWeight A s := by
  funext y
  refine extend_right (f := fun r => x.normalWeight A r y) ht.2 ?_
    (fun r hr => congrFun (x.normalWeight_time_eq A ⟨ht.1.trans_lt hr.1,hr.2⟩ hs) y)
  exact (normalWeight_continuous (x := x) (A := A) (p := (y,t)) ht).comp
    (f := fun r => (y,r)) (continuousAt_const.prodMk continuousAt_id)

include h in
omit [BoundarylessManifold I M] in
theorem weightedRate_continuous (R : ℝ) {p : M × ℝ} (hp : p.2 ∈ Ico 0 x.T) :
    ContinuousAt (x.weightedRate A n R) p := by
  have hc := normalWeight_continuous (x := x) (A := A) hp
  have he := (x.contraction_smooth A hp).continuousAt
  have hpos : 0 < x.normalWeight A p.2 p.1 := by
    obtain ⟨s,hs⟩ := exists_between x.hT
    rw [normalWeight_time_eq_Ico hp hs]
    exact h.weight_pos _ _ hs
  exact ((hc.mul continuousAt_const).div_const _).sub
    (((he.div hc hpos.ne').neg.div_const 2).sqrt)

theorem speedData_rate {a : ℝ} (ha : a ∈ Ioo 0 x.T) (R : ℝ) {p : M × ℝ}
    (hp : p.2 ∈ Ioo 0 x.T) :
    (h.data ha contMDiff_const).correctedRate R (p := p) hp = x.weightedRate A n R p := by
  unfold SpeedData.correctedRate SpeedData.weightCurvature weightedRate
  simp only [SpeedLaw.data,one_mul,x.normalWeight_time_eq A ha hp,
    x.normalWeight_WInv_grad A hp]
  rw [x.contraction_projected A hp]

def rateInf (x : NormalStaticFlow I M gN) (A : ParallelWeight gN) (n : ℕ)
    (K : Set M) (R a b : ℝ) : ℝ := sInf (x.weightedRate A n R '' (K ×ˢ Icc a b))

variable {K : Set M} {R a b : ℝ}

include h in
omit [BoundarylessManifold I M] in
theorem rateInf_le (hK : IsCompact K) (ha : 0 ≤ a) (hb : b < x.T) {y : M} (hy : y ∈ K) {s : ℝ} (hs : s ∈ Icc a b) :
    x.rateInf A n K R a b ≤ x.weightedRate A n R (y,s) := by
  have hc : ContinuousOn (x.weightedRate A n R) (K ×ˢ Icc a b) :=
    fun p hp => (weightedRate_continuous h R (p := p)
      ⟨ha.trans hp.2.1,hp.2.2.trans_lt hb⟩).continuousWithinAt
  have hk := (hK.prod isCompact_Icc).image_of_continuousOn hc
  exact csInf_le hk.bddBelow ⟨(y,s),⟨hy,hs⟩,rfl⟩

include h in
omit [BoundarylessManifold I M] in
theorem rateInf_attained (hK : IsCompact K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < x.T) (h₀ : K.Nonempty) :
    ∃ z ∈ K, ∃ s ∈ Icc a b, x.rateInf A n K R a b = x.weightedRate A n R (z,s) := by
  have hc : ContinuousOn (x.weightedRate A n R) (K ×ˢ Icc a b) :=
    fun p hp => (weightedRate_continuous h R (p := p)
      ⟨ha.trans hp.2.1,hp.2.2.trans_lt hb⟩).continuousWithinAt
  have hk := (hK.prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨y,hy⟩ := h₀
  obtain ⟨p,hp,he⟩ := hk.sInf_mem (Set.Nonempty.image _
    ⟨(y,a),hy,left_mem_Icc.mpr hab⟩)
  exact ⟨p.1,hp.1,p.2,hp.2,he.symm⟩

include h in
/-- The weighted estimate over an interior interval. The only restrictions
on the weight are the ones in the geometric speed law. -/
theorem weighted_harnack_interval (hK : x.CompactRepresentatives K)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (ha : 0 < a) (hab : a < b) (hb : b < x.T) (y : M) :
    0 ≤ (b-a) * (x.u y b - x.rateInf A n K R a b) + 1/2 := by
  have h₀ : a ∈ Ioo 0 x.T := ⟨ha,hab.trans hb⟩
  apply (h.data h₀ contMDiff_const).weighted_interval he hK.compact hK.fundamental
    hσ rfl rfl rfl ha hab ⟨ha.trans hab,hb⟩ _ y
  intro z hz s hs ht
  rw [speedData_rate h h₀ R (p := (z,s)) ht]
  exact rateInf_le h hK.compact ha.le hb hz hs

include h in
theorem weighted_harnack_of_lower_bound (hK : x.CompactRepresentatives K)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ht : b ∈ Ioo 0 x.T) {β : ℝ}
    (hβ : ∀ z ∈ K, ∀ s ∈ Ioc 0 b, β ≤ x.weightedRate A n R (z,s)) :
    0 ≤ b * (x.u y b - β) + 1/2 := by
  refine nonneg_of_shifted_nonneg ht.1 fun ε hε hεb => ?_
  apply (h.data ht contMDiff_const).weighted_interval he hK.compact hK.fundamental
    hσ rfl rfl rfl hε hεb ht _ y
  intro z hz s hs hu
  rw [speedData_rate h ht R (p := (z,s)) hu]
  exact hβ z hz s ⟨hε.trans_le hs.1,hs.2⟩

include h in
/-- The estimate up to the initial time. The constant is the minimum over
the entire closed cylinder of the corrected rate. -/
theorem weighted_harnack (hK : x.CompactRepresentatives K)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ht : b ∈ Ioo 0 x.T) :
    0 ≤ b * (x.u y b - x.rateInf A n K R 0 b) + 1/2 :=
  weighted_harnack_of_lower_bound h hK he hσ y ht fun _ hz _ hs =>
    rateInf_le h hK.compact le_rfl ht.2 hz ⟨hs.1.le,hs.2⟩

section Unit

variable (B : UnitWeight gN) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
  (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = B.value ⟨x.x (y,t),x.ν (y,t)⟩ * x.meanCurvature y t)

include hn hd hf in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem weightedMeanLaw :
    x.SpeedLaw (meanCurvatureOp n) 1 (fun _ => 1) (fun _ => 0) B.toParallelWeight := by
  have hu (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
      Transport.UnitVector gN ⟨x.x (y,t),x.ν (y,t)⟩ := by
    change |gN (x.x (y,t)) (x.ν (y,t)) (x.ν (y,t))| = 1
    rw [x.hν_unit (y,t) ht, ← Real.sqrt_sq_eq_abs, x.hσ, Real.sqrt_one]
  refine ⟨hn, fun _ hk => meanCurvatureOp_pos hd hk, mean_mono, ?_, one_ne_zero,
    fun _ _ => contDiffAt_const, fun _ _ => one_pos, fun y t ht => B.positive (hu y t ht), ?_⟩
  · intro κ _ r _
    simp [meanCurvatureOp_Φ, Finset.mul_sum]
  intro y t ht e κ _ hw
  let W : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
    { toFun := x.W (y,t), map_add' := x.W_add (y,t), map_smul' := x.W_smul (y,t) }
  rw [realSgn_pos_of_pos one_pos, one_mul, one_mul, Real.rpow_one, normalWeight,
    B.value_eq (hu y t ht), ← (meanCurvatureOp n).spectral_value W e e κ hw,
    meanCurvatureOp_val, ← LinearMap.trace_eq_matrix_trace]
  exact hf y t ht

include hn hd hf in
/-- The weighted version of (5.7) with the full term from the evolution
of a parallel weight. The velocity is given in (1.1). -/
theorem theorem_5_4_weighted (hK : x.CompactRepresentatives K)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ t * (x.u y t - x.rateInf B.toParallelWeight n K R 0 t) + 1/2 :=
  weighted_harnack (weightedMeanLaw B hn hd hf) hK he hσ y ht

include hn hd hf in
/-- The same estimate in the parametrization (1.2), by (1.3). -/
theorem theorem_5_4_weighted_standard (hK : x.CompactRepresentatives K)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    {s : ℝ} (hs : s ∈ Ioo 0 x.T) :
    let P := hK.standardParam hs
    ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T),
      0 ≤ deriv (P.f y) t - P.b y ht (P.df y t) (P.df y t) -
        x.rateInf B.toParallelWeight n K R 0 t * P.f y t + 1 / (2 * t) * P.f y t := by
  intro P y t ht
  have hp : 0 < P.f y t :=
    ((weightedMeanLaw B hn hd hf).data ht contMDiff_const).f_pos_of_p_pos
      (y := P.φ t y) ht one_pos
  have hh := theorem_5_4_weighted B hn hd hf hK he hσ (P.φ t y) t ht
  rw [← P.eq_1_3 y ht, StandardParam.ratio] at hh
  refine (div_nonneg (mul_nonneg hh hp.le) ht.1.le).trans (le_of_eq ?_)
  field_simp [hp.ne', ht.1.ne']

end Unit

end HarnackFlows.NormalStaticFlow
