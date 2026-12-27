import HarnackFlows.Harnack.WeightedInitialGradient

/-!
# The minimum in the weighted Einstein estimate

The spatial gradient and the tangential component of the vertical gradient
have geometric values at the initial time. They determine the continuous
extension of the curvature correction to the compact set $M × [0,t]$.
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
  {n : ℕ} {R a b t : ℝ}

namespace Hypersurface
variable {D : Hypersurface I M gN} (B : UnitWeight gN) {q : M × ℝ}

/-- The correction with the tangential projection expanded in ambient
coordinates. The inverse of the second form also acts at time zero. -/
def closedRate (D : Hypersurface I M gN) (n : ℕ) (R : ℝ) (q : M × ℝ) : ℝ :=
  let Z := B.toParallelWeight.grad ⟨D.x q,D.ν q⟩
  let V := D.dx q (D.closedV q)
  let c := B.toParallelWeight.value ⟨D.x q,D.ν q⟩
  let K := nondegRm gN (D.x q) V Z (D.ν q) V -
    D.σ * gN (D.x q) Z (D.ν q) * nondegRm gN (D.x q) V (D.ν q) (D.ν q) V
  c * R / (n+1 : ℝ) - Real.sqrt (-(K / c)/2)

def closedRateInf (D : Hypersurface I M gN) (n : ℕ) (R t : ℝ) :=
  sInf (D.closedRate B n R '' (univ ×ˢ Icc 0 t))

namespace SmoothInitial

variable (hi : D.SmoothInitial)

section
omit [BoundarylessManifold I M]
include hi

lemma closedRate_eq (n : ℕ) (R : ℝ) (hq : q.2 ∈ Ioo 0 D.T) :
    D.closedRate B n R q = D.weightedRate B n R q := by
  let Z := B.toParallelWeight.grad ⟨D.x q,D.ν q⟩
  let V := D.dx q (D.V q.1 q.2)
  have he : nondegRm gN (D.x q) V Z (D.ν q) V -
      D.σ * gN (D.x q) Z (D.ν q) * nondegRm gN (D.x q) V (D.ν q) (D.ν q) V =
      nondegRm gN (D.x q) V (D.dx q (D.projection q Z)) (D.ν q) V := by
    rw [nondegRm_pair_symm, nondegRm_pair_symm gN _ _ (D.ν q),
      nondegRm_pair_symm gN _ _ (D.dx q (D.projection q Z))]
    conv_lhs => lhs; rw [D.decompose hq Z]
    unfold nondegRm
    rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_right]
  unfold closedRate
  rw [hi.closedV_eq hq]
  dsimp only
  rw [he]
  rfl

lemma closedRate_sqTime_continuous (n : ℕ) (R : ℝ) (hq : q.2 ^ 2 < D.T) :
    ContinuousAt (D.closedRate B n R ∘ sqTime) q := by
  let A := B.toParallelWeight
  have hs : (sqTime q).2 ∈ Ico 0 D.T := ⟨sq_nonneg _,hq⟩
  have hu : Transport.UnitVector gN ⟨D.x (sqTime q), D.ν (sqTime q)⟩ := by
    change |gN (D.x (sqTime q)) (D.ν (sqTime q)) (D.ν (sqTime q))| = 1
    rw [hi.unit (q := sqTime q) hs, ← Real.sqrt_sq_eq_abs, D.hσ, Real.sqrt_one]
  have hnn : gN (D.x (sqTime q)) (D.ν (sqTime q)) (D.ν (sqTime q)) ≠ 0 := by
    intro he
    change |gN (D.x (sqTime q)) (D.ν (sqTime q)) (D.ν (sqTime q))| = 1 at hu
    simp [he] at hu
  have hc : 0 < A.value ⟨D.x (sqTime q),D.ν (sqTime q)⟩ :=
    (B.value_eq hu).symm ▸ B.pos _ hu
  have hx := (hi.position_sm (q := sqTime q) hs).comp q (sqTime_sm (I := I) q)
  have hν := (hi.normal_sm (q := sqTime q) hs).comp q (sqTime_sm (I := I) q)
  have hA := ((A.smooth _ hnn).comp q hν).continuousAt
  have hZ : ContMDiffAt (I.prod 𝓘(ℝ)) IN.tangent ∞
      (fun r => TotalSpace.mk' EN (D.x (sqTime r))
        (A.grad ⟨D.x (sqTime r), D.ν (sqTime r)⟩)) q :=
    (A.grad_smooth ⟨D.x (sqTime q), D.ν (sqTime q)⟩ hnn).comp q hν
  have hV := hi.pushed_sqTime_sm hq
  have hpair := nondeg_contMDiffAt_alongMap gN hx hZ hν
  have hk := nondeg_contMDiffAt_Rm_alongMap gN hx hV hZ hν hV
  have hl := nondeg_contMDiffAt_Rm_alongMap gN hx hV hν hν hV
  have hK := (hk.sub (((contMDiffAt_const (c := D.σ)).mul hpair).mul hl)).continuousAt
  exact ((hA.mul continuousAt_const).div_const _).sub
    (((hK.div hA hc.ne').neg.div_const 2).sqrt)

lemma closedRate_continuous (n : ℕ) (R : ℝ) :
    ContinuousOn (D.closedRate B n R) (univ ×ˢ Ico 0 D.T) := by
  intro p hp
  let G := fun r : M × ℝ => (r.1,Real.sqrt r.2)
  have hg : Continuous G := continuous_fst.prodMk continuous_snd.sqrt
  have hs : (G p).2 ^ 2 < D.T := (Real.sq_sqrt hp.2.1).trans_lt hp.2.2
  have he (r : M × ℝ) (hr : r ∈ univ ×ˢ Ico 0 D.T) : sqTime (G r) = r :=
    Prod.ext rfl (Real.sq_sqrt hr.2.1)
  apply ((hi.closedRate_sqTime_continuous B n R hs).comp (f := G)
    hg.continuousAt).continuousWithinAt.congr
  · intro r hr
    exact congrArg (D.closedRate B n R) (he r hr).symm
  · exact congrArg (D.closedRate B n R) (he p hp).symm

variable [CompactSpace M]

/-- The uniform lower bound is attained on the closed slab. -/
theorem closedRateInf_attained (n : ℕ) (R : ℝ) (y : M) (ht : t ∈ Ioo 0 D.T) :
    ∃ z : M, ∃ s ∈ Icc 0 t, D.closedRateInf B n R t = D.closedRate B n R (z,s) ∧
      ∀ w : M, ∀ r ∈ Icc 0 t, D.closedRate B n R (z,s) ≤ D.closedRate B n R (w,r) := by
  have hc : ContinuousOn (D.closedRate B n R) (univ ×ˢ Icc 0 t) :=
    (hi.closedRate_continuous B n R).mono fun _ hp =>
      ⟨hp.1, hp.2.1,hp.2.2.trans_lt ht.2⟩
  have hk := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨p,hp,he⟩ := hk.sInf_mem (Set.Nonempty.image _
    ⟨(y,0),mem_univ _,left_mem_Icc.mpr ht.1.le⟩)
  refine ⟨p.1,p.2,hp.2,he.symm,?_⟩
  intro w r hr
  exact he.le.trans (csInf_le hk.bddBelow ⟨(w,r),⟨mem_univ _,hr⟩,rfl⟩)

/-- The closed minimum bounds the correction on the whole half-open slab. -/
theorem closedRateInf_le (n : ℕ) (R : ℝ) (ht : t ∈ Ioo 0 D.T)
    (z : M) (s : ℝ) (hs : s ∈ Ioc 0 t) :
    D.closedRateInf B n R t ≤ D.weightedRate B n R (z,s) := by
  obtain ⟨_,_,_,he,hmin⟩ := hi.closedRateInf_attained B n R z ht
  rw [← hi.closedRate_eq B n R (q := (z,s)) ⟨hs.1,hs.2.trans_lt ht.2⟩]
  exact he.le.trans (hmin z s ⟨hs.1.le,hs.2⟩)

/-- The minimum can be computed without using values at time zero. -/
theorem closedRateInf_eq (n : ℕ) (R : ℝ) (y : M) (ht : t ∈ Ioo 0 D.T) :
    D.closedRateInf B n R t = sInf (D.weightedRate B n R '' (univ ×ˢ Ioc 0 t)) := by
  let S := D.weightedRate B n R '' (univ ×ˢ Ioc 0 t)
  have hne : S.Nonempty :=
    Set.Nonempty.image _ ⟨(y,t),mem_univ _,right_mem_Ioc.mpr ht.1⟩
  have hb : D.closedRateInf B n R t ∈ lowerBounds S := by
    rintro _ ⟨⟨z,s⟩,hp,rfl⟩
    exact hi.closedRateInf_le B n R ht z s hp.2
  refine le_antisymm (le_csInf hne hb) ?_
  obtain ⟨z,s,hs,he,_⟩ := hi.closedRateInf_attained B n R y ht
  rw [he]
  have hl (r : ℝ) (hr : r ∈ Ioc 0 t) : sInf S ≤ D.closedRate B n R (z,r) := by
    rw [hi.closedRate_eq B n R (q := (z,r)) ⟨hr.1,hr.2.trans_lt ht.2⟩]
    exact csInf_le ⟨_,hb⟩ ⟨(z,r),⟨mem_univ _,hr⟩,rfl⟩
  rcases hs.1.eq_or_lt with he₀|hs₀
  · subst s
    have hc := hi.closedRate_continuous B n R (z,0) ⟨mem_univ _,le_rfl,D.hT⟩
    have hlim : Tendsto (fun r : ℝ => (z,r)) (𝓝[>] 0) (𝓝[univ ×ˢ Ico 0 D.T] (z,0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [Ioo_mem_nhdsGT D.hT] with r hr using ⟨mem_univ _, hr.1.le,hr.2⟩
    refine ge_of_tendsto (hc.tendsto.comp hlim) ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr using hl r ⟨hr.1,hr.2.le⟩
  · exact hl s ⟨hs₀,hs.2⟩

end
end SmoothInitial

variable [CompactSpace M]

/-- The weighted Einstein estimate in the original parametrization from
time zero, with the correction determined by the flow itself. -/
theorem theorem_5_4_weighted_from_zero (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (h : D.FlowsBy (D.weightedMean B)) (hi : D.SmoothInitial)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : D.σ = 1) (y : M) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t -
      D.closedRateInf B n R t * D.f y t + 1 / (2 * t) * D.f y t :=
  theorem_5_4_weighted_initial B hn hd h he hσ y ht (hi.closedRateInf_le B n R ht)

end Hypersurface
end HarnackFlows
