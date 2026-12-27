import HarnackFlows.Harnack.OpenStatic
import HarnackFlows.Harnack.WeightedInitial

/-!
# The Einstein estimate for (1.1) on an open time interval

As in Theorem 1.6, we assume that M is compact in Theorem 5.4.
The maximum principle applies on each closed time interval in (0,T).
For a constant weight the estimate follows by shifting the initial time.
For a variable parallel weight, the curvature correction is continuous
on each interior cylinder. We take its minimum on that cylinder.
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

namespace InteriorFamily

variable (x : InteriorFamily I M gN) (hx : x.NormalStatic)
  (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)

include hx hn hd in
/-- Theorem 5.4 with constant weight in the parametrization (1.1).
The factor c in the speed also multiplies the Einstein term. -/
theorem theorem_5_4_constant_static [CompactSpace M]
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : x.σ = 1)
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = c * x.meanCurvature y t)
    (y : M) (ht : t ∈ Ioo 0 x.T) :
    0 ≤ t * (x.u y t - c * R / (n + 1 : ℝ)) + 1 / 2 := by
  obtain ⟨d,htd,hd'⟩ := exists_between ht.2
  refine nonneg_of_shifted_nonneg ht.1 fun a ha hat => ?_
  have had := hat.trans htd
  obtain ⟨τ⟩ := TimeClamp.nonempty ha had.le hd'
  have hs : t-a ∈ Ioo 0 (d-a) := ⟨sub_pos.mpr hat,sub_lt_sub_right htd a⟩
  let L := x.staticSlab hx τ had
  have hf' : ∀ z, ∀ s ∈ Ioo 0 L.T, L.f z s = c * L.meanCurvature z s := by
    intro z s _
    change (x.onSlab τ had).f z s = c * (x.onSlab τ had).meanCurvature z s
    rw [x.onSlab_meanCurvature]
    exact hf z _ (τ.mem (a+s))
  have h := L.theorem_5_4_constant hn hd he hσ hc hf' L.compactRepresentatives_univ y _ hs
  rw [show L.u y (t-a) = x.u y (a+(t-a)) from x.staticSlab_u hx τ had y hs,
    add_sub_cancel] at h
  exact h

variable (B : UnitWeight gN)
  (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = B.value ⟨x.x (y,t),x.ν (y,t)⟩ * x.meanCurvature y t)

include hx in
/-- The correction in the normal-static labels is unchanged by the time shift. -/
theorem staticSlab_rate (τ : TimeClamp 0 a b x.T) (hab : a < b)
    (n : ℕ) (R : ℝ) (y : M) {s : ℝ} (hs : s ∈ Ioo 0 (b-a)) :
    (x.staticSlab hx τ hab).weightedRate B.toParallelWeight n R (y,s) =
      x.weightedRate B n R (y,a+s) := by
  rw [← x.rate_onSlab B τ hab n R y (Ioo_subset_Icc_self hs)]
  unfold NormalStaticFlow.weightedRate
  rw [(x.staticSlab hx τ hab).contraction_eq B.toParallelWeight (p := (y,s)) hs]
  rfl

include hx hn hd hf in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
theorem staticSlab_weightedLaw (τ : TimeClamp 0 a b x.T) (hab : a < b) :
    (x.staticSlab hx τ hab).SpeedLaw (meanCurvatureOp n) 1 (fun _ => 1) (fun _ => 0)
      B.toParallelWeight :=
  NormalStaticFlow.weightedMeanLaw B hn hd (x.weighted_slab_law B hf τ hab)

include hx hn hd hf in
theorem staticRate_continuous (R : ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 x.T) :
    ContinuousAt (x.weightedRate B n R) p := by
  obtain ⟨c,hc,hcp⟩ := exists_between hp.1
  obtain ⟨d,hpd,hd'⟩ := exists_between hp.2
  have hcd := hcp.trans hpd
  obtain ⟨τ⟩ := TimeClamp.nonempty hc hcd.le hd'
  let G := fun q : M × ℝ => (q.1,q.2-c)
  have he := NormalStaticFlow.weightedRate_continuous
    (x.staticSlab_weightedLaw hx hn hd B hf τ hcd) R (p := G p)
      ⟨sub_nonneg.mpr hcp.le,sub_lt_sub_right hpd c⟩
  have hg : Continuous G := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  apply (he.comp (f := G) hg.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem
    (show p.2 ∈ Ioo c d from ⟨hcp,hpd⟩))] with q hq
  have hs : q.2-c ∈ Ioo 0 (d-c) := ⟨sub_pos.mpr hq.1,sub_lt_sub_right hq.2 c⟩
  simpa only [add_sub_cancel,Function.comp_apply,G,Prod.mk.eta] using
    (x.staticSlab_rate hx B τ hcd n R q.1 hs).symm

def rateInf (n : ℕ) (R a b : ℝ) :=
  sInf (x.weightedRate B n R '' (univ ×ˢ Icc a b))

variable [CompactSpace M]

include hx hn hd hf in
theorem staticRateInf_attained (R : ℝ) (y : M) (ha : 0 < a) (hab : a ≤ b) (hb : b < x.T) :
    ∃ z : M, ∃ s ∈ Icc a b, x.rateInf B n R a b = x.weightedRate B n R (z,s) ∧
      ∀ w : M, ∀ r ∈ Icc a b, x.weightedRate B n R (z,s) ≤ x.weightedRate B n R (w,r) := by
  have hc : ContinuousOn (x.weightedRate B n R) (univ ×ˢ Icc a b) :=
    fun p hp => (x.staticRate_continuous hx hn hd B hf R p
      ⟨ha.trans_le hp.2.1,hp.2.2.trans_lt hb⟩).continuousWithinAt
  have hk := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨p,hp,he⟩ := hk.sInf_mem (Set.Nonempty.image _
    ⟨(y,a),mem_univ _,left_mem_Icc.mpr hab⟩)
  refine ⟨p.1,p.2,hp.2,he.symm,?_⟩
  intro w r hr
  exact he.le.trans (csInf_le hk.bddBelow ⟨(w,r),⟨mem_univ _,hr⟩,rfl⟩)

include hx hn hd hf in
theorem static_weighted_estimate (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ha : 0 < a) (hat : a < t) (ht : t < x.T) {β : ℝ}
    (hβ : ∀ z, ∀ s ∈ Ioc a t, β ≤ x.weightedRate B n R (z,s)) :
    0 ≤ (t-a) * (x.u y t - β) + 1/2 := by
  obtain ⟨d,htd,hd'⟩ := exists_between ht
  have had := hat.trans htd
  obtain ⟨τ⟩ := TimeClamp.nonempty ha had.le hd'
  have hs : t-a ∈ Ioo 0 (d-a) := ⟨sub_pos.mpr hat,sub_lt_sub_right htd a⟩
  let L := x.staticSlab hx τ had
  have h := NormalStaticFlow.weighted_harnack_of_lower_bound
    (x.staticSlab_weightedLaw hx hn hd B hf τ had) L.compactRepresentatives_univ
    he hσ y hs (β := β) (by
      intro z _ s h
      rw [x.staticSlab_rate hx B τ had n R z ⟨h.1,h.2.trans_lt hs.2⟩]
      exact hβ z _ ⟨by linarith [h.1],by linarith [h.2]⟩)
  rw [x.staticSlab_u hx τ had y hs,add_sub_cancel] at h
  exact h

include hx hn hd hf in
/-- The corrected (5.7) for a parallel weight on every interior time interval. -/
theorem theorem_5_4_weighted_static (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ha : 0 < a) (hat : a < t) (ht : t < x.T) :
    0 ≤ (t-a) * (x.u y t - x.rateInf B n R a t) + 1/2 := by
  obtain ⟨_,_,_,heq,hmin⟩ := x.staticRateInf_attained hx hn hd B hf R y ha hat.le ht
  exact x.static_weighted_estimate hx hn hd B hf he hσ y ha hat ht
    (fun z s hs => heq.le.trans (hmin z s ⟨hs.1.le,hs.2⟩))

include hx hn hd hf in
theorem theorem_5_4_weighted_static_initial (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ht : t ∈ Ioo 0 x.T) {β : ℝ}
    (hβ : ∀ z, ∀ s ∈ Ioc 0 t, β ≤ x.weightedRate B n R (z,s)) :
    0 ≤ t * (x.u y t - β) + 1/2 := by
  refine nonneg_of_shifted_nonneg ht.1 fun a ha hat => ?_
  exact x.static_weighted_estimate hx hn hd B hf he hσ y ha hat ht.2
    (fun z s hs => hβ z s ⟨ha.trans hs.1,hs.2⟩)

end InteriorFamily

namespace Hypersurface

variable {D : Hypersurface I M gN} {f : M → ℝ → ℝ}

/-- The full velocity in (1.1), with the gradient formed from the normal speed. -/
def StaticBy (D : Hypersurface I M gN) (f : M → ℝ → ℝ) : Prop :=
  ∀ q : M × ℝ, q.2 ∈ Ioo 0 D.T →
    D.velocity q = (-D.σ * f q.1 q.2) • D.ν q - D.dx q (D.V q.1 q.2)

omit [BoundarylessManifold I M] in
theorem StaticBy.scalar (h : D.StaticBy f) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    D.f y t = f y t := by
  let q := (y,t)
  have ho : gN (D.x q) (D.dx q (D.V y t)) (D.ν q) = 0 :=
    (nondeg_symm gN _ _ _).trans (D.hν_orth q ht _)
  change -gN (D.x q) (D.velocity q) (D.ν q) = _
  rw [h q ht,map_sub,FunLike.coe_sub,Pi.sub_apply,ho,sub_zero,
    map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,D.hν_unit q ht]
  change -(-D.σ * f y t * D.σ) = _
  linear_combination f y t * D.hσ

omit [BoundarylessManifold I M] in
theorem StaticBy.normalStatic (h : D.StaticBy f) (hne : D.RegularSpeed) :
    (D.toInterior hne).NormalStatic := by
  intro q hq
  change D.velocity q = (-D.σ * D.f q.1 q.2) • D.ν q - D.dx q (D.V q.1 q.2)
  rw [h.scalar q.1 q.2 hq]
  exact h q hq

/-- The constant-weight estimate for (1.1) starting from the immersion. -/
theorem theorem_5_4_constant_static [CompactSpace M]
    (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : D.σ = 1)
    {c : ℝ} (hc : 0 < c) (h : D.StaticBy (fun y r => c * D.mean y r))
    (y : M) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ t * (deriv (D.f y) t / D.f y t - c * R / (n + 1 : ℝ)) + 1/2 := by
  have hnz : D.RegularSpeed := by
    intro z s hs
    rw [h.scalar z s hs]
    exact (mul_pos hc (D.mean_pos (q := (z,s)) hn hd hs)).ne'
  exact (D.toInterior hnz).theorem_5_4_constant_static (h.normalStatic hnz) hn hd he hσ hc
    h.scalar y ht

variable (B : UnitWeight gN) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
  (h : D.StaticBy (D.weightedMean B))

include hn hd h in
omit [BoundarylessManifold I M] in
theorem static_weighted_regular : D.RegularSpeed := by
  intro z s hs
  rw [h.scalar z s hs]
  have hu : Transport.UnitVector gN ⟨D.x (z,s),D.ν (z,s)⟩ := by
    change |gN (D.x (z,s)) (D.ν (z,s)) (D.ν (z,s))| = 1
    rw [D.hν_unit (z,s) hs, ← Real.sqrt_sq_eq_abs, D.hσ, Real.sqrt_one]
  exact (mul_pos (B.pos _ hu) (D.mean_pos (q := (z,s)) hn hd hs)).ne'

include hn hd h in
/-- The corrected estimate for (1.1) on an interior interval, in terms of
the immersion and its normal. -/
theorem theorem_5_4_weighted_static [CompactSpace M]
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : D.σ = 1) (y : M) (ha : 0 < a) (hat : a < t) (ht : t < D.T) :
    0 ≤ (t-a) * (deriv (D.f y) t / D.f y t - D.rateInf B n R a t) + 1/2 := by
  have hnz := static_weighted_regular B hn hd h
  exact (D.toInterior hnz).theorem_5_4_weighted_static (h.normalStatic hnz)
    hn hd B h.scalar he hσ y ha hat ht

include hn hd h in
/-- The weighted estimate in (1.1) from time zero. The initial geometric data
determine the lower bound without a separate assumption on the correction. -/
theorem theorem_5_4_weighted_static_from_zero [CompactSpace M]
    (hi : D.SmoothInitial)
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n) (hσ : D.σ = 1)
    (y : M) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ t * (deriv (D.f y) t / D.f y t - D.closedRateInf B n R t) + 1/2 := by
  have hnz := static_weighted_regular B hn hd h
  exact (D.toInterior hnz).theorem_5_4_weighted_static_initial (h.normalStatic hnz)
    hn hd B h.scalar he hσ y ht (hi.closedRateInf_le B n R ht)

end Hypersurface

end HarnackFlows
