import HarnackFlows.Harnack.WeightedEinstein
import HarnackFlows.Harnack.Geometric

/-!
# Weighted mean curvature in the original parametrization

We evaluate the curvature contraction on the tangential vectors
$x_* V$ and the tangential part of the vertical gradient. This gives
the same correction before and after the change of labels (1.3).
We work on arbitrary interior time intervals and pass to the limit
at the left endpoint when there is a uniform lower bound.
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

/-- The correction in (5.7) as a function of the normal, the tangential
velocity and the tangential part of the vertical gradient. -/
def einsteinRate (B : UnitWeight gN) (n : ℕ) (R : ℝ)
    (z : N) (ν V Z : TangentSpace IN z) : ℝ :=
  let c := B.toParallelWeight.value ⟨z,ν⟩
  c * R / (n+1 : ℝ) - Real.sqrt (-(nondegRm gN z V Z ν V / c)/2)

namespace SpacelikeFamily

variable (x : SpacelikeFamily I M gN) (B : UnitWeight gN)

def weightedRate (n : ℕ) (R : ℝ) (p : M × ℝ) : ℝ :=
  einsteinRate B n R (x.x p) (x.ν p) (x.dx p (x.V_field p.1 p.2))
    (x.dx p (x.tanProj p (B.toParallelWeight.grad ⟨x.x p,x.ν p⟩)))

variable [CompactSpace M]

theorem rate_back (hx : x.Standard) (s : ℝ) (n : ℕ) (R : ℝ) (p : M × ℝ)
    (hp : p.2 ∈ Ioo 0 x.T) :
    (x.asNormal s hx).weightedRate B.toParallelWeight n R p =
      x.weightedRate B n R (x.backGraph s p) := by
  let L := x.asNormal s hx
  have he (v : TangentSpace I (x.backGraph s p).1) :
      L.dx p ((x.dBackLabels s p.1 p.2).symm v) = x.dx (x.backGraph s p) v := by
    exact (x.back_dx s p _).trans (congrArg (x.dx (x.backGraph s p))
      ((x.dBackLabels s p.1 p.2).apply_symm_apply v))
  unfold NormalStaticFlow.weightedRate
  rw [L.contraction_eq B.toParallelWeight hp]
  change einsteinRate B n R (L.x p) (L.ν p)
    (L.dx p ((x.dBackLabels s p.1 p.2).symm (x.V_field (x.backGraph s p).1 p.2)))
    (L.dx p ((x.dBackLabels s p.1 p.2).symm
      (x.tanProj (x.backGraph s p) (L.verticalGrad B.toParallelWeight p)))) = _
  rw [he, he]
  rfl

variable (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
  (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = B.value ⟨x.x (y,t),x.ν (y,t)⟩ * x.meanCurvature y t)

include hn hd hf in
omit [T2Space N] in
theorem weighted_back (hx : x.Standard) :
    (x.asNormal 0 hx).SpeedLaw (meanCurvatureOp n) 1 (fun _ => 1) (fun _ => 0)
      B.toParallelWeight := by
  apply NormalStaticFlow.weightedMeanLaw B hn hd
  intro z s hs
  rw [x.meanCurvature_back]
  exact hf _ _ hs

include hx hn hd hf in
theorem weightedRate_continuous (R : ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 x.T) :
    ContinuousAt (x.weightedRate B n R) p := by
  let G := fun q : M × ℝ => ((x.backLabels 0 q.2).symm q.1,q.2)
  have hc : Continuous G := ((x.backLabels_symm_smooth 0).continuous.prodMk continuous_snd)
  have hs := NormalStaticFlow.weightedRate_continuous (x.weighted_back B hn hd hf hx)
    R (p := G p) ⟨hp.1.le,hp.2⟩
  apply (hs.comp (f := G) hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem hp)] with q hq
  have he : x.backGraph 0 (G q) = q := Prod.ext ((x.backLabels 0 q.2).apply_symm_apply _) rfl
  exact ((x.rate_back B hx 0 n R (G q) hq).trans (congrArg _ he)).symm

include hx hn hd hf in
theorem weighted_deriv (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ht : t ∈ Ioo 0 x.T) {β : ℝ}
    (hβ : ∀ z, ∀ s ∈ Ioc 0 t, β ≤ x.weightedRate B n R (z,s)) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
      β * x.f y t + 1 / (2 * t) * x.f y t := by
  let L := x.asNormal 0 hx
  obtain ⟨z, rfl⟩ := (x.backLabels 0 t).surjective y
  have hL := x.weighted_back B hn hd hf hx
  have h : 0 ≤ t * (L.u z t - β) + 1/2 := by
    refine NormalStaticFlow.weighted_harnack_of_lower_bound hL L.compactRepresentatives_univ
      he hσ z ht ?_
    intro w _ s hs
    rw [x.rate_back B hx 0 n R (w,s) ⟨hs.1, hs.2.trans_lt ht.2⟩]
    exact hβ _ _ hs
  have hp : 0 < L.f z t := (hL.data ht contMDiff_const).f_pos_of_p_pos (y := z) ht one_pos
  have hb : 0 ≤ deriv (L.f z) t - β * L.f z t + 1 / (2 * t) * L.f z t := by
    refine (div_nonneg (mul_nonneg h hp.le) ht.1.le).trans (le_of_eq ?_)
    unfold NormalStaticFlow.u
    field_simp [hp.ne', ht.1.ne']
  rw [x.speed_back 0 hx z ht] at hb
  exact hb

end SpacelikeFamily

namespace InteriorFamily

variable (x : InteriorFamily I M gN) (B : UnitWeight gN)

def weightedRate (n : ℕ) (R : ℝ) (p : M × ℝ) : ℝ :=
  einsteinRate B n R (x.x p) (x.ν p) (x.dx p (x.V_field p.1 p.2))
    (x.dx p (x.tanProj p (B.toParallelWeight.grad ⟨x.x p,x.ν p⟩)))

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem rate_onSlab (τ : TimeClamp 0 a b x.T) (hab : a < b)
    (n : ℕ) (R : ℝ) (y : M) {s : ℝ} (hs : s ∈ Icc 0 (b-a)) :
    (x.onSlab τ hab).weightedRate B n R (y,s) = x.weightedRate B n R (y,a+s) := by
  have he : x.slabMap τ (y,s) = (y,a+s) :=
    Prod.ext rfl (τ.eq ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩)
  refine Eq.trans ?_ (congrArg (x.weightedRate B n R) he)
  exact congrArg₂ (einsteinRate B n R (x.x (x.slabMap τ (y,s))) (x.ν (x.slabMap τ (y,s))))
    (x.slab_dx τ (y,s) _) (x.slab_dx τ (y,s) _)

variable [CompactSpace M] (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
  (hf : ∀ y, ∀ t ∈ Ioo 0 x.T, x.f y t = B.value ⟨x.x (y,t),x.ν (y,t)⟩ * x.meanCurvature y t)

include hf in
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] [CompactSpace M] in
theorem weighted_slab_law (τ : TimeClamp 0 a b x.T) (hab : a < b) :
    let L := x.onSlab τ hab
    ∀ z, ∀ r ∈ Ioo 0 L.T,
      L.f z r = B.value ⟨L.x (z,r),L.ν (z,r)⟩ * L.meanCurvature z r := by
  intro L z s _
  rw [x.onSlab_meanCurvature]
  exact hf z _ (τ.mem (a + s))

include hx hn hd hf in
theorem weightedRate_continuous (R : ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 x.T) :
    ContinuousAt (x.weightedRate B n R) p := by
  obtain ⟨c,hc,hcp⟩ := exists_between hp.1
  obtain ⟨d,hpd,hd'⟩ := exists_between hp.2
  have hcd := hcp.trans hpd
  obtain ⟨τ⟩ := TimeClamp.nonempty hc hcd.le hd'
  have he := (x.onSlab τ hcd).weightedRate_continuous B (x.standard_onSlab τ hcd hx)
    hn hd (x.weighted_slab_law B hf τ hcd) R (p.1,p.2-c)
    ⟨sub_pos.mpr hcp, sub_lt_sub_right hpd c⟩
  let G := fun q : M × ℝ => (q.1,q.2-c)
  have hg : Continuous G := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  apply (he.comp (f := G) hg.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem
    (show p.2 ∈ Ioo c d from ⟨hcp,hpd⟩))] with q hq
  have hs : q.2-c ∈ Icc 0 (d-c) := ⟨sub_nonneg.mpr hq.1.le, sub_le_sub_right hq.2.le c⟩
  simpa only [add_sub_cancel, Function.comp_apply, G, Prod.mk.eta] using (x.rate_onSlab B τ hcd n R q.1 hs).symm

include hx hn hd hf in
theorem weighted_deriv (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ha : 0 < a) (hat : a < t) (ht : t < x.T) {β : ℝ}
    (hβ : ∀ z, ∀ s ∈ Ioc a t, β ≤ x.weightedRate B n R (z,s)) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
      β * x.f y t + 1 / (2 * (t-a)) * x.f y t := by
  obtain ⟨d,htd,hd'⟩ := exists_between ht
  have had := hat.trans htd
  obtain ⟨τ⟩ := TimeClamp.nonempty ha had.le hd'
  have hs : t-a ∈ Ioo 0 (d-a) := ⟨sub_pos.mpr hat, sub_lt_sub_right htd a⟩
  have hb := (x.onSlab τ had).weighted_deriv B (x.standard_onSlab τ had hx)
    hn hd (x.weighted_slab_law B hf τ had) he hσ y (t := t-a) hs (β := β) (by
      intro z s h
      rw [x.rate_onSlab B τ had n R z ⟨h.1.le, h.2.trans hs.2.le⟩]
      exact hβ z _ ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hc : t-a ∈ Icc 0 (d-a) := ⟨hs.1.le,hs.2.le⟩
  rw [x.onSlab_deriv τ had y hc, x.onSlab_f τ had y hc, x.onSlab_h τ had] at hb
  have heq : τ.time (a + (t - a)) = t := by
    rw [add_sub_cancel, τ.eq ⟨hat.le,htd.le⟩]
  have hgrad := congrArg (fun r => x.h (y,r) (x.V_field y r) (x.V_field y r)) heq
  erw [hgrad] at hb
  simpa only [add_sub_cancel] using hb

include hx hn hd hf in
theorem weighted_initial (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : x.σ = 1) (y : M) (ht : t ∈ Ioo 0 x.T) {β : ℝ}
    (hβ : ∀ z, ∀ s ∈ Ioc 0 t, β ≤ x.weightedRate B n R (z,s)) :
    0 ≤ deriv (x.f y) t - x.h (y,t) (x.V_field y t) (x.V_field y t) -
      β * x.f y t + 1 / (2 * t) * x.f y t := by
  rw [← one_add_one_eq_two]
  refine speed_estimate_limit (p := 1) ht.1 (isClosed_Ici (a := 0)) ?_
  intro a ha
  simpa only [mem_Ici, one_add_one_eq_two] using
    x.weighted_deriv B hx hn hd hf he hσ y ha.1 ha.2 ht.2 (β := β)
      (fun z s hs => hβ z s ⟨ha.1.trans hs.1, hs.2⟩)

end InteriorFamily

namespace Hypersurface

variable {D : Hypersurface I M gN} (B : UnitWeight gN)

def weightedRate (D : Hypersurface I M gN) (n : ℕ) (R : ℝ) (p : M × ℝ) :=
  einsteinRate B n R (D.x p) (D.ν p) (D.dx p (D.V p.1 p.2))
    (D.dx p (D.projection p (B.toParallelWeight.grad ⟨D.x p,D.ν p⟩)))

def weightedMean (D : Hypersurface I M gN) (y : M) (t : ℝ) :=
  B.value ⟨D.x (y,t),D.ν (y,t)⟩ * D.mean y t

def rateInf (D : Hypersurface I M gN) (n : ℕ) (R a b : ℝ) :=
  sInf (D.weightedRate B n R '' (univ ×ˢ Icc a b))

variable (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n) (h : D.FlowsBy (D.weightedMean B))

include hn hd h in
omit [BoundarylessManifold I M] [T2Space N] in
theorem weighted_regular : D.RegularSpeed := by
  apply h.regular
  intro y t ht
  have hu : Transport.UnitVector gN ⟨D.x (y,t),D.ν (y,t)⟩ := by
    change |gN (D.x (y,t)) (D.ν (y,t)) (D.ν (y,t))| = 1
    rw [D.hν_unit (y,t) ht, ← Real.sqrt_sq_eq_abs, D.hσ, Real.sqrt_one]
  exact (mul_pos (B.pos _ hu) (D.mean_pos (q := (y,t)) hn hd ht)).ne'

variable [CompactSpace M]

include hn hd h in
theorem weightedRate_continuous (R : ℝ) (p : M × ℝ) (hp : p.2 ∈ Ioo 0 D.T) :
    ContinuousAt (D.weightedRate B n R) p := by
  have hnz := weighted_regular B hn hd h
  exact (D.toInterior hnz).weightedRate_continuous B (h.standard hnz) hn hd h.scalar R p hp

include hn hd h in
theorem rateInf_attained (R : ℝ) (y : M) (ha : 0 < a) (hab : a ≤ b) (hb : b < D.T) :
    ∃ z : M, ∃ s ∈ Icc a b, D.rateInf B n R a b = D.weightedRate B n R (z,s) ∧
      ∀ w : M, ∀ r ∈ Icc a b, D.weightedRate B n R (z,s) ≤ D.weightedRate B n R (w,r) := by
  have hc : ContinuousOn (D.weightedRate B n R) (univ ×ˢ Icc a b) :=
    fun p hp => (weightedRate_continuous B hn hd h R p
      ⟨ha.trans_le hp.2.1,hp.2.2.trans_lt hb⟩).continuousWithinAt
  have hk := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨p,hp,he⟩ := hk.sInf_mem (Set.Nonempty.image _
    ⟨(y,a),mem_univ _,left_mem_Icc.mpr hab⟩)
  refine ⟨p.1,p.2,hp.2,he.symm,?_⟩
  intro w r hr
  exact he.le.trans (csInf_le hk.bddBelow ⟨(w,r),⟨mem_univ _,hr⟩,rfl⟩)

include hn hd h in
/-- The weighted Harnack estimate for (1.2) on every interior time interval. -/
theorem theorem_5_4_weighted (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : D.σ = 1) (y : M) (ha : 0 < a) (hat : a < t) (ht : t < D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t -
      D.rateInf B n R a t * D.f y t + 1 / (2 * (t-a)) * D.f y t := by
  have hnz := weighted_regular B hn hd h
  obtain ⟨_,_,_,heq,hmin⟩ := rateInf_attained B hn hd h R y ha hat.le ht
  exact (D.toInterior hnz).weighted_deriv B (h.standard hnz) hn hd h.scalar he hσ y ha hat ht
    (β := D.rateInf B n R a t) (fun z s hs => heq.le.trans (hmin z s ⟨hs.1.le,hs.2⟩))

include hn hd h in
/-- Passing to the initial time for any common lower bound. -/
theorem theorem_5_4_weighted_initial (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (hσ : D.σ = 1) (y : M) (ht : t ∈ Ioo 0 D.T) {β : ℝ}
    (hβ : ∀ z, ∀ s ∈ Ioc 0 t, β ≤ D.weightedRate B n R (z,s)) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t -
      β * D.f y t + 1 / (2 * t) * D.f y t := by
  have hnz := weighted_regular B hn hd h
  exact (D.toInterior hnz).weighted_initial B (h.standard hnz) hn hd h.scalar he hσ y ht hβ

end Hypersurface
end HarnackFlows
