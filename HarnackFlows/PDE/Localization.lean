import HarnackFlows.Harnack.MainTheorems
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Localization in the open time interval

A single smooth change of time extends the immersion and the associated fields
from the open time interval to all real times. The change is the identity near
the chosen closed slab. After translating each slab to start at zero, we let
its original starting time tend to zero in the speed estimates.
-/

open Filter Set Topology
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-- A smooth map into `(a,d)` that agrees with the identity near `[b,c]`. -/
structure TimeClamp (a b c d : ℝ) where
  time : ℝ → ℝ
  smooth : ContDiff ℝ ∞ time
  mem : ∀ t, time t ∈ Ioo a d
  eq_id : time =ᶠ[𝓝ˢ (Icc b c)] id

namespace TimeClamp

variable {a b c d : ℝ}

/-- Interpolate between the identity and the interior time `b` using a smooth
cutoff that is one on a slightly larger closed interval. -/
theorem nonempty (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    Nonempty (TimeClamp a b c d) := by
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, hcv, hvd⟩ := exists_between hcd
  obtain ⟨ψ, hψ, _, hsup, hlo, hhi, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hau
      ((hub.le.trans hbc).trans hcv.le) hvd
  let τ := fun t => ψ t * t + (1 - ψ t) * b
  have hb : b ∈ Ioo a d := ⟨hab, hbc.trans_lt hcd⟩
  have hψ₀ (t : ℝ) : 0 ≤ ψ t := by
    refine le_trans ?_ (hlo t)
    by_cases ht : t ∈ Icc u v <;> simp [ht]
  have hψ₁ (t : ℝ) : ψ t ≤ 1 := by
    refine le_trans (hhi t) ?_
    by_cases ht : t ∈ Ioo a d <;> simp [ht]
  refine ⟨⟨τ, by unfold τ; fun_prop, ?_, ?_⟩⟩
  · intro t
    by_cases ht : t ∈ Ioo a d
    · exact (convex_Ioo a d) ht hb (hψ₀ t) (sub_nonneg.mpr (hψ₁ t)) (by ring)
    · have hzero := image_eq_zero_of_notMem_tsupport (f := ψ) (fun hm => ht (hsup hm))
      simpa [τ, hzero] using hb
  · have hU : Ioo u v ∈ 𝓝ˢ (Icc b c) :=
      isOpen_Ioo.mem_nhdsSet.mpr (fun _ ht => ⟨hub.trans_le ht.1, ht.2.trans_lt hcv⟩)
    filter_upwards [hU] with t ht
    have hone : ψ t = 1 := le_antisymm (hψ₁ t) (by
      simpa [show t ∈ Icc u v from ⟨ht.1.le, ht.2.le⟩] using hlo t)
    simp [τ, hone]

variable (τ : TimeClamp a b c d)

/-- Local agreement, including at the endpoints of the slab. -/
theorem eventuallyEq {t : ℝ} (ht : t ∈ Icc b c) : τ.time =ᶠ[𝓝 t] id :=
  mem_nhdsSet_iff_forall.mp τ.eq_id t ht

theorem eq {t : ℝ} (ht : t ∈ Icc b c) : τ.time t = t :=
  (τ.eventuallyEq ht).eq_of_nhds

theorem hasDerivAt {t : ℝ} (ht : t ∈ Icc b c) : HasDerivAt τ.time 1 t :=
  (hasDerivAt_id t).congr_of_eventuallyEq (τ.eventuallyEq ht)

end TimeClamp

/-- Choose a smooth change of time preserving a neighborhood of a single
interior time. -/
theorem exists_time_clamp {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ s, η s ∈ Ioo a b) ∧ η =ᶠ[𝓝 t] id := by
  obtain ⟨τ⟩ := TimeClamp.nonempty ht.1 le_rfl ht.2
  exact ⟨τ.time, τ.smooth, τ.mem, τ.eventuallyEq ⟨le_rfl, le_rfl⟩⟩

namespace TimeClamp

variable {a b c d : ℝ} (τ : TimeClamp a b c d)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- Pull a family back by the smooth change of time, allowing an arbitrary
choice of time origin. The same change works for maps into the ambient
manifold, the tangent bundle, or the real line. -/
def extend (x : M × ℝ → N) (origin : ℝ) : M × ℝ → N :=
  fun p => x (p.1, τ.time (origin + p.2))

theorem contMDiff_extend {x : M × ℝ → N}
    (hx : ContMDiffOn (I.prod 𝓘(ℝ)) IN ∞ x (univ ×ˢ Ioo a d)) (origin : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) IN ∞ (τ.extend x origin) := by
  let g := fun p : M × ℝ => (p.1, τ.time (origin + p.2))
  have hs : ContDiff ℝ ∞ (fun t => τ.time (origin + t)) :=
    τ.smooth.comp (contDiff_const.add contDiff_id)
  have hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g :=
    contMDiff_fst.prodMk (hs.contMDiff.comp contMDiff_snd)
  intro p
  have hp : g p ∈ (univ ×ˢ Ioo a d) := ⟨mem_univ _, τ.mem _⟩
  exact (hx.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)).comp p (hg p)

omit [TopologicalSpace N] in
theorem extend_eventuallyEq (x : M × ℝ → N) (origin : ℝ)
    {p : M × ℝ} (hp : origin + p.2 ∈ Icc b c) :
    τ.extend x origin =ᶠ[𝓝 p] fun q => x (q.1, origin + q.2) := by
  have hc : Continuous (fun q : M × ℝ => origin + q.2) :=
    continuous_const.add continuous_snd
  filter_upwards [(τ.eventuallyEq hp).comp_tendsto (hc.tendsto p)] with q hq
  change τ.time (origin + q.2) = origin + q.2 at hq
  simp [extend, hq]

/-- Extension without translation of the time coordinate. -/
theorem exists_contMDiff_extension {x : M × ℝ → N}
    (hx : ContMDiffOn (I.prod 𝓘(ℝ)) IN ∞ x (univ ×ˢ Ioo a d))
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ X : M × ℝ → N, ContMDiff (I.prod 𝓘(ℝ)) IN ∞ X ∧
      X =ᶠ[𝓝ˢ (univ ×ˢ Icc b c)] x := by
  obtain ⟨θ⟩ := nonempty hab hbc hcd
  refine ⟨θ.extend x 0, θ.contMDiff_extend hx 0, mem_nhdsSet_iff_forall.mpr ?_⟩
  intro p hp
  have hp' : 0 + p.2 ∈ Icc b c := by simpa using hp.2
  change θ.extend x 0 =ᶠ[𝓝 p] x
  simpa only [zero_add, Prod.mk.eta] using θ.extend_eventuallyEq x 0 hp'

/-- On the translated slab, the extension agrees with the original family
at the corresponding time. This also applies to the two endpoints. -/
theorem exists_contMDiff_shift {x : M × ℝ → N}
    (hx : ContMDiffOn (I.prod 𝓘(ℝ)) IN ∞ x (univ ×ˢ Ioo a d))
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ X : M × ℝ → N, ContMDiff (I.prod 𝓘(ℝ)) IN ∞ X ∧
      X =ᶠ[𝓝ˢ (univ ×ˢ Icc 0 (c - b))] fun p => x (p.1, b + p.2) := by
  obtain ⟨θ⟩ := nonempty hab hbc hcd
  refine ⟨θ.extend x b, θ.contMDiff_extend hx b, mem_nhdsSet_iff_forall.mpr ?_⟩
  intro p hp
  exact θ.extend_eventuallyEq x b ⟨le_add_of_nonneg_right hp.2.1, by linarith [hp.2.2]⟩

end TimeClamp

section SlabEstimates

variable {M : Type*} {f : M → ℝ → ℝ} {T p : ℝ}

/-- Passage to the limit at a fixed positive time. This covers either sign
of the speed estimate and an arbitrary term independent of the time shift. -/
theorem speed_estimate_limit {t A B : ℝ} {S : Set ℝ} (ht : 0 < t) (hS : IsClosed S)
    (h : ∀ ε ∈ Ioo 0 t, A + p / ((p + 1) * (t - ε)) * B ∈ S) :
    A + p / ((p + 1) * t) * B ∈ S := by
  let G := fun ε : ℝ => A + (p / (p + 1)) / (t - ε) * B
  have hc : ContinuousAt G 0 := by
    unfold G
    fun_prop (disch := simpa using ht.ne')
  have hlim : G 0 ∈ S := by
    refine hS.mem_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    simpa only [div_mul_eq_div_div] using h ε hε
  simpa only [G, sub_zero, div_mul_eq_div_div] using hlim

/-- On an interior slab, translation preserves the time derivative of the
speed. The assertion holds for any representative agreeing on the open slab. -/
theorem deriv_speed_shift {f g : ℝ → ℝ} {ε b t : ℝ}
    (hg : ∀ s ∈ Ioo 0 (b - ε), g s = f (ε + s)) (ht : t ∈ Ioo ε b) :
    g (t - ε) = f t ∧ deriv g (t - ε) = deriv f t := by
  have hs : t - ε ∈ Ioo 0 (b - ε) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 ε⟩
  have hev : g =ᶠ[𝓝 (t - ε)] fun s => f (ε + s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s h using hg s h
  rw [hg _ hs, hev.deriv_eq, deriv_comp_const_add, add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- Apply the speed estimate on every translated interior slab and let the
initial time decrease to zero. The term `D` allows a spatial gradient term
or the Einstein correction. The closed set may be either half-line. -/
theorem speed_estimate_of_slabs (D : M → ℝ → ℝ) {S : Set ℝ} (hS : IsClosed S)
    (h : ∀ ε b : ℝ, 0 < ε → ε < b → b < T →
      ∃ g : M → ℝ → ℝ,
        (∀ y, ∀ s ∈ Ioo 0 (b - ε), g y s = f y (ε + s)) ∧
        ∀ y, ∀ s ∈ Ioo 0 (b - ε),
          deriv (g y) s - D y (ε + s) + p / ((p + 1) * s) * g y s ∈ S) :
    ∀ y, ∀ t ∈ Ioo 0 T, deriv (f y) t - D y t + p / ((p + 1) * t) * f y t ∈ S := by
  intro y t ht
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  refine speed_estimate_limit ht.1 hS ?_
  intro ε hε
  obtain ⟨g, hg, he⟩ := h ε b hε.1 (hε.2.trans htb) hb
  obtain ⟨hv, hd⟩ := deriv_speed_shift (hg y) ⟨hε.2, htb⟩
  have h' := he y (t - ε) ⟨sub_pos.mpr hε.2, sub_lt_sub_right htb ε⟩
  rwa [hd, hv, add_sub_cancel] at h'

/-- The nonnegative speed estimate in the parametrization (1.1). -/
theorem speed_estimate_nonneg_of_slabs
    (h : ∀ ε b : ℝ, 0 < ε → ε < b → b < T →
      ∃ g : M → ℝ → ℝ,
        (∀ y, ∀ s ∈ Ioo 0 (b - ε), g y s = f y (ε + s)) ∧
        ∀ y, ∀ s ∈ Ioo 0 (b - ε),
          0 ≤ deriv (g y) s + p / ((p + 1) * s) * g y s) :
    ∀ y, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (f y) t + p / ((p + 1) * t) * f y t := by
  simpa only [sub_zero, mem_Ici] using
    (speed_estimate_of_slabs (T := T) (p := p) (f := f) (fun _ _ => 0)
      (isClosed_Ici (a := 0)) (by simpa only [sub_zero, mem_Ici] using h))

/-- The reversed speed estimate in the parametrization (1.1). -/
theorem speed_estimate_nonpos_of_slabs
    (h : ∀ ε b : ℝ, 0 < ε → ε < b → b < T →
      ∃ g : M → ℝ → ℝ,
        (∀ y, ∀ s ∈ Ioo 0 (b - ε), g y s = f y (ε + s)) ∧
        ∀ y, ∀ s ∈ Ioo 0 (b - ε),
          deriv (g y) s + p / ((p + 1) * s) * g y s ≤ 0) :
    ∀ y, ∀ t ∈ Ioo 0 T, deriv (f y) t + p / ((p + 1) * t) * f y t ≤ 0 := by
  simpa only [sub_zero, mem_Iic] using
    (speed_estimate_of_slabs (T := T) (p := p) (f := f) (fun _ _ => 0)
      (isClosed_Iic (a := 0)) (by simpa only [sub_zero, mem_Iic] using h))

end SlabEstimates

/-! ## Localization of the geometric theorems -/

section SlabFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {n : ℕ}

/-- The speed `f` is realized on each interior time slab by a curvature flow
with the geometric properties `P`. Only equality of the speed on the open
slab is needed to transfer a speed estimate. -/
def HasSlabFlows (P : CurvatureSpeedFlow I M gN n → Prop) (f : M → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ ε b : ℝ, 0 < ε → ε < b → b < T →
    ∃ fl : CurvatureSpeedFlow I M gN n, P fl ∧ b - ε ≤ fl.T ∧
      ∀ y, ∀ s ∈ Ioo 0 (b - ε), fl.f y s = f y (ε + s)

namespace HasSlabFlows

variable {f : M → ℝ → ℝ} {T p : ℝ} {P : CurvatureSpeedFlow I M gN n → Prop}

omit [T2Space M] [BoundarylessManifold I M] in
/-- Transfer a speed estimate on every flow with properties `P` to an
estimate on the open time interval. -/
theorem estimate (h : HasSlabFlows P f T) {S : Set ℝ} (hS : IsClosed S)
    (hest : ∀ fl, P fl → ∀ y, ∀ s ∈ Ioo 0 fl.T,
      deriv (fl.f y) s + p / ((p + 1) * s) * fl.f y s ∈ S) :
    ∀ y, ∀ t ∈ Ioo 0 T, deriv (f y) t + p / ((p + 1) * t) * f y t ∈ S := by
  have he : ∀ y, ∀ t ∈ Ioo 0 T, deriv (f y) t - 0 + p / ((p + 1) * t) * f y t ∈ S := by
    refine speed_estimate_of_slabs (fun _ _ => 0) hS ?_
    intro ε b hε hεb hb
    obtain ⟨fl, hP, hT, hf⟩ := h ε b hε hεb hb
    refine ⟨fl.f, hf, ?_⟩
    intro y s hs
    rw [sub_zero]
    exact hest fl hP y s ⟨hs.1, hs.2.trans_le hT⟩
  simpa only [sub_zero] using he

/-- Theorem 1.6 on an open interval. The Einstein correction is independent
of the time origin. -/
theorem theorem_1_6 [CompactSpace M] {R : ℝ}
    (he : IsRiemannianLocallySymmetricEinsteinNonneg gN R n)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.σ = 1 ∧ fl.F = meanCurvatureOp n ∧ fl.p_exp = 1 ∧
      fl.φ = (fun _ => 1) ∧ fl.ψ = (fun _ => 1)) f T) :
    ∀ y, ∀ t ∈ Ioo 0 T,
      0 ≤ deriv (f y) t - R / (n + 1 : ℝ) * f y t + 1 / (2 * t) * f y t := by
  let D := fun y t => R / (n + 1 : ℝ) * f y t
  have hest : ∀ y, ∀ t ∈ Ioo 0 T,
      deriv (f y) t - D y t + 1 / ((1 + 1) * t) * f y t ∈ Ici (0 : ℝ) := by
    refine speed_estimate_of_slabs (p := 1) D isClosed_Ici ?_
    intro ε b hε hεb hb
    obtain ⟨fl, ⟨hσ, hF, hp, hφ, hψ⟩, hT, hf⟩ := h ε b hε hεb hb
    refine ⟨fl.f, hf, ?_⟩
    intro y s hs
    unfold D
    rw [← hf y s hs, one_add_one_eq_two]
    exact fl.theorem_1_6_mcf_einstein he hσ hF hp hφ hψ y s ⟨hs.1, hs.2.trans_le hT⟩
  simpa only [D, one_add_one_eq_two, mem_Ici] using hest

/-- Theorem 1.7(i) with no smooth extension assumed across the endpoints. -/
theorem theorem_1_7_i [CompactSpace M] (hcsc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.σ = 1 ∧ fl.p_exp = p ∧ fl.φ = (fun _ => 1) ∧
      ConvexOn ℝ (posCone n) fl.F.Φ) f T) :
    ∀ y, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (f y) t + p / ((p + 1) * t) * f y t := by
  refine h.estimate (p := p) (isClosed_Ici (a := 0)) ?_
  rintro fl ⟨hσ, rfl, hφ, hconv⟩
  exact fl.theorem_1_7_i_speed_form hcsc hσ hp hp1 hφ hconv

/-- Theorem 1.7(ii) with no smooth extension assumed across the endpoints. -/
theorem theorem_1_7_ii [CompactSpace M] (hcsc : HasConstSectCurv gN 1)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.σ = -1 ∧ fl.p_exp = p ∧ fl.φ = (fun _ => 1) ∧
      ConvexOn ℝ (posCone n) fl.F.Φ ∧
      ∀ (y : M) (t : ℝ) (ht : t ∈ Ioo 0 fl.T) (v : TangentSpace I y),
        fl.h (y, t) v v ≤ fl.gMetric t ht y v v) f T) :
    ∀ y, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (f y) t + p / ((p + 1) * t) * f y t := by
  refine h.estimate (p := p) (isClosed_Ici (a := 0)) ?_
  rintro fl ⟨hσ, rfl, hφ, hconv, hpinch⟩
  exact fl.theorem_1_7_ii_speed_form hcsc hσ hp hp1 hφ hconv hpinch

/-- A compact set on which all values of the Harnack quantity are represented.
The compact set may vary between slabs. -/
def CompactRepresentatives (fl : CurvatureSpeedFlow I M gN n) : Prop :=
  ∃ K : Set M, IsCompact K ∧
    ∀ x : M, ∀ t ∈ Ioo 0 fl.T, ∃ y ∈ K, fl.u x t = fl.u y t

/-- Conditions on the support function common to both noncritical cases. -/
def SupportConditions (fl : CurvatureSpeedFlow I M gN n) : Prop :=
  ((∀ y : M, ∀ t ∈ Ioo 0 fl.T, deriv (fun r => fl.s_fn (y, r)) t = -fl.f y t) ∨
    fl.φ = (fun _ => 1)) ∧
  (∀ y : M, ∀ t ∈ Ioo 0 fl.T, deriv fl.φ (fl.s_fn (y, t)) ≤ 0) ∧
  (∀ y : M, ∀ t ∈ Ioo 0 fl.T, 0 ≤ realSgn (fl.p_exp * (fl.p_exp + 1)) *
    (deriv (deriv fl.φ) (fl.s_fn (y, t)) * fl.φ (fl.s_fn (y, t)) +
      ((1 - fl.p_exp) / fl.p_exp) * (deriv fl.φ (fl.s_fn (y, t))) ^ 2))

/-- Theorem 1.1 on an open interval for `p > -1`. -/
theorem theorem_1_1_gt_neg1 (hflat : IsFlatMetric gN) (hp : -1 < p)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.p_exp = p ∧ CompactRepresentatives fl ∧ SupportConditions fl ∧
      ConcaveOn ℝ (posCone n) fl.F.dualΦ) f T) :
    ∀ y, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (f y) t + p / ((p + 1) * t) * f y t := by
  refine h.estimate (p := p) (isClosed_Ici (a := 0)) ?_
  rintro fl ⟨rfl, ⟨K, hK, hfund⟩, ⟨hs, hφ, hc⟩, hconc⟩
  exact fl.theorem_1_1_speed_form_gt_neg1 hflat hK hfund hs hφ hc hp hconc

/-- The reversed estimate of Theorem 1.1 on an open interval for `p < -1`. -/
theorem theorem_1_1_lt_neg1 (hflat : IsFlatMetric gN) (hp : p < -1)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.p_exp = p ∧ CompactRepresentatives fl ∧ SupportConditions fl ∧
      ConvexOn ℝ (posCone n) fl.F.dualΦ) f T) :
    ∀ y, ∀ t ∈ Ioo 0 T, deriv (f y) t + p / ((p + 1) * t) * f y t ≤ 0 := by
  refine h.estimate (p := p) (isClosed_Iic (a := 0)) ?_
  rintro fl ⟨rfl, ⟨K, hK, hfund⟩, ⟨hs, hφ, hc⟩, hconv⟩
  refine fl.theorem_1_1_speed_form_lt_neg1 hflat hK hfund hs hφ ?_ hp hconv
  intro y t ht
  have hpos : 0 < fl.p_exp * (fl.p_exp + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  simpa only [realSgn_pos_of_pos hpos, one_mul] using hc y t ht

omit [T2Space M] [BoundarylessManifold I M] in
/-- A comparison between two time slices of the logarithmic speed derivative
requires just one interior slab containing both times. -/
theorem comparison (h : HasSlabFlows P f T) (R : (M → ℝ) → (M → ℝ) → Prop)
    (hcomp : ∀ fl, P fl → ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → s₂ < fl.T →
      R (fun y => fl.u y s₁) (fun y => fl.u y s₂))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < T) :
    R (fun y => deriv (f y) t₁ / f y t₁) (fun y => deriv (f y) t₂ / f y t₂) := by
  obtain ⟨ε, hε, hε₁⟩ := exists_between ht₁
  obtain ⟨b, hb₂, hb⟩ := exists_between ht₂
  obtain ⟨fl, hP, hT, hf⟩ := h ε b hε ((hε₁.trans_le ht₁₂).trans hb₂) hb
  have he (t : ℝ) (ht : t ∈ Ioo ε b) :
      (fun y => fl.u y (t - ε)) = fun y => deriv (f y) t / f y t := by
    funext y
    obtain ⟨hv, hd⟩ := deriv_speed_shift (hf y) ht
    unfold NormalStaticFlow.u
    rw [hd, hv]
  rw [← he t₁ ⟨hε₁, ht₁₂.trans_lt hb₂⟩, ← he t₂ ⟨hε₁.trans_le ht₁₂, hb₂⟩]
  exact hcomp fl hP _ _ (sub_pos.mpr hε₁) (sub_le_sub_right ht₁₂ ε)
    ((sub_lt_sub_right hb₂ ε).trans_le hT)

/-- The upper estimate at the critical exponent with inverse concave speed. -/
theorem critical_sup [Nonempty M] (hflat : IsFlatMetric gN)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.p_exp = -1 ∧ CompactRepresentatives fl ∧ fl.φ = (fun _ => 1) ∧
      ConcaveOn ℝ (posCone n) fl.F.dualΦ) f T)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < T) :
    ∀ x, deriv (f x) t₂ / f x t₂ ≤ ⨆ y, deriv (f y) t₁ / f y t₁ := by
  refine h.comparison (fun u v => ∀ x, v x ≤ ⨆ y, u y) ?_ ht₁ ht₁₂ ht₂
  rintro fl ⟨hp, ⟨K, hK, hfund⟩, hφ, hconc⟩ s₁ s₂ hs₁ hs₁₂ hs₂
  exact fl.theorem_5_3_flat_crit_invConcave_sup_anti hflat hK hfund hp hφ hconc hs₁ hs₁₂ hs₂

/-- The lower estimate at the critical exponent with inverse convex speed. -/
theorem critical_inf [Nonempty M] (hflat : IsFlatMetric gN)
    (h : HasSlabFlows (fun fl : CurvatureSpeedFlow I M gN n =>
      fl.p_exp = -1 ∧ CompactRepresentatives fl ∧ fl.φ = (fun _ => 1) ∧
      ConvexOn ℝ (posCone n) fl.F.dualΦ) f T)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < T) :
    ∀ x, (⨅ y, deriv (f y) t₁ / f y t₁) ≤ deriv (f x) t₂ / f x t₂ := by
  refine h.comparison (fun u v => ∀ x, (⨅ y, u y) ≤ v x) ?_ ht₁ ht₁₂ ht₂
  rintro fl ⟨hp, ⟨K, hK, hfund⟩, hφ, hconv⟩ s₁ s₂ hs₁ hs₁₂ hs₂
  exact fl.theorem_5_3_flat_crit_invConvex_inf_mono hflat hK hfund hp hφ hconv hs₁ hs₁₂ hs₂

end HasSlabFlows

end SlabFlows

end HarnackFlows
