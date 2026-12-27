import HarnackFlows.Geometry.MeanEvolution

/-!
# Remark 5.8

At a spatial maximum the drift vanishes and the Laplacian is nonpositive.
The inequality `H² ≤ n |A|²` gives a quantitative contradiction to the
spherical bonus for sufficiently early starting times.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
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
  (x : NormalStaticFlow I M gN) {y : M} {t : ℝ} {n : ℕ}

omit [BoundarylessManifold I M] [T2Space N] in
lemma positive_trace_bound (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (ht : t ∈ Ioo 0 x.T) (y : M) :
    0 < x.meanCurvature y t ∧
    x.meanCurvature y t ^ 2 / n ≤ x.shapeNormSq y t := by
  obtain ⟨e,κ,hk,ho,he⟩ := x.exists_orthonormal_eigenbasis_W hn (p := (y,t)) ht
  have hh : x.meanCurvature y t = ∑ i, κ i := by
    change LinearMap.trace ℝ _ (x.shapeCLM t y).toLinearMap = _
    rw [x.slice_trace ht ho]
    refine Finset.sum_congr rfl fun i _ => ?_
    change x.gMetric t ht y (x.W (y,t) (e i)) (e i) = _
    rw [he i, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ho i i]
    simp
  have hw : x.shapeNormSq y t = ∑ i, κ i ^ 2 := by
    rw [shapeNormSq, x.slice_trace ht ho]
    refine Finset.sum_congr rfl fun i _ => ?_
    change x.gMetric t ht y (x.W (y,t) (x.W (y,t) (e i))) (e i) = _
    rw [he i, x.W_smul, he i]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ho i i, ite_true, mul_one,
      pow_two]
  rw [hh,hw]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · have : Nonempty (Fin n) := ⟨⟨0,hd⟩⟩
    exact Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty
  rw [div_le_iff₀ hn']
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ κ (fun _ => (1 : ℝ))

omit [T2Space M] [T2Space N] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
lemma speed_slice (y : M) (t : ℝ) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun z => x.f z t) y :=
  (x.hf_sm (y,t)).comp y (contMDiffAt_id.prodMk contMDiffAt_const)

/-- Trace (5.8) at a spatial maximum. -/
theorem maximum_mean (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (hc : HasConstSectCurv gN 1) (hσ : x.σ = -1)
    (hf : ∀ z, ∀ r ∈ Ioo 0 x.T, x.f z r = x.meanCurvature z r)
    (ht : t ∈ Ioo 0 x.T) (hm : IsLocalMax (fun z => x.f z t) y) :
    0 < x.f y t ∧ deriv (x.f y) t - (n : ℝ) * x.f y t ≤ -(x.f y t ^ 2 / n) * x.f y t := by
  obtain ⟨e,_,_,ho,_⟩ := x.exists_orthonormal_eigenbasis_W hn (p := (y,t)) ht
  obtain ⟨hp,hs⟩ := x.positive_trace_bound hn hd ht y
  rw [← hf y t ht] at hp hs
  have h₂ := (x.speed_slice y t).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hz := mvfderiv_eq_zero_of_isLocalMax I (h₂.mdifferentiableAt (by norm_num)) hm
  have hΔ : x.lapSpeed ht e ≤ 0 := Finset.sum_nonpos fun i _ =>
    connHessian_self_nonpos_of_isLocalMax I (x.cov t ht) h₂ hm (e i)
  refine ⟨hp,?_⟩
  rw [x.equation_5_8 hn hd hc hσ hf ht ho, hz, FunLike.coe_zero, Pi.zero_apply]
  linarith [mul_le_mul_of_nonneg_right hs hp.le]

end HarnackFlows.NormalStaticFlow

namespace HarnackFlows.SpacelikeFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  [CompactSpace M] (x : SpacelikeFamily I M gN) {y : M} {t : ℝ} {n : ℕ}

/-- The correction for the change of labels vanishes at a maximum of H. -/
theorem maximum_mean (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (hc : HasConstSectCurv gN 1) (hσ : x.σ = -1)
    (hf : ∀ z, ∀ r ∈ Ioo 0 x.T, x.f z r = x.meanCurvature z r)
    (ht : t ∈ Ioo 0 x.T) (hm : IsMaxOn (fun z => x.f z t) univ y) :
    0 < x.f y t ∧ deriv (x.f y) t - (n : ℝ) * x.f y t ≤ -(x.f y t ^ 2 / n) * x.f y t := by
  let L := x.asNormal t hx
  have he : ∀ z, ∀ r ∈ Ioo 0 L.T, L.f z r = L.meanCurvature z r := by
    intro z r hr
    rw [show L.meanCurvature z r = x.meanCurvature (x.backLabels t r z) r from
      x.meanCurvature_back t hx z r]
    exact hf _ _ hr
  have hL : IsLocalMax (fun z => L.f z t) y := by
    filter_upwards with z
    change x.f (x.backLabels t t y) t ≥ x.f (x.backLabels t t z) t
    rw [x.backLabels_initial, x.backLabels_initial]
    exact hm (mem_univ _)
  have h := L.maximum_mean hn hd hc hσ he ht hL
  have hv : L.f y t = x.f y t := congrArg (fun z => x.f z t) (x.backLabels_initial t y)
  have hh : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => x.f z t) y :=
    (x.hf_sm (y,t)).comp y (contMDiffAt_id.prodMk contMDiffAt_const)
  have hz := mvfderiv_eq_zero_of_isLocalMax I (hh.mdifferentiableAt (by simp))
    (hm.isLocalMax univ_mem)
  have hzero : x.h (y,t) (x.V_field y t) (x.V_field y t) = 0 :=
    (x.hV_grad (y,t) ht (x.V_field y t)).trans (by rw [hz]; rfl)
  have hder : deriv (L.f y) t = deriv (x.f y) t := by
    rw [x.speed_back t hx y ht]
    rw [x.backLabels_initial, hzero, sub_zero]
  rwa [hv,hder] at h

end HarnackFlows.SpacelikeFamily

namespace HarnackFlows.InteriorFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  [CompactSpace M] (x : InteriorFamily I M gN) {y : M} {t : ℝ} {n : ℕ}

theorem maximum_mean (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (hc : HasConstSectCurv gN 1) (hσ : x.σ = -1)
    (hf : ∀ z, ∀ r ∈ Ioo 0 x.T, x.f z r = x.meanCurvature z r)
    (ht : t ∈ Ioo 0 x.T) (hm : IsMaxOn (fun z => x.f z t) univ y) :
    0 < x.f y t ∧ deriv (x.f y) t - (n : ℝ) * x.f y t ≤ -(x.f y t ^ 2 / n) * x.f y t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht.1
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hab := hat.trans htb
  obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
  have hs : t - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr hat, sub_lt_sub_right htb _⟩
  have hsc : t - a ∈ Icc 0 (b - a) := Ioo_subset_Icc_self hs
  have he : ∀ z, ∀ r ∈ Ioo 0 (b - a),
      (x.onSlab τ hab).f z r = (x.onSlab τ hab).meanCurvature z r := by
    intro z r _
    rw [x.onSlab_meanCurvature]
    exact hf z _ (τ.mem (a+r))
  have hq : (fun z => (x.onSlab τ hab).f z (t-a)) = fun z => x.f z t := by
    funext z
    rw [x.onSlab_f τ hab z hsc, add_sub_cancel]
  have h := (x.onSlab τ hab).maximum_mean (x.standard_onSlab τ hab hx) hn hd hc hσ he hs
    (y := y) (by rw [hq]; exact hm)
  rwa [x.onSlab_f τ hab y hsc, x.onSlab_deriv τ hab y hsc, add_sub_cancel] at h

/-- Remark 5.8 in the original parametrization. The failure occurs at
any maximum of H once the elapsed time exceeds `n/(2H²)`. -/
theorem remark_5_8 [Nonempty M] (hx : x.Standard) (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n)
    (hc : HasConstSectCurv gN 1) (hσ : x.σ = -1)
    (hf : ∀ z, ∀ r ∈ Ioo 0 x.T, x.f z r = x.meanCurvature z r)
    (ht : t ∈ Ioo 0 x.T) :
    ∃ y : M, IsMaxOn (fun z => x.meanCurvature z t) univ y ∧
      0 < x.meanCurvature y t ∧
      ∀ s : ℝ, (n : ℝ) / (2 * x.meanCurvature y t ^ 2) < t - s →
        deriv (x.meanCurvature y) t - n * x.meanCurvature y t +
          x.meanCurvature y t / (2 * (t - s)) < 0 := by
  have hs : Continuous (fun z => x.f z t) := continuous_iff_continuousAt.mpr fun z =>
    (show ContMDiffAt I 𝓘(ℝ) ∞ (fun w => x.f w t) z from
      (x.hf_sm (z,t) ht).comp z (contMDiffAt_id.prodMk (contMDiffAt_const (c := t)))).continuousAt
  obtain ⟨y,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hs.continuousOn
  obtain ⟨hp,he⟩ := x.maximum_mean hx hn hd hc hσ hf ht hm
  have hu : x.f y =ᶠ[𝓝 t] x.meanCurvature y := (isOpen_Ioo.eventually_mem ht).mono (hf y)
  have heq : (fun z => x.f z t) = fun z => x.meanCurvature z t := funext fun z => hf z t ht
  rw [heq] at hm
  rw [hu.deriv_eq, hf y t ht] at he
  rw [hf y t ht] at hp
  refine ⟨y,hm,hp,fun s h => ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hd
  have hl := lt_trans (div_pos hn' (mul_pos (by norm_num) (sq_pos_of_pos hp))) h
  have hh : x.meanCurvature y t / (2 * (t-s)) <
      x.meanCurvature y t ^ 2 / n * x.meanCurvature y t := by
    have hh := (div_lt_iff₀ (by positivity)).mp h
    field_simp
    nlinarith
  linarith

end HarnackFlows.InteriorFamily

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ} {u : M → ℝ → ℝ} {T : ℝ}

/-- The mean curvature of an ancient standard motion on `(-∞,T)`. It
suffices to realize each finite restriction in the same spatial labels. -/
def AncientMean (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) (u : M → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a < T, ∃ x : InteriorFamily I M gN, x.T = T-a ∧ x.Standard ∧ x.σ = -1 ∧
    (∀ y, ∀ r ∈ Ioo 0 x.T, x.f y r = x.meanCurvature y r) ∧
    ∀ y, ∀ r ∈ Ioo 0 x.T, x.meanCurvature y r = u y (a+r)

/-- An ancient solution violates the proposed spherical Harnack inequality
at a spatial maximum, for every sufficiently early starting time.
The bound on the principal curvatures in Remark 5.8 is not needed. -/
theorem remark_5_8_ancient [CompactSpace M] [Nonempty M]
    (hn : Module.finrank ℝ E = n) (hd : 1 ≤ n) (hc : HasConstSectCurv gN 1)
    (hu : AncientMean I gN u T) {t : ℝ} (ht : t < T) :
    ∃ y : M, IsMaxOn (fun z => u z t) univ y ∧
      ∀ᶠ s in atBot, s < t ∧
        deriv (u y) t - n * u y t + u y t / (2 * (t - s)) < 0 := by
  let a := t - 1
  have ha : a < t := sub_lt_self _ one_pos
  obtain ⟨x,hT,hx,hσ,hf,he⟩ := hu a (ha.trans ht)
  have hr : t-a ∈ Ioo 0 x.T := ⟨sub_pos.mpr ha, by rw [hT]; linarith⟩
  obtain ⟨y,hm,hp,hh⟩ := x.remark_5_8 hx hn hd hc hσ hf hr
  have hval (z : M) : x.meanCurvature z (t-a) = u z t := by rw [he z _ hr, add_sub_cancel]
  have hder : deriv (x.meanCurvature y) (t-a) = deriv (u y) t := by
    have hu' : x.meanCurvature y =ᶠ[𝓝 (t-a)] fun s => u y (a+s) :=
      (isOpen_Ioo.eventually_mem hr).mono (he y)
    rw [hu'.deriv_eq, deriv_comp_const_add, add_sub_cancel]
  rw [funext hval] at hm
  rw [hval y, hder] at hh
  refine ⟨y,hm,?_⟩
  filter_upwards [eventually_lt_atBot t,
    eventually_lt_atBot (t - (n : ℝ) / (2 * u y t ^ 2))] with s hst hs
  have h := hh (s-a) (by linarith)
  rw [sub_sub_sub_cancel_right] at h
  exact ⟨hst,h⟩

end HarnackFlows
