import HarnackFlows.Geometry.NullSlice
import HarnackFlows.Geometry.NullInfinity
import HarnackFlows.Geometry.NullEnd
import HarnackFlows.Geometry.NullTail
import HarnackFlows.Geometry.NullSegment
import HarnackFlows.Geometry.NullLift

/-!
# Rigidity of complete noncompact slices

At a point where the mixed form is strictly negative in some direction,
lift lines through the origin of a projective chart. Convexity of the
reciprocal square root of the scale gives a speed bound, so completeness
gives a section on the entire affine chart. In the strict direction the
lift has finite length at infinity. Its limit gives the inverse branch
in the second chart. The two branches then cover a compact component.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace HarnackFlows.Null

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {b : FlatForm A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

namespace Slice

variable {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  (D : Slice I M b g) (F : Frame b E)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [T2Space M] in
theorem pos_scale {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hc : ContinuousOn γ s) (hm : MapsTo γ s (D.domain F)) (ha : F.a = D.L (γ 0)) :
    ∀ t ∈ s, 0 < D.scale F (γ t) := by
  intro t ht
  by_contra! h
  have he : D.scale F (γ 0) = 1 := by rw [scale,← ha,F.r_base]
  have hw := (D.smooth_scale F).continuous.comp_continuousOn hc
  obtain ⟨z,hz,hv⟩ := hs.intermediate_value ht h0 hw
    (show (0:ℝ) ∈ Icc _ _ from ⟨h,he.ge.trans' zero_le_one⟩)
  exact (hm hz : D.scale F (γ z) ≠ 0) hv

variable [I.Boundaryless]

theorem segment {a : ℝ} (ha : 0 < a) {v : E} {γ : ℝ → M}
    (hc : ContinuousOn γ (Icc 0 a)) (hm : MapsTo γ (Icc 0 a) (D.domain F))
    (he : ∀ s ∈ Icc 0 a, D.chart F (γ s) = s • v)
    (hb : F.a = D.L (γ 0)) (hk : F.d = D.K (γ 0)) :
    ∀ s ∈ Icc 0 a, ∀ r ∈ Icc 0 a, ed g (γ s) (γ r) ≤
      ENNReal.ofReal (Real.sqrt (b.B (F.i v) (F.i v))) * ENNReal.ofReal |s-r| := by
  let _ : EMetricSpace M := emetric g
  obtain ⟨δ,hδ,hr⟩ := extend_segment (D.isOpen_domain F) (D.local_chart F) ha hc hm he
  have h₀ : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha.le
  let f := fun t => (Real.sqrt (D.scale F (δ t)))⁻¹
  have hp := D.pos_scale F isPreconnected_Icc h₀ hc hm hb
  have hp' (t) (ht : t ∈ Icc 0 a) : 0 < D.scale F (δ t) := by
    rw [hδ ht]
    exact hp t ht
  have hinit := (D.ray F (hr 0 h₀).1 (hp' 0 h₀) (hr 0 h₀).2).initial
    (show D.K (δ 0) = F.d by rw [hδ h₀,hk])
  refine bound_segment (γ := γ) (f := f) ha hc ?_ ?_ hinit.2.2 ?_ (Real.sqrt_nonneg _) ?_
  · intro s hs
    have hu := contMDiffAt_iff_contDiffAt.mp ((D.smooth_scale F).contMDiffAt.comp s (hr s hs).1)
    exact (hu.sqrt (hp' s hs).ne').inv (Real.sqrt_pos.mpr (hp' s hs)).ne'
  · change (Real.sqrt (D.scale F (δ 0)))⁻¹ = 1
    have h : D.scale F (δ 0) = 1 := hinit.1
    rw [h, Real.sqrt_one, inv_one]
  · intro t ht
    have hu := Ioo_subset_Icc_self ht
    exact D.ray_convex F (hr t hu).1 (hp' _ hu) (hr t hu).2
  · intro u hu w hw h C hC hle
    rw [← hδ hu,← hδ hw]
    apply ed_le_of_speed g h _ hC
    · intro t ht
      have ht' : t ∈ Icc 0 a := ⟨hu.1.trans ht.1.le,ht.2.le.trans hw.2⟩
      exact ⟨(hr t ht').1,D.speed_bound F (hr t ht').1 (hp' t ht') (hr t ht').2 (hle t ht)⟩
    · exact (hc.congr hδ).mono (Icc_subset_Icc hu.1 hw.2)

variable (hcomp :
    let _ : LocallyCompactSpace H := I.locallyCompactSpace
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    CompleteSpace (WithMetric g))

include hcomp in
theorem section_exists {p : M} (ha : F.a = D.L p) (hk : F.d = D.K p) :
    ∃ G : E → M, Continuous G ∧ G 0 = p ∧ (∀ v, G v ∈ D.domain F) ∧
      ∀ v, D.chart F (G v) = v := by
  let _ : EMetricSpace M := emetric g
  let _ : CompleteSpace M := complete g hcomp
  have hp : p ∈ D.domain F := by
    change F.r (D.L p) ≠ 0
    rw [← ha,F.r_base]
    exact one_ne_zero
  have hz : D.chart F p = 0 := by rw [chart,← ha,F.z_base]
  refine lift_section (D.isOpen_domain F) (D.local_homeo F) hp hz ?_ ?_
  · intro v
    refine ⟨ENNReal.ofReal (Real.sqrt (b.B (F.i v) (F.i v))),ENNReal.ofReal_ne_top,?_⟩
    intro a h γ hc h₀ hm he
    exact D.segment F h.1 hc hm he (by rw [h₀]; exact ha) (by rw [h₀]; exact hk)
  · intro y γ h hγ hb
    exact F.closed ((D.smL.continuous.tendsto y).comp h) (D.ne y)
      (fun j => D.LL (γ j)) (fun j => hγ j) hb

include hcomp in
theorem pole {p : M} {v : E} (ha : F.a = D.L p) (hk : F.d = D.K p)
    (hi : F.i = mvfderiv I D.L p)
    (hv : b.B (mvfderiv I D.L p v) (mvfderiv I D.K p v) < 0)
    {G : E → M} (hG : Continuous G) (h0 : G 0 = p)
    (hm : ∀ w, G w ∈ D.domain F) (hz : ∀ w, D.chart F (G w) = w) :
    ∃ q ∉ D.domain F, q ∈ closure (range G) := by
  let _ : EMetricSpace M := emetric g
  let _ : CompleteSpace M := complete g hcomp
  let γ : ℝ → M := fun t => G (t • v)
  have hc : Continuous γ := hG.comp (continuous_id.smul continuous_const)
  have hγ : γ 0 = p := by simp [γ,h0]
  have he (t : ℝ) : D.chart F (γ t) = t • v := hz _
  have hs : ContMDiff 𝓘(ℝ) I ∞ γ := smooth_line (D.isOpen_domain F) (D.local_chart F)
    hc (fun _ _ => hm _) he
  have hp := D.pos_scale F isPreconnected_Ici (mem_Ici.mpr le_rfl) hc.continuousOn
    (fun _ _ => hm _) (by rw [hγ]; exact ha)
  have hr (t : ℝ) : ∀ᶠ s in 𝓝 t, D.chart F (γ s) = s • v := Eventually.of_forall he
  have hp₀ := hp 0 (mem_Ici.mpr le_rfl)
  have hinit := (D.ray F (hs 0) hp₀ (hr 0)).initial
    (show D.K (γ 0) = F.d by rw [hγ,hk])
  let f := fun t => (Real.sqrt (D.scale F (γ t)))⁻¹
  have hf : ∀ t ∈ Ici (0:ℝ), ContDiffAt ℝ ∞ f t := by
    intro t ht
    have hu := contMDiffAt_iff_contDiffAt.mp ((D.smooth_scale F).contMDiffAt.comp t (hs t))
    exact (hu.sqrt (hp t ht).ne').inv (Real.sqrt_pos.mpr (hp t ht)).ne'
  have hf₀ : f 0 = 1 := by
    have h : D.scale F (γ 0) = 1 := hinit.1
    simp [f,h]
  have hconv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ deriv (deriv f) t :=
    D.ray_convex F (hs t) (hp t (mem_Ici.mpr (mem_Ioi.mp ht).le)) (hr t)
  have hpos := D.ray_strict F hk hi hv hγ (hs 0) hp₀ (hr 0)
  have hlim : ∃ q, Tendsto γ atTop (𝓝 q) := by
    refine limit_ray hc.continuousOn hf hf₀ hinit.2.2 hconv hpos
      (Real.sqrt_nonneg (b.B (F.i v) (F.i v))) ?_
    intro u hu w _ h C hC hle
    apply ed_le_of_speed g h hc.continuousOn hC
    intro t ht
    exact ⟨hs t, D.speed_bound F (hs t) (hp t (le_trans hu ht.1.le)) (hr t) (hle t ht)⟩
  obtain ⟨y,hy⟩ := hlim
  refine ⟨y,?_,mem_closure_of_tendsto hy (Eventually.of_forall fun t => ⟨t • v,rfl⟩)⟩
  intro h
  have hfin := ((D.smooth_chart F h).continuousAt.tendsto.comp hy).norm
  have hv' : v ≠ 0 := by
    rintro rfl
    erw [map_zero,map_zero,map_zero] at hv
    exact (lt_irrefl _ hv)
  have hbig : Tendsto (fun t => ‖D.chart F (γ t)‖) atTop atTop := by
    simp_rw [he,norm_smul,Real.norm_eq_abs]
    exact (tendsto_abs_atTop_atTop).atTop_mul_const (norm_pos_iff.mpr hv')
  exact not_tendsto_atTop_of_tendsto_nhds hfin hbig

/-- On a connected complete noncompact slice the mixed form vanishes. -/
theorem vanish [PreconnectedSpace M] (hd : 2 ≤ Module.finrank ℝ E)
    (hc :
    let _ : LocallyCompactSpace H := I.locallyCompactSpace
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    CompleteSpace (WithMetric g))
    (hnc : ¬ CompactSpace M) (x : M) (v : TangentSpace I x) :
    b.B (mvfderiv I D.L x v) (mvfderiv I D.K x v) = 0 := by
  by_contra hv
  obtain ⟨P,ha,hk,hi⟩ := D.frame x
  obtain ⟨G,hG,h0,hm,hz⟩ := D.section_exists P hc ha hk
  have hp := D.pole P hc ha hk hi ((D.sign x v).lt_of_ne hv) hG h0 hm hz
  apply hnc
  refine compactSpace_of_section hd (D.isOpen_domain P) (D.isOpen_domain P.flip)
    ?_ (D.local_homeo P) (D.local_homeo P.flip) (fun _ hw => P.inv_inv hw)
    P.tendsto_inv ?_ ?_ ?_ hG hm hz hp
  · exact eq_univ_of_forall fun y => P.cover (D.LL y) (D.ne y)
  · intro y hy
    exact (P.z_zero (D.LL y) hy).trans not_not.symm
  · intro y hy
    exact (P.flip.z_zero (D.LL y) hy).trans not_not.symm
  · intro y hy
    exact P.overlap (D.LL y) hy.1 hy.2

end Slice

end HarnackFlows.Null
