import HarnackFlows.InverseConvex.Rise

/-!
# Strict convexity and the comparison at two interior times
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


set_option maxHeartbeats 600000 in
theorem u_continuous {x : Pt} (hx : x ∈ box) (hm : 0 < mean x) :
    ContinuousAt u x := by
  have hc := mean_continuous hx
  have hd := gap_continuous hx
  have ha := G_continuous 0 hx
  have hb := G_continuous 1 hx
  have he := G_continuous 2 hx
  have hn : 4 * mean x ≠ 0 := by positivity
  have hn' : (4 * mean x)^2 ≠ 0 := pow_ne_zero _ hn
  have hk : ContinuousAt curvature x := by
    unfold curvature
    fun_prop (disch := assumption)
  have hua : ContinuousAt meanG x := by unfold meanG meanR parallelR deviation; fun_prop
  have hub : ContinuousAt gapG x := by unfold gapG deviation; fun_prop
  have hv : ContinuousAt (fun z => variation (mean z) (gap z) (meanG z) (gapG z)) x := by
    unfold variation
    fun_prop (disch := assumption)
  exact hv.div hk (curvature_pos hm).ne'

theorem y_lt {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : |y| < 2 := by
  rw [abs_of_nonneg hy.1]
  exact hy.2.trans_lt (by norm_num)

theorem initial_box {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ((0:ℝ),y) ∈ box :=
  box_mem ⟨0,left_mem_Icc.mpr T_pos.le⟩ (y_lt hy)

theorem tube {s : Set Pt} (hs : ∀ y ∈ Icc (0:ℝ) 1, s ∈ 𝓝 ((0:ℝ),y)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1, (t,y) ∈ s := by
  have hh : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ interior s := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hs y hy)
  obtain ⟨a,b,ha,_,h₁,h₂,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hh
  filter_upwards [ha.mem_nhds (h₁ (mem_singleton _))] with t ht
  exact fun y hy => interior_subset (h (show (t,y) ∈ a ×ˢ b from ⟨ht,h₂ hy⟩))

def valid (t y : ℝ) := (t,y) ∈ good ∧ 0 < equatorial (t,y) ∧ 0 < meridional (t,y)

theorem exists_valid : ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioo 0 b, ∀ y ∈ Icc (0:ℝ) 1, valid t y := by
  let s := {x : Pt | x ∈ box ∧ 0 < mean x ∧ 0 < equatorial x ∧ 0 < meridional x}
  have hh : ∀ y ∈ Icc (0:ℝ) 1, s ∈ 𝓝 ((0:ℝ),y) := by
    intro y hy
    have h := initial_box hy
    have h₀ := S_continuous 0 h
    have h₁ := S_continuous 1 h
    have h₂ := S_continuous 2 h
    have he : ContinuousAt equatorial (0,y) := by
      unfold equatorial parallelR
      fun_prop
    have hm : ContinuousAt meridional (0,y) := by
      unfold meridional meridianR parallelR deviation
      fun_prop
    exact inter_mem (box_open.mem_nhds h)
      (inter_mem (mean_continuous h (Ioi_mem_nhds (by rw [mean_initial]; exact one_pos)))
        (inter_mem (he (Ioi_mem_nhds (by rw [equatorial_initial]; exact one_pos)))
          (hm (Ioi_mem_nhds (by rw [meridional_initial]; exact one_pos)))))
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1, valid t y := by
    filter_upwards [(tube hh).filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT T_pos] with t ht ht'
    intro y hy
    obtain ⟨hb,hm,he,hr⟩ := ht y hy
    exact ⟨⟨hb,ht',hm⟩,he,hr⟩
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  exact ⟨b,hb,fun _ ht => hb' ht⟩

theorem early_upper {c : ℝ} (hc : 1 + 8*ε < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1, u (t,y) < c := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply tube (s := {x | u x < c})
  intro y hy
  have hh : u (0,y) < c := by
    rw [u_initial (y_lt hy), firstL]
    exact (sub_le_self _ (mul_nonneg (by have := ε_pos; positivity) (sq_nonneg _))).trans_lt hc
  exact u_continuous (initial_box hy) (by rw [mean_initial]; exact one_pos) (Iio_mem_nhds hh)

structure Comparison where
  b : ℝ
  hb : 0 < b
  regular : ∀ t ∈ Ioo 0 b, ∀ y ∈ Icc (0:ℝ) 1, valid t y
  first : ℝ
  second : ℝ
  bound : ℝ
  pos : 0 < first
  lt : first < second
  last : second < b
  upper : ∀ y ∈ Icc (0:ℝ) 1, u (first,y) < bound
  lower : bound < u (second,0)

theorem comparison_exists : Nonempty Comparison := by
  obtain ⟨b,hb,hv⟩ := exists_valid
  obtain ⟨t₂,hu,ht₂⟩ := (u_rise.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb))).exists
  obtain ⟨c,hc,hc'⟩ := exists_between hu
  obtain ⟨t₁,he,ht₁⟩ := ((early_upper hc).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht₂.1))).exists
  exact ⟨⟨b,hb,hv,t₁,t₂,c,ht₁.1,ht₁.2,ht₂.2,he,hc'⟩⟩

theorem Comparison.increase (d : Comparison) {α : Type*} (p : α → ℝ)
    (hp : ∀ a, p a ∈ Icc (0:ℝ) 1) (a₀ : α) (h₀ : p a₀ = 0) :
    (⨆ a, u (d.first,p a)) < ⨆ a, u (d.second,p a) := by
  let : Nonempty α := ⟨a₀⟩
  have hc : ContinuousOn (fun y => u (d.second,y)) (Icc (0:ℝ) 1) := by
    intro y hy
    have hh := (d.regular d.second ⟨d.pos.trans d.lt,d.last⟩ y hy).1
    have hg : ContinuousAt (fun z => (d.second,z)) y :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact ((u_continuous hh.1 hh.2.2).comp hg).continuousWithinAt
  have hb : BddAbove (range fun a => u (d.second,p a)) := by
    refine (isCompact_Icc.image_of_continuousOn hc).bddAbove.mono ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨p a,hp a,rfl⟩
  refine lt_of_le_of_lt (ciSup_le fun a => (d.upper _ (hp a)).le) ?_
  have hh := le_ciSup hb a₀
  rw [h₀] at hh
  exact d.lower.trans_le hh

def comparison : Comparison := Classical.choice comparison_exists

end HarnackFlows.InverseConvex
