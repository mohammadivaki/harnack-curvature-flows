import HarnackFlows.Geometry.NullFrame

/-!
# Limits in the affine charts of the null cone

Inversion is homogeneous of degree minus one and is bounded on the unit
sphere. The null cone formula also shows that bounded affine coordinates
cannot converge to a nonzero vector outside their chart.
-/

open Filter Topology Bornology Metric

namespace HarnackFlows.Null.Frame

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {b : FlatForm A} (F : Frame b V)

/-- The change of chart sends infinity to the origin. -/
theorem tendsto_inv : Tendsto F.inv (cobounded V) (𝓝 0) := by
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have hc : ContinuousOn F.inv (sphere (0 : V) 1) := by
    intro x hx
    have hn : x ≠ 0 := by
      intro h
      simp [h] at hx
    exact ((F.smooth_q.continuous.continuousAt.inv₀
      (F.q_pos hn).ne').smul continuousAt_id).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (max 0 (C/ε)))]
    with x hx
  have hp : 0 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hεx := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hx)
  have he : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hi : F.inv (‖x‖⁻¹ • x) = ‖x‖ • F.inv x := by
    rw [inv,inv,F.q_smul,smul_smul,smul_smul]
    have hq := F.q_pos (norm_pos_iff.mp hp)
    congr 1
    field_simp
  have hh := hC _ he
  rw [hi,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hh
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left (hh.trans_lt hεx) hp.le

/-- A nonzero limit of null vectors with bounded affine coordinates
still lies in the same chart. -/
theorem closed {x : A} {γ : ℕ → A} (h : Tendsto γ atTop (𝓝 x)) (hx : x ≠ 0)
    (hn : ∀ j, b.B (γ j) (γ j) = 0) (hr : ∀ j, F.r (γ j) ≠ 0)
    (hbound : ∃ B : ℝ, ∀ j, ‖F.z (γ j)‖ ≤ B) : F.r x ≠ 0 := by
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨B,hB⟩ := hbound
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0 : V) B).tendsto_subseq
    (x := fun j => F.z (γ j)) (fun j => by rw [mem_closedBall,dist_zero_right]; exact hB j)
  have hh := h.comp hφ.tendsto_atTop
  have hl := ((F.smooth_r.continuous.tendsto x).comp hh).smul
    ((F.smooth_lift.continuous.tendsto v).comp hv)
  have he : Tendsto (γ ∘ φ) atTop (𝓝 (F.r x • F.lift v)) := by
    exact hl.congr' (Eventually.of_forall fun j => (F.formula (hn (φ j)) (hr (φ j))).symm)
  intro hzero
  have hi := tendsto_nhds_unique hh he
  rw [hzero,zero_smul] at hi
  exact hx hi

end HarnackFlows.Null.Frame
