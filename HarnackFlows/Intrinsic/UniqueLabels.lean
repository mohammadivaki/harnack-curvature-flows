import HarnackFlows.Intrinsic.UniqueMotion

/-!
# Uniqueness of the standard labels and of the metric on the cover

The two motions may have different smooth extensions outside the
geometric interval. The label fields agree on the common open time
interval. Continuity of the flows extends the equality to time zero.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

variable {z : M} {t : ℝ} {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D K : Set M}

def Gauss.data (gx : Gauss x) := ofDetSpeed x gx.dim b.flat gx.speed

def Gauss.labels (gx : Gauss x) (dx : CoverData x Γ D) := coverLabels gx.data dx

variable (gx : Gauss x) (gy : Gauss y) (dx : CoverData x Γ D) (dy : CoverData y Γ K)
  (h₀ : position x 0 = position y 0) (hν : normal x 0 = normal y 0)

include gx gy dx dy h₀ hν

theorem speed_eq (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) (z : M) : x.f z t = y.f z t := by
  have he : (fun r => q x y r z) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx, isOpen_Ioo.mem_nhds hy] with r hr hs
    exact congrFun (q_eq_zero gx gy dx dy h₀ hν hr hs) z
  exact sub_eq_zero.mp ((q_dt hx hy hν z).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he))

theorem second_eq_of_initial (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (u v : TangentSpace I z) : x.h (z,t) u v = y.h (z,t) u v := by
  have he (f : NormalStaticFlow I M b.metric) :
      f.h (z,t) u v = b.B (mvfderiv I (normal f t) z u) (mvfderiv I (position f t) z v) := by
    rw [normal_deriv, position_deriv]
    rfl
  rw [he, he, normal_agree hx hy hν, motion_unique gx gy dx dy h₀ hν hx hy]

theorem field_eq (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) (z : M) :
    x.labelField t z = y.labelField t z := by
  have hf : (fun w => x.f w t) = fun w => y.f w t := funext (speed_eq gx gy dx dy h₀ hν hx hy)
  have he : x.W (z,t) (x.labelField t z) = x.W (z,t) (y.labelField t z) := by
    refine x.g_eq_of_eq_all (p := (z,t)) hx fun w => ?_
    rw [x.g_W_eq_h hx,x.g_W_eq_h hx,second_eq_of_initial gx gy dx dy h₀ hν hx hy
      (y.labelField t z) w]
    exact (x.hV_grad (z,t) hx w).trans
      ((congrArg (fun f => mvfderiv I f z w) hf).trans (y.hV_grad (z,t) hy w).symm)
  exact (shape_bijective x (p := (z,t)) hx).injective he

theorem labels_eq (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) (z : M) :
    (gx.labels dx).Φ t z = (gy.labels dy).Φ t z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let γ := fun u => timeDependentFlowOf y.labelField 0 u z
  have hc : Continuous γ :=
    (contMDiff_timeDependentFlowOf dy.complete (n := ⊤) le_top y.labelField_smooth).continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  let F := fun s => timeDependentFlowOf x.labelField s t (γ s)
  have hf : Continuous F :=
    (contMDiff_timeDependentFlowOf dx.complete (n := ⊤) le_top x.labelField_smooth).continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk hc)
  let S := Ioo 0 (min x.T y.T)
  have hh : ∀ u ∈ S, HasMFDerivAt 𝓘(ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (x.labelField u (γ u))) := by
    intro u hu
    have hu₁ : u ∈ Ioo 0 x.T := ⟨hu.1, (lt_min_iff.mp hu.2).1⟩
    have hu₂ : u ∈ Ioo 0 y.T := ⟨hu.1, (lt_min_iff.mp hu.2).2⟩
    rw [field_eq gx gy dx dy h₀ hν hu₁ hu₂]
    exact hasMFDerivAt_timeDependentFlowOf (y.labelField_smooth.of_le (by simp))
      (dy.mem_domain 0 u z)
  have ht : t ∈ S := ⟨hx.1, lt_min hx.2 hy.2⟩
  have he : EqOn F (fun _ => γ t) S := fun _ hs =>
    timeDependentFlowOf_eq_of_hasMFDerivAt (x.labelField_smooth.of_le (by simp)) hh hs ht
  have hpos : 0 < min x.T y.T := ht.1.trans ht.2
  have h : F 0 = γ t := he.closure hf continuous_const
    (by unfold S; rw [closure_Ioo hpos.ne]; exact left_mem_Icc.mpr hpos.le)
  unfold F γ at h
  rw [timeDependentFlowOf_self] at h
  exact h

theorem immersion_eq (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) :
    (fun z => (gx.labels dx).immersion (z,t)) = fun z => (gy.labels dy).immersion (z,t) := by
  funext z
  change position x t ((gx.labels dx).Φ t z) = position y t ((gy.labels dy).Φ t z)
  rw [labels_eq gx gy dx dy h₀ hν hx hy, motion_unique gx gy dx dy h₀ hν hx hy]

omit gy dy h₀ hν in
theorem metric_slice (t : ℝ) (v w : TangentSpace I z) :
    (gx.labels dx).metric (z,t) v w =
      b.B (mvfderiv I (fun a => (gx.labels dx).immersion (a,t)) z v)
        (mvfderiv I (fun a => (gx.labels dx).immersion (a,t)) z w) := by
  have hh : ContMDiff J 𝓘(ℝ,A) ∞ (gx.labels dx).immersion :=
    x.hx_sm.comp (dx.graph_smooth (fl := gx.data))
  have he (u : TangentSpace I z) :
      ((gx.labels dx).dx (z,t) u : A) =
      mvfderiv I (fun a => (gx.labels dx).immersion (a,t)) z u :=
    ((hh (z,t)).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
      (v := (u,(0:ℝ))) rfl
  exact congrArg₂ (fun a c : A => b.B a c) (he v) (he w)

theorem metric_eq (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T)
    (v w : TangentSpace I z) :
    (gx.labels dx).metric (z,t) v w = (gy.labels dy).metric (z,t) v w := by
  rw [metric_slice,metric_slice,immersion_eq gx gy dx dy h₀ hν hx hy]

theorem induced_eq
    (g₀ g₁ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hx : t ∈ Ioo 0 x.T) (hy : t ∈ Ioo 0 y.T) :
    (gx.labels dx).induced g₀ t = (gy.labels dy).induced g₁ t := by
  have hsx := (gx.labels dx).smoothInterior (dx.smooth (fl := gx.data))
  have hsy := (gy.labels dy).smoothInterior (dy.smooth (fl := gy.data))
  ext w u v
  exact ((gx.labels dx).induced_realizes g₀ hsx t hx w u v).trans
    ((metric_eq gx gy dx dy h₀ hν hx hy u v).trans
      ((gy.labels dy).induced_realizes g₁ hsy t hy w u v).symm)

end HarnackFlows.CrossCurvature.Uniqueness
