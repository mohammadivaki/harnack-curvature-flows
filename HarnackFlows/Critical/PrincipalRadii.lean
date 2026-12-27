import HarnackFlows.Harnack.Unweighted
import HarnackFlows.Critical.Ellipsoid

/-!
# The speed in a principal frame

The meridian has radius `r * ratio`, and the two transverse radii are
equal to `r`. At a pole all three radii are equal. We verify the speed
law in every principal frame, without choosing a continuous eigenframe.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Critical

namespace Ellipsoid

open Profile

local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

variable {v : S} {t : ℝ} {w : TangentSpace I v} {k : ℝ}

theorem eig_eq (ht : t ∈ Ioo 0 D.T) (hw : D.W (v,t) w = k • w) :
    incl v w = k • radii t v (incl v w) := by
  have he := W_apply v ht w
  rw [hw, map_smul] at he
  exact he.symm.trans (congrArg (fun x : V => k • x) (derivative v t w))

theorem eig_ne (ht : t ∈ Ioo 0 D.T) (hw : D.W (v,t) w = k • w) (hn : w ≠ 0) : k ≠ 0 := by
  intro hk
  have he := eig_eq ht hw
  rw [hk,zero_smul] at he
  exact incl_ne v hn he

theorem meridian (ht : t ∈ Ioo 0 D.T) (hw : D.W (v,t) w = k • w)
    (hz : ⟪axis,incl v w⟫ ≠ 0) : k = (r t (y v) * ratio t (y v))⁻¹ := by
  have he := congrArg (inner ℝ axis) (eig_eq ht hw)
  rw [real_inner_smul_right,radii_axis,← mul_assoc] at he
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))

theorem transverse (ht : t ∈ Ioo 0 D.T) (hw : D.W (v,t) w = k • w)
    (hn : w ≠ 0) (hz : ⟪axis,incl v w⟫ = 0) : k = (r t (y v))⁻¹ := by
  have he := eig_eq ht hw
  rw [radii_horizontal _ _ hz, smul_smul] at he
  exact eq_inv_of_mul_eq_one_left
    (smul_left_injective ℝ (incl_ne v hn) (he.symm.trans (one_smul ℝ _).symm))

theorem unique_axis (ht : t ∈ Ioo 0 D.T) (hw : D.W (v,t) w = k • w)
    (hz : ⟪axis,incl v w⟫ ≠ 0) {w' : TangentSpace I v} {k' : ℝ}
    (hw' : D.W (v,t) w' = k' • w')
    (ho : D.first (v,t) w w' = 0) : ⟪axis,incl v w'⟫ = 0 := by
  have hh : ⟪incl v w, radii t v (incl v w')⟫ = 0 := by
    have hg : ⟪radii t v (incl v w),radii t v (incl v w')⟫ = 0 :=
      (congrArg₂ (inner ℝ (E := V)) (derivative v t w) (derivative v t w')).symm.trans ho
    rw [eig_eq ht hw, real_inner_smul_left, hg, mul_zero]
  have hi : ⟪incl v w,incl v w'⟫ = 0 := by
    rw [eig_eq ht hw',real_inner_smul_right,hh,mul_zero]
  rw [radii,real_inner_smul_right,inner_add_right,hi,zero_add,real_inner_smul_right,
    real_inner_comm (A v),incl_A] at hh
  have hl := (mul_eq_zero.mp hh).resolve_left (r_pos t (bounds v).1).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right hz)).resolve_left
    (div_pos (β_pos t) (q_pos t (bounds v).1)).ne'

variable (e : Module.Basis (Fin 3) ℝ (TangentSpace I v)) (κ : Triple)

theorem at_pole (hh : ∀ i, ⟪axis,incl v (e i)⟫ = 0) : y v = 1 := by
  let L : TangentSpace I v →ₗ[ℝ] ℝ := ((innerSL ℝ axis).comp (incl v)).toLinearMap
  have he : L = 0 := e.ext fun i => hh i
  obtain ⟨w, hw⟩ := A_mem v
  have h : ⟪axis,incl v w⟫ = 0 := DFunLike.congr_fun he w
  rw [hw,axis_A] at h
  linarith

theorem principal_index (ht : t ∈ Ioo 0 D.T)
    (ho : ∀ i j, D.first (v,t) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, D.W (v,t) (e i) = κ i • e i) :
    ∃ i : Fin 3, κ i = (r t (y v) * ratio t (y v))⁻¹ ∧
        ∀ j, j ≠ i → κ j = (r t (y v))⁻¹ := by
  by_cases hh : ∀ i, ⟪axis,incl v (e i)⟫ = 0
  · have hR : ratio t (y v) = 1 := by
      have hb : 0 < 1 + β t := by have := β_pos t; positivity
      rw [at_pole e hh,ratio,q,mul_one,div_self hb.ne']
    refine ⟨0,?_,fun j _ => transverse ht (hw j) (e.ne_zero j) (hh j)⟩
    rw [hR,mul_one]
    exact transverse ht (hw 0) (e.ne_zero 0) (hh 0)
  · push Not at hh
    obtain ⟨i,hi⟩ := hh
    refine ⟨i,meridian ht (hw i) hi,fun j hj => transverse ht (hw j) (e.ne_zero j) ?_⟩
    exact unique_axis ht (hw i) hi (hw j) ((ho i j).trans (ite_eq_right (Ne.symm hj)))

theorem ordered (ht : t ∈ Ioo 0 D.T)
    (ho : ∀ i j, D.first (v,t) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, D.W (v,t) (e i) = κ i • e i) :
    ∃ σ : Equiv.Perm (Fin 3), κ ∘ σ = (r t (y v) • ![ratio t (y v),1,1])⁻¹ := by
  obtain ⟨i,hi,hh⟩ := principal_index e κ ht ho hw
  let σ := Equiv.swap (0 : Fin 3) i
  have h₀ : σ 0 = i := Equiv.swap_apply_left _ _
  have hn : ∀ j : Fin 3, j ≠ 0 → κ (σ j) = (r t (y v))⁻¹ := by
    intro j hj
    exact hh _ (by rw [← h₀]; exact σ.injective.ne hj)
  refine ⟨σ,?_⟩
  ext j
  fin_cases j
  · exact (congrArg κ h₀).trans hi
  · simpa using hn 1 (by decide)
  · simpa using hn 2 (by decide)

theorem speed_eq_principal (ht : t ∈ Ioo 0 D.T)
    (ho : ∀ i j, D.first (v,t) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, D.W (v,t) (e i) = κ i • e i) :
    D.f v t = -(speed.Φ κ)⁻¹ := by
  obtain ⟨σ,hσ⟩ := ordered e κ ht ho hw
  rw [speed_scalar, Profile.speed_eq ht.1.le (bounds v), ← speed.Φ_perm κ σ, hσ]
  rfl

theorem flow_law :
    flow.SpeedLaw speed (-1) (fun _ => 1) (fun _ => 0) (ParallelWeight.constant g 1) := by
  refine ⟨by simp, fun _ h => speed_pos h, fun _ h => speed_mono h,
    fun _ h _ hc => speed_hom h hc, by norm_num, fun _ _ => contDiffAt_const,
    fun _ _ => one_pos, fun _ _ _ => one_pos, ?_⟩
  intro b t ht e κ ho hw
  let t' := slab.time (start + t)
  have he (i : Fin 3) : D.W (b,t') (e i) = κ i • e i :=
    ((D.toInterior regular).onSlab_shape slab start_stop (b,t) (e i)).symm.trans (hw i)
  have hf : flow.f b t = -(speed.Φ κ)⁻¹ :=
    speed_eq_principal e κ (t := t') (slab.mem _) ho he
  rw [hf,realSgn_neg_of_neg (by norm_num),Real.rpow_neg_one]
  change -(speed.Φ κ)⁻¹ = -1 * (1*1) * (speed.Φ κ)⁻¹
  ring

end Ellipsoid

end HarnackFlows.Critical
