import HarnackFlows.InverseConvex.Geometry
import HarnackFlows.InverseConvex.Speed

/-!
# Principal curvatures of an axially symmetric embedding

The exceptional principal direction, when it exists, lies in the
meridian. At points where the slope vanishes the radii agree, as they
do at the two poles.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.InverseConvex.Axial

open Critical.Ellipsoid

local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "sJet" => HarnackFlows.InverseConvex.S

variable {d : Window} {v : Sphere3} {t : ℝ} {w : TangentSpace I v} {k : ℝ}

theorem eig_eq (ht : t ∈ Ioo 0 d.b) (hw : (D d).W (v,t) w = k • w) :
    incl v w = k • radiusOp t v (incl v w) := by
  have he := W_apply d v ht w
  rw [hw, map_smul] at he
  exact he.symm.trans (congrArg (fun x : V => k • x) (derivative d v ht w))

theorem eig_ne (ht : t ∈ Ioo 0 d.b) (hw : (D d).W (v,t) w = k • w) (hn : w ≠ 0) : k ≠ 0 := by
  intro hk
  have he := eig_eq ht hw
  rw [hk,zero_smul] at he
  exact incl_ne v hn he

theorem meridian (ht : t ∈ Ioo 0 d.b) (hw : (D d).W (v,t) w = k • w)
    (hz : ⟪axis,incl v w⟫ ≠ 0) : k = (meridional (t,y v))⁻¹ := by
  have he := congrArg (inner ℝ axis) (eig_eq ht hw)
  rw [real_inner_smul_right,radius_axis,← mul_assoc] at he
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))

theorem transverse (ht : t ∈ Ioo 0 d.b) (hw : (D d).W (v,t) w = k • w)
    (hn : w ≠ 0) (hz : ⟪axis,incl v w⟫ = 0) : k = (equatorial (t,y v))⁻¹ := by
  have he := eig_eq ht hw
  rw [radius_horizontal _ _ hz, smul_smul] at he
  exact eq_inv_of_mul_eq_one_left
    (smul_left_injective ℝ (incl_ne v hn) (he.symm.trans (one_smul ℝ _).symm))

theorem unique_axis (ht : t ∈ Ioo 0 d.b) (hs : slope (t,y v) ≠ 0) (hw : (D d).W (v,t) w = k • w)
    (hz : ⟪axis,incl v w⟫ ≠ 0) {w' : TangentSpace I v} {k' : ℝ}
    (hw' : (D d).W (v,t) w' = k' • w')
    (ho : (D d).first (v,t) w w' = 0) : ⟪axis,incl v w'⟫ = 0 := by
  have hh : ⟪incl v w, radiusOp t v (incl v w')⟫ = 0 := by
    have hg : ⟪radiusOp t v (incl v w),radiusOp t v (incl v w')⟫ = 0 :=
      (congrArg₂ (inner ℝ (E := V)) (derivative d v ht w) (derivative d v ht w')).symm.trans ho
    rw [eig_eq ht hw, real_inner_smul_left, hg, mul_zero]
  have hi : ⟪incl v w,incl v w'⟫ = 0 := by
    rw [eig_eq ht hw',real_inner_smul_right,hh,mul_zero]
  rw [radiusOp,inner_add_right,real_inner_smul_right,hi,mul_zero,zero_add,
    real_inner_smul_right,real_inner_comm (A v),incl_A] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz)).resolve_left hs

variable (e : Module.Basis (Fin 3) ℝ (TangentSpace I v)) (κ : Critical.Triple)

theorem at_pole (hh : ∀ i, ⟪axis,incl v (e i)⟫ = 0) : y v = 1 := by
  let L : TangentSpace I v →ₗ[ℝ] ℝ := ((innerSL ℝ axis).comp (incl v)).toLinearMap
  have he : L = 0 := e.ext fun i => hh i
  obtain ⟨w, hw⟩ := A_mem v
  have h : ⟪axis,incl v w⟫ = 0 := DFunLike.congr_fun he w
  rw [hw,axis_A] at h
  linarith

theorem principal_index (ht : t ∈ Ioo 0 d.b)
    (ho : ∀ i j, (D d).first (v,t) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, (D d).W (v,t) (e i) = κ i • e i) :
    ∃ i : Fin 3, κ i = (meridional (t,y v))⁻¹ ∧
        ∀ j, j ≠ i → κ j = (equatorial (t,y v))⁻¹ := by
  by_cases hs : slope (t,y v) = 0
  · have hh (j : Fin 3) : κ j = (equatorial (t,y v))⁻¹ := by
      by_cases hz : ⟪axis,incl v (e j)⟫ = 0
      · exact transverse ht (hw j) (e.ne_zero j) hz
      · simpa [meridional_eq,hs] using meridian ht (hw j) hz
    refine ⟨0, ?_, fun j _ => hh j⟩
    simp [meridional_eq,hs,hh]
  by_cases hh : ∀ i, ⟪axis,incl v (e i)⟫ = 0
  · have hR : meridional (t,y v) = equatorial (t,y v) := by
      simp [meridional_eq, at_pole e hh]
    refine ⟨0,?_,fun j _ => transverse ht (hw j) (e.ne_zero j) (hh j)⟩
    rw [hR]
    exact transverse ht (hw 0) (e.ne_zero 0) (hh 0)
  · push Not at hh
    obtain ⟨i,hi⟩ := hh
    refine ⟨i,meridian ht (hw i) hi,fun j hj => transverse ht (hw j) (e.ne_zero j) ?_⟩
    exact unique_axis ht hs (hw i) hi (hw j) ((ho i j).trans (ite_eq_right (Ne.symm hj)))

theorem ordered (ht : t ∈ Ioo 0 d.b)
    (ho : ∀ i j, (D d).first (v,t) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, (D d).W (v,t) (e i) = κ i • e i) :
    ∃ σ : Equiv.Perm (Fin 3), κ ∘ σ = (![meridional (t,y v),equatorial (t,y v),equatorial (t,y v)] : Critical.Triple)⁻¹ := by
  obtain ⟨i,hi,hh⟩ := principal_index e κ ht ho hw
  let σ := Equiv.swap (0 : Fin 3) i
  have h₀ : σ 0 = i := Equiv.swap_apply_left _ _
  have hn : ∀ j : Fin 3, j ≠ 0 → κ (σ j) = (equatorial (t,y v))⁻¹ := by
    intro j hj
    exact hh _ (by rw [← h₀]; exact σ.injective.ne hj)
  refine ⟨σ,?_⟩
  ext j
  fin_cases j
  · exact (congrArg κ h₀).trans hi
  · simpa using hn 1 (by decide)
  · simpa using hn 2 (by decide)

theorem curvature_eq (x : Pt) :
    curvature x = (equatorial x + (meridional x - equatorial x) / 3) +
      ((meridional x - equatorial x) / 3)^2 /
        (4 * (equatorial x + (meridional x - equatorial x) / 3)) := by
  have ha : (meridional x - equatorial x) / 3 = gap x := by
    unfold meridional meridianR equatorial gap
    ring
  rw [ha]
  rfl

theorem speed_eq_principal (ht : t ∈ Ioo 0 d.b)
    (ho : ∀ i j, (D d).first (v,t) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, (D d).W (v,t) (e i) = κ i • e i) :
    (D d).f v t = -(ψ (y v) * (speed.Φ κ)⁻¹) := by
  obtain ⟨σ,hσ⟩ := ordered e κ ht ho hw
  obtain ⟨hg,hr,hm⟩ := d.valid t ht (y v) (bounds v)
  rw [speed_scalar d v ht, speed_eq_good hg, ← speed.Φ_perm κ σ, hσ,
    speed_special hr hm, curvature_eq]

end HarnackFlows.InverseConvex.Axial

