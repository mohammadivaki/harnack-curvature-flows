import HarnackFlows.Curvature.InvariantOperator

/-!
# Second derivatives along families

For a function with two derivatives within a set, its value and first
two derivatives along smooth families through a given point agree with
those of a single quadratic polynomial at that point.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem line_deriv (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)

theorem second_within {s : Set F} {g : F → ℝ} {a : F → F →L[ℝ] ℝ}
    {B : F →L[ℝ] F →L[ℝ] ℝ} {h : E → F} {x : E}
    (hg : ∀ z ∈ s, HasFDerivWithinAt g (a z) s z)
    (ha : HasFDerivWithinAt a B s (h x))
    (hh : ContDiffAt ℝ 2 h x) (hm : ∀ᶠ y in 𝓝 x, h y ∈ s) (v : E) :
    secondDirDeriv (g ∘ h) x v =
      B (fderiv ℝ h x v) (fderiv ℝ h x v) + a (h x) (fderiv ℝ (fderiv ℝ h) x v v) := by
  let γ : ℝ → E := fun t => x + t • v
  have hd : HasDerivAt γ v 0 := line_deriv _ _ _
  have hx : γ 0 = x := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := hx ▸ hd.continuousAt.tendsto
  have da := ha.comp_hasFDerivAt x (hh.differentiableAt (by simp)).hasFDerivAt hm
  have da' : HasDerivAt ((a ∘ h) ∘ γ) (B (fderiv ℝ h x v)) 0 :=
    da.comp_hasDerivAt_of_eq 0 hd hx.symm
  have dh := (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dh' : HasDerivAt ((fderiv ℝ h) ∘ γ) (fderiv ℝ (fderiv ℝ h) x v) 0 :=
    dh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hx.symm
  have dv := dh'.clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero,add_zero] at dv
  have d := da'.clm_apply dv
  simp only [Function.comp_apply,hx] at d
  unfold secondDirDeriv
  refine (d.congr_of_eventuallyEq ?_).deriv
  have hh' := hh.eventually (by norm_num)
  filter_upwards [ht.eventually hh',ht.eventually (eventually_eventually_nhds.mpr hm)]
    with t h₁ h₂
  exact congrArg (fun L => L v) ((hg _ h₂.self_of_nhds).comp_hasFDerivAt (γ t)
    (h₁.differentiableAt (by simp)).hasFDerivAt h₂).fderiv

theorem second_comp {g : F → ℝ} {h : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g (h x)) (hh : ContDiffAt ℝ 2 h x) (v : E) :
    secondDirDeriv (g ∘ h) x v =
      secondDirDeriv g (h x) (fderiv ℝ h x v) +
      fderiv ℝ g (h x) (fderiv ℝ (fderiv ℝ h) x v v) := by
  rw [secondDirDeriv_eq_fderiv2 hg]
  let s := {z | ContDiffAt ℝ 2 g z}
  have hm : ∀ᶠ y in 𝓝 x, h y ∈ s :=
    hh.continuousAt.eventually (hg.eventually (by norm_num))
  exact second_within (s := s)
    (fun z hz => ((show ContDiffAt ℝ 2 g z from hz).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    hh hm v

def quad (p : F) (c : ℝ) (L : F →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ) (z : F) :=
  c + L (z-p) + B (z-p) (z-p) / 2

variable (p : F) (c : ℝ) (L : F →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)

theorem quad_smooth : ContDiff ℝ ∞ (quad p c L B) := by unfold quad; fun_prop

theorem quad_line (v : F) (t : ℝ) :
    fderiv ℝ (quad p c L B) (p + t • v) v = L v + t * B v v := by
  have hl := line_deriv p v t
  have h := (quad_smooth p c L B).differentiable (by simp) (p + t • v)
  have he : (fun s : ℝ => quad p c L B (p + s • v)) =
      (fun s : ℝ => c + s * L v + s^2 * B v v / 2) := by
    funext s
    simp [quad,smul_eq_mul]
    ring
  have d : HasDerivAt (fun s : ℝ => quad p c L B (p+s • v)) (L v + t * B v v) t := by
    rw [he]
    convert! (((hasDerivAt_id' t).mul_const (L v)).const_add c).add
      (((hasDerivAt_pow 2 t).mul_const (B v v)).div_const 2) using 1
    norm_num
    ring
  exact (h.hasFDerivAt.comp_hasDerivAt (l := quad p c L B) (f := fun s : ℝ => p + s • v) t hl).unique d

theorem quad_first : fderiv ℝ (quad p c L B) p = L := by
  apply ContinuousLinearMap.ext
  intro v
  simpa using quad_line p c L B v 0

theorem quad_second (v : F) : secondDirDeriv (quad p c L B) p v = B v v := by
  unfold secondDirDeriv
  simp_rw [quad_line]
  simp

theorem second_jet_within {s : Set F} {g : F → ℝ} {a : F → F →L[ℝ] ℝ}
    {B : F →L[ℝ] F →L[ℝ] ℝ} {h : E → F} {x : E}
    (hg : ∀ z ∈ s, HasFDerivWithinAt g (a z) s z)
    (ha : HasFDerivWithinAt a B s (h x))
    (hh : ContDiffAt ℝ 2 h x) (hm : ∀ᶠ y in 𝓝 x, h y ∈ s) :
    let q := quad (h x) (g (h x)) (a (h x)) B
    (q ∘ h) x = (g ∘ h) x ∧ fderiv ℝ (q ∘ h) x = fderiv ℝ (g ∘ h) x ∧
      ∀ v, secondDirDeriv (q ∘ h) x v = secondDirDeriv (g ∘ h) x v := by
  let q := quad (h x) (g (h x)) (a (h x)) B
  have hq : ContDiffAt ℝ 2 q (h x) := (quad_smooth _ _ _ _).contDiffAt.of_le (by simp)
  have hd := hh.differentiableAt (by simp)
  refine ⟨by simp [quad],?_,fun v => ?_⟩
  · rw [fderiv_comp _ (hq.differentiableAt (by simp)) hd,quad_first]
    exact ((hg _ hm.self_of_nhds).comp_hasFDerivAt x hd.hasFDerivAt hm).fderiv.symm
  · rw [second_comp hq hh v,second_within hg ha hh hm v]
    unfold q
    rw [quad_first,quad_second]

end HarnackFlows.Invariant

