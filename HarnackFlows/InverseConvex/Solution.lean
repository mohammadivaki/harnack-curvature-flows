import Mathlib.Analysis.Calculus.Deriv.Prod
import HarnackFlows.InverseConvex.Operators

/-!
# The support function and its evolution equation
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def anis : ℕ → ℝ → ℝ
  | 0 => ψ
  | 1 => fun y => ε * (12 + 10*y)
  | 2 => fun _ => 10*ε
  | _+3 => fun _ => 0

theorem anis_deriv (j : ℕ) (y : ℝ) : HasDerivAt (anis j) (anis (j+1) y) y := by
  match j with
  | 0 =>
    have h := (hasDerivAt_id' y)
    convert! (((h.const_mul (12:ℝ)).add ((hasDerivAt_pow 2 y).const_mul 5)).const_mul ε).const_add 1
      using 1
    unfold anis
    push_cast
    ring
  | 1 =>
    convert! (((hasDerivAt_id' y).const_mul 10).const_add 12).const_mul ε using 1
    simp [anis, mul_comm]
  | 2 => exact hasDerivAt_const _ _
  | n+3 => exact hasDerivAt_const _ _

def initial (j : ℕ) : ℝ := if j = 0 then 1 else 0

open Series

def S (j : ℕ) (x : Pt) := initial j + x.1 * anis j x.2 + jet (Z sol) j x
def G (j : ℕ) (x : Pt) := anis j x.2 + dtJet (Z sol) j x

theorem S_initial (j : ℕ) (y : ℝ) : S j (0,y) = initial j := by
  simp [S, jet, term, primitive_zero]

theorem S_deriv (j : ℕ) {x : Pt} (hx : x ∈ box) :
    HasFDerivAt (S j) (jac (G j x) (S (j+1) x)) x := by
  have ht := prod_deriv (x := x) (hasDerivAt_id' x.1) (anis_deriv j x.2)
  convert! (ht.const_add (initial j)).add (jet_deriv (Z sol) j hx) using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [S,G,initial]
  ring

theorem S_continuous (j : ℕ) {x : Pt} (hx : x ∈ box) : ContinuousAt (S j) x :=
  (S_deriv j hx).continuousAt

theorem G_continuous (j : ℕ) {x : Pt} (hx : x ∈ box) : ContinuousAt (G j) x :=
  ((anis_deriv j _).continuousAt.comp continuousAt_snd).add (dtJet_continuous _ _ hx)

theorem S_dy (j : ℕ) {t y : ℝ} (h : (t,y) ∈ box) :
    HasDerivAt (fun a => S j (t,a)) (S (j+1) (t,y)) y := by
  have hd := (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  simpa [Function.comp_def] using (S_deriv j h).comp_hasDerivAt y hd

theorem S_dt (j : ℕ) {t y : ℝ} (h : (t,y) ∈ box) :
    HasDerivAt (fun a => S j (a,y)) (G j (t,y)) t := by
  have hd := (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  simpa [Function.comp_def] using (S_deriv j h).comp_hasDerivAt (f := fun a => (a,y)) t hd

theorem G_dy (j : ℕ) (t : ℝ) {y : ℝ} (h : |y| < 2) :
    HasDerivAt (fun a => G j (t,a)) (G (j+1) (t,y)) y :=
  (anis_deriv j y).add (dtJet_dy _ _ _ h)

def mean (x : Pt) := meanR x.2 (S 0 x) (S 1 x) (S 2 x)
def gap (x : Pt) := deviation x.2 (S 1 x) (S 2 x)
def equatorial (x : Pt) := parallelR x.2 (S 0 x) (S 1 x)
def meridional (x : Pt) := meridianR x.2 (S 0 x) (S 1 x) (S 2 x)
def curvature (x : Pt) := mean x + gap x ^ 2 / (4 * mean x)

theorem mean_initial (y : ℝ) : mean (0,y) = 1 := by
  simp [mean, meanR, parallelR, deviation, S_initial, initial]

theorem gap_initial (y : ℝ) : gap (0,y) = 0 := by
  simp [gap, deviation, S_initial, initial]

theorem equatorial_initial (y : ℝ) : equatorial (0,y) = 1 := by
  simp [equatorial, parallelR, S_initial, initial]

theorem meridional_initial (y : ℝ) : meridional (0,y) = 1 := by
  simp [meridional, meridianR, parallelR, deviation, S_initial, initial]

theorem gap_ev (t : Time) {y : ℝ} (hy : |y| < 2) :
    gap (t.val,y) = ev (V sol) t y := by
  rw [V, ev_add _ _ _ hy, ev_startD t hy, ev_D sol t hy]
  simp only [gap, S, anis, initial, firstD, deviation, Nat.reduceEqDiff, ↓reduceIte]
  ring

theorem mean_ev (t : Time) {y : ℝ} (hy : |y| < 2) :
    mean (t.val,y) = 1 + ev (U sol) t y := by
  rw [U, ev_add _ _ _ hy, ev_startL t hy, ev_L sol t hy]
  simp only [mean, S, anis, ψ, initial, firstL, meanR, parallelR, deviation,
    Nat.reduceEqDiff, ↓reduceIte]
  ring

theorem speed_eq (t : Time) {y : ℝ} (hy : |y| < 2) (hm : mean (t.val,y) ≠ 0) :
    G 0 (t.val,y) = ψ y * curvature (t.val,y) := by
  have hh := equation sol_eq t hy
  rw [← gap_ev t hy, ← mean_ev t hy] at hh
  rw [G, dtJet_value, anis, curvature]
  field_simp
  linear_combination 4 * hh

theorem G_initial_zero {y : ℝ} (hy : |y| < 2) : G 0 (0,y) = ψ y := by
  have h := speed_eq ⟨0,left_mem_Icc.mpr T_pos.le⟩ hy (by simp [mean_initial])
  simpa [curvature, mean_initial, gap_initial] using h

theorem G_initial (j : ℕ) {y : ℝ} (hy : |y| < 2) : G j (0,y) = anis j y := by
  induction j generalizing y with
  | zero => exact G_initial_zero hy
  | succ j ih =>
    have he : (fun a => G j (0,a)) =ᶠ[𝓝 y] anis j := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hy)] with a ha using ih (abs_lt.mpr ha)
    exact (G_dy j 0 hy).unique ((anis_deriv j y).congr_of_eventuallyEq he)

end HarnackFlows.InverseConvex
