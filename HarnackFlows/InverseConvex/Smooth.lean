import HarnackFlows.InverseConvex.Solution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smoothness in the open time interval

Every spatial derivative of the speed is a rational expression in
spatial derivatives of the support function. Induction on the order
of joint differentiability now gives smoothness without a separate
parabolic regularity theorem.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


def good := {x : Pt | x ∈ box ∧ x.1 ∈ Ioo 0 T ∧ 0 < mean x}

theorem mean_continuous {x : Pt} (hx : x ∈ box) : ContinuousAt mean x := by
  have h₀ := S_continuous 0 hx
  have h₁ := S_continuous 1 hx
  have h₂ := S_continuous 2 hx
  unfold mean meanR parallelR deviation
  fun_prop

theorem gap_continuous {x : Pt} (hx : x ∈ box) : ContinuousAt gap x := by
  have h₁ := S_continuous 1 hx
  have h₂ := S_continuous 2 hx
  unfold gap deviation
  fun_prop

theorem good_open : IsOpen good := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hb,ht,hm⟩
  exact inter_mem (box_open.mem_nhds hb)
    (inter_mem (continuousAt_fst (isOpen_Ioo.mem_nhds ht))
      (mean_continuous hb (Ioi_mem_nhds hm)))

theorem speed_eq_good {x : Pt} (hx : x ∈ good) :
    G 0 x = ψ x.2 * curvature x :=
  speed_eq ⟨x.1, Ioo_subset_Icc_self hx.2.1⟩ (box_y hx.1) hx.2.2.ne'

inductive Expr : (Pt → ℝ) → Prop
  | const (a : ℝ) : Expr (fun _ => a)
  | y : Expr Prod.snd
  | jet (j : ℕ) : Expr (S j)
  | add {f g} : Expr f → Expr g → Expr (fun x => f x + g x)
  | sub {f g} : Expr f → Expr g → Expr (fun x => f x - g x)
  | mul {f g} : Expr f → Expr g → Expr (fun x => f x * g x)
  | div {f g} : Expr f → Expr g → (∀ x ∈ good, g x ≠ 0) → Expr (fun x => f x / g x)

namespace Expr

variable {f : Pt → ℝ}

theorem sq (h : Expr f) : Expr (fun x => f x ^ 2) := by
  simp only [pow_two]
  exact h.mul h

theorem dy (h : Expr f) : ∃ f', Expr f' ∧
    ∀ x ∈ good, HasDerivAt (fun a => f (x.1,a)) (f' x) x.2 := by
  induction h with
  | const a => exact ⟨_,const 0,fun _ _ => hasDerivAt_const _ _⟩
  | y => exact ⟨_,const 1,fun _ _ => hasDerivAt_id' _⟩
  | jet j => exact ⟨_,jet (j+1),fun _ h => S_dy j h.1⟩
  | add _ _ u v =>
    obtain ⟨_,ha,da⟩ := u
    obtain ⟨_,hb,db⟩ := v
    exact ⟨_,ha.add hb,fun x hx => (da x hx).add (db x hx)⟩
  | sub _ _ u v =>
    obtain ⟨_,ha,da⟩ := u
    obtain ⟨_,hb,db⟩ := v
    exact ⟨_,ha.sub hb,fun x hx => (da x hx).sub (db x hx)⟩
  | mul hf hg u v =>
    obtain ⟨_,ha,da⟩ := u
    obtain ⟨_,hb,db⟩ := v
    exact ⟨_,(ha.mul hg).add (hf.mul hb),fun x hx => (da x hx).mul (db x hx)⟩
  | div hf hg hn u v =>
    obtain ⟨_,ha,da⟩ := u
    obtain ⟨_,hb,db⟩ := v
    exact ⟨_,((ha.mul hg).sub (hf.mul hb)).div hg.sq (fun x hx => pow_ne_zero _ (hn x hx)),
      fun x hx => (da x hx).div (db x hx) (hn x hx)⟩

theorem smooth (h : Expr f) {x : Pt} (hx : x ∈ good) {n : ℕ}
    (hs : ∀ j, ContDiffAt ℝ n (S j) x) : ContDiffAt ℝ n f x := by
  induction h with
  | const => exact contDiffAt_const
  | y => exact contDiffAt_snd
  | jet j => exact hs j
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ h a b => exact a.div b (h x hx)

theorem gap_expr : Expr gap :=
  ((const 1 |>.sub y).mul (((const 2).mul (jet 1)).add (((const 4).mul y).mul (jet 2)))).div
    (const 3) (by intros; norm_num)

theorem mean_expr : Expr mean :=
  ((jet 0).sub (((const 2).mul y).mul (jet 1))).add gap_expr

theorem speed_expr : Expr (fun x => ψ x.2 * curvature x) :=
  ((const 1).add ((const ε).mul (((const 12).mul y).add ((const 5).mul y.sq)))).mul
    (mean_expr.add (gap_expr.sq.div ((const 4).mul mean_expr)
      fun _ h => mul_ne_zero (by norm_num) h.2.2.ne'))

end Expr

theorem G_expr (j : ℕ) : ∃ f, Expr f ∧ EqOn (G j) f good := by
  induction j with
  | zero => exact ⟨_, Expr.speed_expr, fun _ hx => speed_eq_good hx⟩
  | succ j ih =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hd⟩ := hf.dy
    refine ⟨g,hg,fun x hx => ?_⟩
    have hc : ContinuousAt (fun a => (x.1,a)) x.2 := continuousAt_const.prodMk_nhds continuousAt_id
    have hn : (fun a => G j (x.1,a)) =ᶠ[𝓝 x.2] fun a => f (x.1,a) := by
      filter_upwards [hc (good_open.mem_nhds hx)] with a ha using he ha
    exact (G_dy j x.1 (box_y hx.1)).unique ((hd x hx).congr_of_eventuallyEq hn)

theorem G_smooth_of_S {x : Pt} (hx : x ∈ good) {n : ℕ}
    (hs : ∀ j, ContDiffAt ℝ n (S j) x) (j : ℕ) : ContDiffAt ℝ n (G j) x := by
  obtain ⟨f,hf,he⟩ := G_expr j
  exact (hf.smooth hx hs).congr_of_eventuallyEq
    (by filter_upwards [good_open.mem_nhds hx] with a ha using he ha)

theorem S_smooth_nat {x : Pt} (hx : x ∈ good) (n : ℕ) (j : ℕ) :
    ContDiffAt ℝ n (S j) x := by
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨box,box_open.mem_nhds hx.1,fun _ ha => (S_continuous j ha).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => jac (G j z) (S (j+1) z),
      ⟨box,box_open.mem_nhds hx.1,fun _ h => S_deriv j h⟩, ?_⟩
    exact ((G_smooth_of_S hx ih j).smul contDiffAt_const).add
      ((ih (j+1)).smul contDiffAt_const)

theorem S_smooth (j : ℕ) {x : Pt} (hx : x ∈ good) : ContDiffAt ℝ ∞ (S j) x :=
  contDiffAt_infty.mpr (fun n => S_smooth_nat hx n j)

theorem G_smooth (j : ℕ) {x : Pt} (hx : x ∈ good) : ContDiffAt ℝ ∞ (G j) x :=
  contDiffAt_infty.mpr (fun n => G_smooth_of_S hx (S_smooth_nat hx n) j)

end HarnackFlows.InverseConvex
