import HarnackFlows.InverseConvex.Monomials

/-!
# Joint differentiation of the series

Here $t$ is the first coordinate and $y$ the second. Extending the
right hand side of the scalar equation by its endpoint values gives
a differentiable primitive on both sides of $t=0$.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.InverseConvex


abbrev Pt := ℝ × ℝ
abbrev Dual := Pt →L[ℝ] ℝ

def box : Set Pt := Ioo (-1) 1 ×ˢ Ioo (-2) 2

theorem box_open : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
theorem box_connected : IsPreconnected box :=
  (isPreconnected_Ioo).prod isPreconnected_Ioo

theorem box_t {x : Pt} (hx : x ∈ box) : |x.1| < 1 := abs_lt.mpr hx.1
theorem box_y {x : Pt} (hx : x ∈ box) : |x.2| < 2 := abs_lt.mpr hx.2

theorem box_mem (t : Time) {y : ℝ} (hy : |y| < 2) : (t.val,y) ∈ box :=
  ⟨⟨lt_of_lt_of_le (by norm_num) t.property.1,
     t.property.2.trans_lt (by norm_num [T])⟩,abs_lt.mp hy⟩

def jac (a b : ℝ) : Dual :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem jac_apply (a b : ℝ) (x : Pt) : jac a b x = a*x.1 + b*x.2 := rfl

theorem jac_norm (a b : ℝ) : ‖jac a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [jac_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)

theorem jac_tsum {a b : ℕ → ℝ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) :
    (∑' n, jac (a n) (b n)) = jac (∑' n, a n) (∑' n, b n) := by
  have hs : Summable (fun n => jac (a n) (b n)) :=
    Summable.of_norm_bounded (ha.add hb) fun n => jac_norm _ _
  apply ContinuousLinearMap.ext
  intro x
  change ContinuousLinearMap.apply ℝ ℝ x _ = _
  rw [ContinuousLinearMap.map_tsum _ hs]
  simp only [ContinuousLinearMap.apply_apply]
  simp only [jac_apply]
  rw [((ha.of_norm).mul_right _).tsum_add ((hb.of_norm).mul_right _),
    tsum_mul_right, tsum_mul_right]

theorem prod_deriv {f g : ℝ → ℝ} {a b : ℝ} {x : Pt}
    (hf : HasDerivAt f a x.1) (hg : HasDerivAt g b x.2) :
    HasFDerivAt (fun z : Pt => f z.1 * g z.2)
      (jac (a * g x.2) (f x.1 * b)) x := by
  convert! (hf.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).mul
    (hg.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))) using 1
  apply ContinuousLinearMap.ext
  intro w
  simp
  ring

namespace Series

def dtTerm (z : Series) (j n : ℕ) (x : Pt) := extend (z n) x.1 * basis n j x.2

def term (z : Series) (j n : ℕ) (x : Pt) := primitive (z n) x.1 * basis n j x.2

def jet (z : Series) (j : ℕ) (x : Pt) := ∑' n, term z j n x
def dtJet (z : Series) (j : ℕ) (x : Pt) := ∑' n, dtTerm z j n x

variable (z : Series) (j n : ℕ) {x : Pt}

theorem dtTerm_le (hx : |x.2| < 2) :
    ‖dtTerm z j n x‖ ≤ ‖z‖ * majorant j n := by
  rw [dtTerm, norm_mul]
  exact mul_le_mul ((extend_bound _ _).trans (component_le z n))
    (basis_le n j hx) (norm_nonneg _) (norm_nonneg _)

theorem term_le_box (hx : x ∈ box) :
    ‖term z j n x‖ ≤ ‖z‖ * majorant j n := by
  rw [term, norm_mul]
  have ha := (primitive_bound (z n) x.1).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (box_t hx).le).trans (component_le z n))
  exact mul_le_mul ha (basis_le n j (box_y hx)) (norm_nonneg _) (norm_nonneg _)

theorem dtTerm_sum (hx : |x.2| < 2) :
    Summable (fun n => ‖dtTerm z j n x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => dtTerm_le z j n hx)
    ((majorant_summable j).mul_left ‖z‖)

theorem term_sum (hx : x ∈ box) :
    Summable (fun n => ‖term z j n x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => term_le_box z j n hx)
    ((majorant_summable j).mul_left ‖z‖)

theorem term_deriv (x : Pt) :
    HasFDerivAt (term z j n)
      (jac (dtTerm z j n x) (term z (j+1) n x)) x :=
  prod_deriv (primitive_deriv _ _) (basis_deriv _ _ _)

theorem jet_deriv (hx : x ∈ box) :
    HasFDerivAt (jet z j) (jac (dtJet z j x) (jet z (j+1) x)) x := by
  have hh : (∑' n, jac (dtTerm z j n x) (term z (j+1) n x)) =
      jac (dtJet z j x) (jet z (j+1) x) :=
    jac_tsum (dtTerm_sum z j (box_y hx)) (term_sum z (j+1) hx)
  rw [← hh]
  refine hasFDerivAt_tsum_of_isPreconnected (f := term z j)
    (f' := fun n w => jac (dtTerm z j n w) (term z (j+1) n w))
    (((majorant_summable j).mul_left ‖z‖).add ((majorant_summable (j+1)).mul_left ‖z‖))
    box_open box_connected (fun n w _ => term_deriv z j n w)
    (fun n w hw => ?_) hx (term_sum z j hx).of_norm hx
  exact (jac_norm _ _).trans (add_le_add (dtTerm_le _ _ _ (box_y hw))
    (term_le_box _ _ _ hw))

theorem dtJet_continuous (hx : x ∈ box) : ContinuousAt (dtJet z j) x := by
  have hc : ContinuousOn (dtJet z j) box := by
    refine continuousOn_tsum (f := dtTerm z j)
      (fun n => ?_) ((majorant_summable j).mul_left ‖z‖)
      (fun n w hw => dtTerm_le _ _ _ (box_y hw))
    exact (((extend_continuous (z n)).comp continuous_fst).mul
      ((basis_continuous n j).comp continuous_snd)).continuousOn
  exact hc.continuousAt (box_open.mem_nhds hx)

theorem dtJet_dy (t : ℝ) {y : ℝ} (hy : |y| < 2) :
    HasDerivAt (fun a => dtJet z j (t,a)) (dtJet z (j+1) (t,y)) y := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n a => dtTerm z j n (t,a)) (g' := fun n a => dtTerm z (j+1) n (t,a))
    ((majorant_summable (j+1)).mul_left ‖z‖) isOpen_Ioo isPreconnected_Ioo
    (fun n a _ => (basis_deriv n j a).const_mul (extend (z n) t)) (fun n a ha => ?_)
    (abs_lt.mp hy) (dtTerm_sum z j (x := (t,y)) hy).of_norm (abs_lt.mp hy)
  exact dtTerm_le _ _ _ (abs_lt.mpr ha)

end Series

end HarnackFlows.InverseConvex
