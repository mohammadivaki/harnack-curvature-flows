import HarnackFlows.Curvature.OperatorFunctions

/-!
# Supporting planes for a concave function of three radii

For a triangle with side lengths x, y and z, let a, b and c denote
the cosines of the opposite angles. The three unit directions along
its oriented edges have Gram matrix with off-diagonal entries −a, −b
and −c. We also allow a degenerate triangle.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Critical


abbrev Triple := Fin 3 → ℝ

def gram (a b c u v w : ℝ) : ℝ :=
  u ^ 2 + v ^ 2 + w ^ 2 - 2 * (a * v * w + b * w * u + c * u * v)

/-- Positive semidefiniteness of the Gram matrix and the bounds on the cosines. -/
structure Admissible (a b c : ℝ) : Prop where
  ha : a ≤ 1
  hb : b ≤ 1
  hc : c ≤ 1
  psd : ∀ u v w, 0 ≤ gram a b c u v w

def deficit (x y z : ℝ) : ℝ :=
  max 0 (max (x-y-z) (max (y-z-x) (z-x-y)))

def triangle (x y z : ℝ) : ℝ := (-x+y+z) * (-y+z+x) * (-z+x+y)

def cosine (x y z : ℝ) := (y^2 + z^2 - x^2) / (2 * y * z)

variable {a b c x y z : ℝ}

theorem gram_cyclic (a b c u v w : ℝ) : gram a b c u v w = gram b c a v w u := by
  unfold gram
  ring

theorem Admissible.rotate (h : Admissible a b c) : Admissible b c a :=
  ⟨h.hb,h.hc,h.ha,fun u v w => by rw [← gram_cyclic]; exact h.psd w u v⟩

theorem Admissible.le_gram (h : Admissible a b c) (hy : 0 < y) (hz : 0 < z)
    (hx : y + z ≤ x) : (x-y-z) ^ 2 ≤ gram a b c x y z := by
  have h₀ : 0 ≤ x - y - z := by linarith
  have h₁ : x - y - z ≤ x - b * z - c * y := by
    linarith [mul_le_mul_of_nonneg_right h.hb hz.le, mul_le_mul_of_nonneg_right h.hc hy.le]
  have he : gram a b c x y z = (x-b*z-c*y)^2 + gram a b c (b*z+c*y) y z := by
    unfold gram
    ring
  rw [he]
  exact (pow_le_pow_left₀ h₀ h₁ 2).trans (le_add_of_nonneg_right (h.psd _ _ _))

theorem deficit_x (hx : y + z ≤ x) (hy : 0 < y) (hz : 0 < z) : deficit x y z = x-y-z := by
  unfold deficit
  rw [max_eq_left (show max (y-z-x) (z-x-y) ≤ x-y-z from max_le (by linarith) (by linarith))]
  exact max_eq_right (by linarith)

theorem deficit_cyclic (x y z : ℝ) : deficit x y z = deficit y z x := by
  unfold deficit
  rw [max_comm (x-y-z), max_assoc]

theorem deficit_zero (h₁ : x ≤ y+z) (h₂ : y ≤ z+x) (h₃ : z ≤ x+y) :
    deficit x y z = 0 := by
  exact max_eq_left (max_le (by linarith) (max_le (by linarith) (by linarith)))

theorem Admissible.deficit_sq (h : Admissible a b c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    deficit x y z ^ 2 ≤ gram a b c x y z := by
  by_cases h₁ : y + z ≤ x
  · rw [deficit_x h₁ hy hz]
    exact h.le_gram hy hz h₁
  by_cases h₂ : z + x ≤ y
  · rw [deficit_cyclic, deficit_x h₂ hz hx, gram_cyclic]
    exact h.rotate.le_gram hz hx h₂
  by_cases h₃ : x + y ≤ z
  · rw [deficit_cyclic, deficit_cyclic y, deficit_x h₃ hx hy, gram_cyclic, gram_cyclic b]
    exact h.rotate.rotate.le_gram hx hy h₃
  rw [deficit_zero (not_le.mp h₁).le (not_le.mp h₂).le (not_le.mp h₃).le, zero_pow (by decide : 2 ≠ 0)]
  exact h.psd _ _ _

theorem triangle_cyclic (x y z : ℝ) : triangle x y z = triangle y z x := by
  unfold triangle
  ring

theorem triangle_nonpos (hy : 0 < y) (hz : 0 < z) (h : y + z ≤ x) :
    triangle x y z ≤ 0 := by
  unfold triangle
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)

theorem triangle_pos_iff (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < triangle x y z ↔ x < y+z ∧ y < z+x ∧ z < x+y := by
  constructor
  · intro h
    refine ⟨lt_of_not_ge (fun h₁ => (triangle_nonpos hy hz h₁).not_gt h), ?_, ?_⟩
    · rw [triangle_cyclic] at h
      exact lt_of_not_ge fun h₂ => (triangle_nonpos hz hx h₂).not_gt h
    · rw [triangle_cyclic, triangle_cyclic y] at h
      exact lt_of_not_ge fun h₃ => (triangle_nonpos hx hy h₃).not_gt h
  · rintro ⟨h₁,h₂,h₃⟩
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem cosine_lt_one (hy : 0 < y) (hz : 0 < z) (h₂ : y < z+x) (h₃ : z < x+y) :
    cosine x y z < 1 := by
  rw [cosine, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₃)]

theorem cosine_neg_one_lt (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h₁ : x < y+z) :
    -1 < cosine x y z := by
  rw [cosine, lt_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h₁ hx.le (by decide : 2 ≠ 0)]

theorem gram_cosines (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (u v w : ℝ) :
    gram (cosine x y z) (cosine y z x) (cosine z x y) u v w =
      (u - cosine z x y * v - cosine y z x * w)^2 +
        (1 - (cosine z x y)^2) * (v - y/z * w)^2 := by
  unfold gram cosine
  field_simp
  ring

theorem admissible_cosines (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : x < y+z) (h₂ : y < z+x) (h₃ : z < x+y) :
    Admissible (cosine x y z) (cosine y z x) (cosine z x y) := by
  have hc := cosine_lt_one hx hy h₁ h₂
  refine ⟨(cosine_lt_one hy hz h₂ h₃).le, (cosine_lt_one hz hx h₃ h₁).le, hc.le, ?_⟩
  intro u v w
  rw [gram_cosines hx hy hz]
  have h₀ : 0 ≤ 1 - (cosine z x y)^2 := by
    have hm := cosine_neg_one_lt hz hx hy h₃
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hm)]
  positivity

theorem gram_vanishes (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    gram (cosine x y z) (cosine y z x) (cosine z x y) x y z = 0 := by
  unfold gram cosine
  field_simp
  ring

theorem gram_line (u v w : ℝ) : gram (-1) 1 1 u v w = (u-v-w)^2 := by
  unfold gram
  ring

theorem admissible_line : Admissible (-1) 1 1 := by
  refine ⟨by norm_num,le_rfl,le_rfl,fun u v w => ?_⟩
  rw [gram_line]
  exact sq_nonneg _

/-- For positive x, y and z, the smallest Gram quadratic form on this
vector is the square of the deficit in the triangle inequalities. -/
theorem exists_contact (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ a b c : ℝ, Admissible a b c ∧ gram a b c x y z = deficit x y z ^ 2 ∧
      (0 < triangle x y z → a < 1 ∧ b < 1 ∧ c < 1) := by
  by_cases h₁ : y + z ≤ x
  · refine ⟨-1,1,1,admissible_line,?_,fun h => False.elim ((triangle_nonpos hy hz h₁).not_gt h)⟩
    rw [deficit_x h₁ hy hz, gram_line]
  by_cases h₂ : z + x ≤ y
  · refine ⟨1,-1,1,admissible_line.rotate.rotate,?_,?_⟩
    · rw [deficit_cyclic, deficit_x h₂ hz hx, gram_cyclic, gram_line]
    · rw [triangle_cyclic]
      exact fun h => False.elim ((triangle_nonpos hz hx h₂).not_gt h)
  by_cases h₃ : x + y ≤ z
  · refine ⟨1,1,-1,admissible_line.rotate,?_,?_⟩
    · rw [deficit_cyclic, deficit_cyclic y, deficit_x h₃ hx hy, gram_cyclic, gram_cyclic _ _ 1 y,
        gram_line]
    · rw [triangle_cyclic, triangle_cyclic y]
      exact fun h => False.elim ((triangle_nonpos hx hy h₃).not_gt h)
  push Not at h₁ h₂ h₃
  refine ⟨_,_,_,admissible_cosines hx hy hz h₁ h₂ h₃,?_,fun _ =>
    ⟨cosine_lt_one hy hz h₂ h₃, cosine_lt_one hz hx h₃ h₁, cosine_lt_one hx hy h₁ h₂⟩⟩
  rw [deficit_zero h₁.le h₂.le h₃.le, gram_vanishes hx hy hz]
  norm_num

def scalarK (x y z : ℝ) :=
  ((x+y+z)^2 - 2 * (x^2 + y^2 + z^2) + deficit x y z ^ 2) / (3*x*y*z)

theorem scalarK_cyclic (x y z : ℝ) : scalarK x y z = scalarK y z x := by
  unfold scalarK
  rw [deficit_cyclic]
  congr 1 <;> ring

theorem scalarK_line (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : y+z ≤ x) :
    scalarK x y z = (4/3)*x⁻¹ := by
  rw [scalarK, deficit_x h hy hz]
  field_simp
  ring

theorem scalarK_strict (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 < triangle x y z) :
    scalarK x y z = ((x+y+z)^2 - 2 * (x^2 + y^2 + z^2)) / (3*x*y*z) := by
  obtain ⟨h₁,h₂,h₃⟩ := (triangle_pos_iff hx hy hz).mp ht
  rw [scalarK, deficit_zero h₁.le h₂.le h₃.le]
  ring

/-- The gap to a supporting plane is the excess in the Gram inequality. -/
theorem plane_gap (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (a b c : ℝ) :
    2/3*(1-a)*x⁻¹ + 2/3*(1-b)*y⁻¹ + 2/3*(1-c)*z⁻¹ - scalarK x y z =
      (gram a b c x y z - deficit x y z ^ 2) / (3*x*y*z) := by
  unfold scalarK gram
  field_simp
  ring

end HarnackFlows.Critical
