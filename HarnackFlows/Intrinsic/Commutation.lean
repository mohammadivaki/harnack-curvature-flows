import HarnackFlows.Intrinsic.MovingFrame

/-!
# Commuting the time derivative with the spatial connection

The torsion identity and Codazzi equation make the commutator symmetric.
Metric compatibility makes its contraction skew in the last two slots.
This gives the commutation formula without a choice of space-time immersion.
We then differentiate the Gauss equation.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

lemma twice_zero {a : R} (ha : a + a = 0) : a = 0 := by
  have h : (2 : ℝ) • a = 0 := by simpa only [two_smul] using ha
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

namespace ChartFlow

variable (m : ChartFlow R) (X Y Z W : Vec3 R)

/-- The defect in the commutation formula. -/
def defect (X Y : Vec3 R) : Vec3 R :=
  m.δ (m.cov X Y) - m.cov (m.J X) Y - m.cov X (m.δ Y)

lemma defect_symm : m.defect X Y = m.defect Y X := by
  have h := m.J_bracket X Y
  rw [← torsion, ← torsion, ← torsion, J_sub] at h
  have h' := m.B_codazzi X Y
  rw [← torsion, Matrix.mulVec_sub] at h'
  simp only [defect, δ, cov_add_right]
  rw [sub_eq_iff_eq_add.mp h, sub_eq_iff_eq_add.mp h']
  abel

lemma defect_skew : m.g (m.defect X Y) Z + m.g (m.defect X Z) Y = 0 := by
  have h := m.T_along X (m.g Y Z)
  rw [metric, map_add, T_metric, T_metric, metric, T_metric, map_add, metric, metric] at h
  rw [m.g_symm _ Y]
  simp only [defect, map_sub, LinearMap.sub_apply]
  linear_combination h

/-- The metric identifies the defect with a tensor symmetric in its first
two and skew in its last two arguments. -/
lemma defect_zero : m.defect X Y = 0 := by
  apply m.g_sep
  intro Z
  have h₁ := m.defect_skew X Y Z
  have h₂ := m.defect_skew Y Z X
  have h₃ := m.defect_skew Z X Y
  rw [m.defect_symm Y X] at h₂
  rw [m.defect_symm Z X, m.defect_symm Z Y] at h₃
  apply twice_zero
  linear_combination h₁ + h₂ - h₃

theorem δ_cov :
    m.δ (m.cov X Y) = m.cov (m.J X) Y + m.cov X (m.δ Y) := by
  have h := m.defect_zero X Y
  unfold defect at h
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h
  exact h

def rm (X Y Z : Vec3 R) : Vec3 R :=
  m.cov X (m.cov Y Z) - m.cov Y (m.cov X Z) - m.cov (m.d.bracket X Y) Z

/-- Time variation of the curvature operator in the moving frame. -/
theorem δ_rm :
    m.δ (m.rm X Y Z) =
      m.rm (m.J X) Y Z + m.rm X (m.J Y) Z + m.rm X Y (m.δ Z) := by
  simp only [rm, δ_sub, δ_cov, J_bracket, cov_add, cov_add_right]
  abel

lemma gauss_four :
    m.g (m.rm X Y Z) W = m.h X Z * m.h Y W - m.h Y Z * m.h X W := by
  rw [rm, gauss]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, shape]

/-- Difference between the time derivative of the shape operator and
its expected value in the normal-static labels. -/
def K (X : Vec3 R) := m.δ (m.A *ᵥ X) - m.A *ᵥ m.J X

def L (X Z : Vec3 R) := m.g (m.K X) Z

lemma T_h :
    m.T (m.h X Z) = m.h (m.J X) Z + m.h X (m.δ Z) + m.L X Z := by
  simp only [L, K, ← shape, T_metric, map_sub, LinearMap.sub_apply]
  abel

/-- Differentiating the Gauss equation uses only the variation of the
connection just established. -/
theorem variation_gauss :
    m.L X Z * m.h Y W + m.h X Z * m.L Y W -
      m.L Y Z * m.h X W - m.h Y Z * m.L X W = 0 := by
  have h := m.T_metric (m.rm X Y Z) W
  rw [m.δ_rm] at h
  simp only [map_add, LinearMap.add_apply, gauss_four, map_sub, Derivation.leibniz,
    smul_eq_mul, T_h] at h
  linear_combination h

/-- In dimension three the derivative of the map sending the second
fundamental form to its Gauss tensor is injective at a nonsingular form.
We test the differentiated identity on a basis and the dual basis for
`h`. No frame diagonalizing its time derivative is required. -/
theorem L_zero : m.L X Z = 0 := by
  let e : Fin 3 → Vec3 R := fun i => Pi.single i 1
  choose b hb using m.h_dual
  have he (i j : Fin 3) : m.h (e i) (b j) = if i = j then 1 else 0 := by
    rw [hb]
    simp [e, Pi.single_apply, eq_comm]
  have hdiag (i j : Fin 3) (hne : i ≠ j) : m.L (e i) (b i) + m.L (e j) (b j) = 0 := by
    have h := m.variation_gauss (e i) (e j) (b i) (b j)
    simpa [he, hne, hne.symm] using h
  have h₀ : m.L (e 0) (b 0) = 0 := by
    apply twice_zero
    linear_combination hdiag 0 1 (by decide) + hdiag 0 2 (by decide) - hdiag 1 2 (by decide)
  have hz (i : Fin 3) : m.L (e i) (b i) = 0 := by
    by_cases h : i = 0
    · rwa [h]
    simpa [h₀] using hdiag i 0 h
  have off (i j : Fin 3) : m.L (e i) (b j) = 0 := by
    obtain ⟨k, hi, hj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      revert i j
      decide
    have h := m.variation_gauss (e i) (e k) (b j) (b k)
    simpa [he, hz, hi.symm, hj] using h
  have col (i : Fin 3) : m.L X (b i) = 0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h := m.variation_gauss X (e j) (b i) (b j)
    simpa [he, off, hj] using h
  have row : m.L (e 0) Z = 0 := by
    have h := m.variation_gauss (e 0) (e 1) Z (b 1)
    simpa [he, off] using h
  have h := m.variation_gauss X (e 0) Z (b 0)
  simpa [he, col, row, off] using h

/-- The Gauss map differential is fixed in (1.1). -/
theorem δ_shape : m.δ (m.A *ᵥ X) = m.A *ᵥ m.J X :=
  sub_eq_zero.mp (m.g_sep _ (m.L_zero X))

/-- The time derivative of the second fundamental form. -/
theorem h_variation :
    m.T (m.h X Y) = m.h (m.J X) Y + m.h X (m.δ Y) := by
  rw [T_h, L_zero, add_zero]

end ChartFlow

end HarnackFlows.CrossCurvature
