import HarnackFlows.Curvature.InvariantTaylor

/-!
# Uniform estimates for the power sum Taylor polynomials

Two nearby centers give the same polynomial up to a remainder controlled
by their distance in the space of roots. We vary the center along a segment
and estimate the top degree terms on a compact set.
-/

open Filter Set Function Topology Finset Metric
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Sym

variable {n : ℕ} (f : Sym n)

theorem term_hom (k : ℕ) (x q : Tuple n) (r : ℝ) :
    term k f x (r • q) = r^k * term k f x q := by
  induction k generalizing f with
  | zero => simp [term]
  | succ k ih =>
    simp only [term,ih,Pi.smul_apply,smul_eq_mul,pow_succ]
    rw [← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem term_bound (k : ℕ) (R A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x q : Tuple n, ∀ δ : ℝ,
      ‖x‖ ≤ R → 0 < δ → ‖q‖ ≤ A*δ → ‖term k f x q‖ ≤ C*δ^k := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Tuple n) R).prod
    (isCompact_closedBall (0 : Tuple n) A)).exists_bound_of_continuousOn
    (f.term_smooth k).continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x q δ hx hd hq
  have he : ‖δ⁻¹ • q‖ ≤ A := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
    exact (inv_mul_le_iff₀ hd).mpr (by rwa [mul_comm])
  have h : ‖term k f x (δ⁻¹ • q)‖ ≤ C := hC (x,δ⁻¹ • q)
    ⟨by simpa using hx, by simpa using he⟩
  rw [term_hom,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (δ⁻¹)^k),inv_pow] at h
  rw [mul_comm (max C 0)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < δ^k)).mp (h.trans (le_max_left _ _))

theorem pair_bound (k : ℕ) (R A B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x q v : Tuple n, ∀ δ : ℝ,
      ‖x‖ ≤ R → 0 < δ → ‖q‖ ≤ A*δ → ‖v‖ ≤ B →
      ‖f.pair k x q v‖ ≤ C*δ^k := by
  choose C hC hh using fun i => (f.D i).term_bound k R A
  refine ⟨∑ i, C i * B,sum_nonneg fun i _ => mul_nonneg (hC i) hb,?_⟩
  intro x q v δ hx hd hq hv
  unfold pair
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_right_comm (C i)]
  exact mul_le_mul (hh i x q δ hx hd hq) ((norm_le_pi_norm v i).trans hv)
    (norm_nonneg _) (mul_nonneg (hC i) (by positivity))

theorem compare_centers (k : ℕ) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y p : Tuple n, ∀ δ : ℝ,
      ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < δ → ‖x-y‖ ≤ δ → ‖p-P n x‖ ≤ δ →
      ‖f.poly k x p - f.poly k y p‖ ≤ C*δ^k := by
  have hp : ContDiff ℝ ∞ (P n) := contDiff_powerSumMap n
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Tuple n) R)
    (hp.of_le (show 1 ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Tuple n) R).exists_bound_of_continuousOn
    (hp.continuous_fderiv (by simp)).continuousOn
  let M := max B 0
  have hm : 0 ≤ M := le_max_right _ _
  obtain ⟨C,hC,h⟩ := f.pair_bound k R (1+L) (M*(R+R)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro x y p δ hx hy hd hxy hpx
  have h₁ : x ∈ closedBall (0 : Tuple n) R := by simpa using hx
  have h₂ : y ∈ closedBall (0 : Tuple n) R := by simpa using hy
  rw [norm_sub_rev]
  apply along_segment (f := fun z => f.poly k z p)
    (fun z _ => (f.poly_base k p).differentiable (by simp) z)
  intro z hz
  have h₃ := (convex_closedBall (0 : Tuple n) R).segment_subset h₁ h₂ hz
  have hz' : ‖x-z‖ ≤ δ := by
    have hh := segment_subset_closedBall_left x y hz
    rw [mem_closedBall,dist_eq_norm,dist_eq_norm,norm_sub_rev z x] at hh
    exact hh.trans hxy
  rw [center_derivative]
  refine h z _ _ δ (by simpa using h₃) hd ?_ ?_
  · refine (norm_sub_le_norm_sub_add_norm_sub p (P n x) (P n z)).trans ?_
    rw [add_mul,one_mul]
    exact add_le_add hpx ((hL.norm_sub_le h₁ h₃).trans
      (mul_le_mul_of_nonneg_left hz' L.coe_nonneg))
  · exact ((fderiv ℝ (P n) z).le_opNorm _).trans
      (mul_le_mul ((hB z h₃).trans (le_max_left _ _))
        ((norm_sub_le y x).trans (add_le_add hy hx)) (norm_nonneg _) hm)

theorem compare_degrees (R : ℝ) (m j : ℕ) (hj : m ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x p : Tuple n, ∀ δ : ℝ,
      ‖x‖ ≤ R → 0 < δ → δ ≤ 1 → ‖p-P n x‖ ≤ δ →
      ‖f.poly j x p - f.poly m x p‖ ≤ C*δ^m := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ => by simp⟩
  | succ j hj ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨B,hB,hb⟩ := f.term_bound (j+1) R 1
    refine ⟨C+B,add_nonneg hC hB,?_⟩
    intro x p δ hx hd hl hp
    rw [poly_succ,add_sub_right_comm,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (h x p δ hx hd hl hp) ?_)
    exact (hb x _ δ hx hd (by simpa using hp)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hl (by omega)) hB)

theorem compare_value (R : ℝ) (hr : 0 < R) (m j k : ℕ) (hj : m ≤ j) (hk : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y p : Tuple n, ∀ δ : ℝ,
      ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < δ → δ ≤ 1 → ‖x-y‖ ≤ δ → ‖p-P n x‖ ≤ δ →
        ‖p-P n y‖ ≤ δ → ‖f.poly j x p - f.poly k y p‖ ≤ C*δ^m := by
  obtain ⟨A,hA,h₁⟩ := f.compare_degrees R m j hj
  obtain ⟨B,hB,h₂⟩ := f.compare_centers m R hr
  obtain ⟨C,hC,h₃⟩ := f.compare_degrees R m k hk
  refine ⟨A+(B+C),by positivity,?_⟩
  intro x y p δ hx hy hd hl hxy hpx hpy
  rw [add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f.poly m x p) _).trans
    (add_le_add (h₁ x p δ hx hd hl hpx) ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f.poly m y p) _).trans
    (add_le_add (h₂ x y p δ hx hy hd hxy hpx) ?_)
  rw [norm_sub_rev]
  exact h₃ y p δ hy hd hl hpy

end HarnackFlows.Invariant.Sym
