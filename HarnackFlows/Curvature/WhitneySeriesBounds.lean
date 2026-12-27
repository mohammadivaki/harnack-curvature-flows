import HarnackFlows.Curvature.WhitneyData
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Choice of orders and estimates for the Whitney series

The order of approximation increases by at most one at each scale.
Once the order exceeds $k$, the derivative of order $k$ of each
local correction is bounded by a constant times the square of the radius.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Whitney

variable {n N : ℕ} {K : Set (X n)} {C : ℕ → ℝ} {f : X n → ℝ}

theorem radius_pos (i : ℕ) : 0 < radius i := by
  unfold radius
  positivity

theorem radius_le_one (i : ℕ) : radius i ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)

theorem radius_double (i : ℕ) : radius i = radius (i+1) * 2 := by
  unfold radius
  rw [pow_succ]
  ring

theorem radius_anti (i : ℕ) : radius (i+1) ≤ radius i := by
  have := radius_pos (i+1)
  linarith [radius_double i]

/-- At each step we can either keep the current order or move to
the next one if its estimates hold on all subsequent scales. -/
theorem slow_diagonal {p : ℕ → ℕ → Prop} (hp : ∀ j, ∀ᶠ i in atTop, p j i) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∀ᶠ i in atTop, p (j i) i ∧ (j (i+1) = j i ∨ j (i+1) = j i + 1) := by
  classical
  let next (i k : ℕ) := if ∀ l ≥ i+1, p (k+1) l then k+1 else k
  let j : ℕ → ℕ := Nat.rec 0 next
  have step (i : ℕ) : j (i+1) = if ∀ l ≥ i+1, p (j i+1) l then j i+1 else j i := rfl
  have ht (k : ℕ) : ∀ᶠ i in atTop, k ≤ j i := by
    induction k with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ k ih =>
      obtain ⟨a,ha⟩ := eventually_atTop.mp ih
      obtain ⟨b,hb⟩ := eventually_atTop.mp (hp (k+1))
      refine eventually_atTop.mpr ⟨max a b + 1,?_⟩
      rintro (_|i) hi
      · omega
      have hk := ha i (by omega)
      rw [step]
      split_ifs with h
      · omega
      · by_contra hn
        have he : j i = k := by omega
        exact h fun l hl => by rw [he]; exact hb l (by omega)
  have valid (i : ℕ) : j i = 0 ∨ ∀ l ≥ i, p (j i) l := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [step]
      split
      · exact Or.inr (by assumption)
      · exact ih.imp_right fun h l hl => h l (by omega)
  refine ⟨j,tendsto_atTop.mpr ht,?_⟩
  filter_upwards [ht 1] with i hi
  refine ⟨(valid i).resolve_left (by omega) i le_rfl,?_⟩
  rw [step]
  split <;> simp

/-- The diagonal sequence satisfies the compatibility estimates both
within the current order and between consecutive orders. -/
theorem Models.orders (m : Models K f) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∀ᶠ i in atTop, CompatibleAt K (m.T (j i)) (m.T (j i)) (j i) (radius i) ∧
        CompatibleAt K (m.T (j i)) (m.T (j (i+1))) (j i) (radius i) := by
  obtain ⟨j,hj,h⟩ := slow_diagonal m.coherent
  refine ⟨j,hj,?_⟩
  filter_upwards [h] with i hi
  refine ⟨hi.1.1,?_⟩
  rcases hi.2 with he | he
  · rw [he]
    exact hi.1.1
  · rw [he]
    exact hi.1.2

/-- The coefficients in the Leibniz estimate. -/
def leibniz (A B : ℕ → ℝ) (k : ℕ) :=
  ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) * A l * B (k-l)

theorem product_bound {u v : X n → ℝ} {k : ℕ} {r : ℝ} {A B : ℕ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : X n) (hr : 0 ≤ r)
    (hu' : ∀ l ≤ k, ‖iteratedFDeriv ℝ l u x‖ * r^l ≤ A l)
    (hv' : ∀ l ≤ k, ‖iteratedFDeriv ℝ l v x‖ * r^l ≤ B l) :
    ‖iteratedFDeriv ℝ k (fun y => u y * v y) x‖ * r^k ≤ leibniz A B k := by
  refine (mul_le_mul_of_nonneg_right
    (norm_iteratedFDeriv_mul_le hu hv x (n := k) (by simp)) (pow_nonneg hr k)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  have h : l ≤ k := Finset.mem_range_succ_iff.mp hl
  have hp : r^k = r^l * r^(k-l) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [hp]
  calc
    _ = (k.choose l : ℝ) * (‖iteratedFDeriv ℝ l u x‖ * r^l) *
        (‖iteratedFDeriv ℝ (k-l) v x‖ * r^(k-l)) := by ring
    _ ≤ _ := by
      have ha := le_trans (by positivity) (hu' l h)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu' l h) (by positivity))
        (hv' _ (Nat.sub_le _ _)) (by positivity) (by positivity)

def weightBound (C : ℕ → ℝ) := leibniz C (fun k => C k * 2^k)

theorem weights_bound (i : ℕ) (u : Weights K (radius i) N C)
    (v : Weights K (radius (i+1)) N C) {a b : X n}
    (ha : a ∈ u.centers) (hb : b ∈ v.centers) (x : X n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => u.w a y * v.w b y) x‖ * radius i ^ k ≤
      weightBound C k := by
  refine product_bound (u.smooth a ha) (v.smooth b hb) x (radius_pos i).le
    (fun l _ => u.bound l a ha x) ?_
  intro l _
  change _ ≤ C l * 2^l
  rw [radius_double i,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v.bound l b hb x) (by positivity)

def localBound (C : ℕ → ℝ) (k : ℕ) := |leibniz (weightBound C) (fun _ => 1) k|

theorem local_bound (i : ℕ) (u : Weights K (radius i) N C)
    (v : Weights K (radius (i+1)) N C) {a b : X n}
    (ha : a ∈ u.centers) (hb : b ∈ v.centers) (x : X n) (k : ℕ)
    (hf : ContDiff ℝ ∞ f)
    (hsmall : ∀ l ≤ k, ‖iteratedFDeriv ℝ l f x‖ ≤ radius i ^ (k+2)) :
    ‖iteratedFDeriv ℝ k (fun y => u.w a y * v.w b y * f y) x‖ ≤
      localBound C k * radius i ^ 2 := by
  have hr := radius_pos i
  have hh : ∀ l ≤ k, ‖iteratedFDeriv ℝ l f x‖ * radius i ^ l ≤ radius i ^ (k+2) := by
    intro l hl
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ hr.le (radius_le_one i))).trans (hsmall l hl)
  have he : leibniz (weightBound C) (fun _ => radius i ^ (k+2)) k =
      leibniz (weightBound C) (fun _ => 1) k * radius i ^ (k+2) := by
    simp only [leibniz,Finset.sum_mul,mul_one]
  apply le_of_mul_le_mul_right _ (pow_pos hr k)
  refine (product_bound ((u.smooth a ha).mul (v.smooth b hb)) hf x hr.le
    (fun l _ => weights_bound i u v ha hb x l) (B := fun _ => radius i ^ (k+2)) hh).trans ?_
  rw [he,show radius i ^ (k+2) = radius i ^ 2 * radius i ^ k by rw [pow_add,mul_comm],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)

/-- Only weights meeting a neighborhood of $x$ contribute to any
derivative at $x$. -/
theorem Weights.sum_bound {r D : ℝ} (u : Weights K r N C)
    (F : X n → X n → ℝ) (x : X n) (k : ℕ) (hD : 0 ≤ D)
    (hs : ∀ a ∈ u.centers, ContDiff ℝ ∞ (F a))
    (hz : ∀ a ∈ u.centers, u.w a =ᶠ[𝓝 x] 0 → F a =ᶠ[𝓝 x] 0)
    (hb : ∀ a ∈ u.centers, dist x a ≤ 4*r → ‖iteratedFDeriv ℝ k (F a) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (fun y => ∑ a ∈ u.centers, F a y) x‖ ≤ N * D := by
  obtain ⟨s,hsub,hcard,hdist,hzero⟩ := u.localize x
  have hd (a) (ha : a ∈ u.centers) : ContDiffAt ℝ k (F a) x :=
    (hs a ha).contDiffAt.of_le (by simp)
  have he (a) (ha : a ∈ u.centers) (ha' : a ∉ s) : iteratedFDeriv ℝ k (F a) x = 0 := by
    rw [((hz a ha (hzero a ha ha')).iteratedFDeriv ℝ k).self_of_nhds]
    simp
  rw [iteratedFDeriv_fun_sum_apply hd, ← Finset.sum_subset hsub he]
  calc
    _ ≤ ∑ a ∈ s, ‖iteratedFDeriv ℝ k (F a) x‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, D := Finset.sum_le_sum fun a ha => hb a (hsub ha) (hdist a ha)
    _ = s.card * D := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD

end HarnackFlows.Invariant.Whitney

