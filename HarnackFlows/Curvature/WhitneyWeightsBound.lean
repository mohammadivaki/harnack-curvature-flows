import HarnackFlows.Curvature.WhitneyData
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Scale-independent derivative bounds for the weights

At the scale of a net the bump and its complement are translates of
two fixed smooth functions. On a bounded neighborhood their derivatives
up to a fixed order are uniformly bounded. Each additional factor costs
at most the corresponding Leibniz constant.
-/

open Filter Set Function Topology Metric
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Whitney

variable {n : ℕ}

namespace Net

def base (n : ℕ) : ContDiffBump (0 : X n) := ⟨1,2,zero_lt_one,one_lt_two⟩

def bump (r : ℝ) (a x : X n) := base n (r⁻¹ • (x - a))

variable {r : ℝ} {a x : X n}

theorem bump_smooth (r : ℝ) (a : X n) : ContDiff ℝ ∞ (bump r a) :=
  (base n).contDiff.comp (by fun_prop)

theorem bump_nonneg (r : ℝ) (a x : X n) : 0 ≤ bump r a x := (base n).nonneg

theorem bump_le_one (r : ℝ) (a x : X n) : bump r a x ≤ 1 := (base n).le_one

lemma scale_dist (hr : 0 < r) (a x : X n) :
    dist (r⁻¹ • (x - a)) 0 = r⁻¹ * dist x a := by
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),dist_eq_norm]

theorem bump_one (hr : 0 < r) (hx : dist x a ≤ r) : bump r a x = 1 := by
  apply (base n).one_of_mem_closedBall
  rw [mem_closedBall, scale_dist hr, inv_mul_le_iff₀ hr]
  simpa [base] using hx

theorem bump_zero (hr : 0 < r) (hx : 4*r < dist x a) :
    bump r a =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hx)]
    with y hy
  change 4*r < dist y a at hy
  apply (base n).zero_of_le_dist
  rw [scale_dist hr, le_inv_mul_iff₀ hr]
  change r * 2 ≤ dist y a
  linarith

theorem derivative_bound {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ closedBall (0 : X n) 4,
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i f u‖ ≤ C := by
  have hb (i : ℕ) := (isCompact_closedBall (0 : X n) 4).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose D hD using hb
  refine ⟨max 1 (∑ i ∈ Finset.range (k+1), |D i|),le_max_left _ _,?_⟩
  intro u hu i hi
  refine ((hD i u hu).trans (le_abs_self _)).trans (le_trans ?_ (le_max_right _ _))
  exact Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem product_bound {ι : Type*} (s : Finset ι) (k : ℕ) {A : ℝ} (f : X n → ℝ)
    (g : ι → X n → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hf' : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f 0‖ ≤ A)
    (hg' : ∀ b ∈ s, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (g b) 0‖ ≤ A) :
    ∀ i ≤ k, ‖iteratedFDeriv ℝ i (f * ∏ b ∈ s, g b) 0‖ ≤ A * (2^k*A)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf'
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, mul_left_comm]
    have h := ih (fun c hc => hg' c (Finset.mem_insert_of_mem hc))
    have h₁ : ContDiff ℝ k (g b) := (hg b).of_le (by simp)
    have h₂ : ContDiff ℝ k (f * ∏ c ∈ s, g c) :=
      (hf.mul (contDiff_prod' fun c _ => hg c)).of_le (by simp)
    intro i hi
    refine (h₁.norm_iteratedFDeriv_mul_le_two_pow h₂ (hg' b (Finset.mem_insert_self _ _))
      h i hi).trans_eq ?_
    ring

theorem translate_bound {f : X n → ℝ} {k : ℕ} {A : ℝ}
    (h : ∀ u ∈ closedBall (0 : X n) 4, ∀ i ≤ k, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hr : 0 < r) (ha : dist x a ≤ 4*r) :
    ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => f (r⁻¹ • (x + r • z - a))) 0‖ ≤ A := by
  have he : (fun z => f (r⁻¹ • (x + r • z - a))) =
      fun z => f (r⁻¹ • (x - a) + z) := by
    funext z
    rw [add_sub_right_comm,smul_add,inv_smul_smul₀ hr.ne']
  intro i hi
  rw [he,iteratedFDeriv_comp_add_left,add_zero]
  apply h _ _ i hi
  rw [mem_closedBall,scale_dist hr,inv_mul_le_iff₀ hr,mul_comm]
  exact ha

/-- The factor indexed by `a` takes the part left over after the indices in `t`. -/
def piece (r : ℝ) (a : X n) (t : Finset (X n)) (x : X n) :=
  bump r a x * ∏ b ∈ t, (1 - bump r b x)

theorem piece_smooth (r : ℝ) (a : X n) (t : Finset (X n)) :
    ContDiff ℝ ∞ (piece r a t) :=
  (bump_smooth r a).mul (contDiff_prod fun b _ => contDiff_const.sub (bump_smooth r b))

theorem piece_nonneg (r : ℝ) (a : X n) (t : Finset (X n)) (x : X n) :
    0 ≤ piece r a t x :=
  mul_nonneg (bump_nonneg r a x) (Finset.prod_nonneg fun b _ => sub_nonneg.mpr (bump_le_one r b x))

theorem piece_zero (hr : 0 < r) (ha : 4*r < dist x a) (t : Finset (X n)) :
    piece r a t =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [bump_zero hr ha] with y hy
  rw [piece,hy,zero_mul]

theorem piece_remove (hr : 0 < r) (a : X n) (t : Finset (X n)) (x : X n) :
    piece r a t =ᶠ[𝓝 x] piece r a (t.filter fun b => dist x b ≤ 4*r) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ b ∈ t, 4*r < dist x b → bump r b y = 0 := by
    refine (t.eventually_all).mpr ?_
    intro b _
    by_cases h : 4*r < dist x b
    · exact (bump_zero hr h).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [he] with y hy
  unfold piece
  congr 1
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro b hb h'
  rw [hy b hb (lt_of_not_ge (fun e => h' (Finset.mem_filter.mpr ⟨hb,e⟩))),sub_zero]

theorem local_piece_bound (n N k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ {x a : X n}, dist x a ≤ 4*r →
      ∀ t : Finset (X n), t.card ≤ N → (∀ b ∈ t, dist x b ≤ 4*r) →
        ‖iteratedFDeriv ℝ k (piece r a t) x‖ * r^k ≤ C := by
  let f₀ := fun u : X n => base n u
  let g₀ := fun u : X n => 1 - base n u
  have hf₀ : ContDiff ℝ ∞ f₀ := (base n).contDiff
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_const.sub hf₀
  obtain ⟨A,hA,hf⟩ := derivative_bound hf₀ k
  obtain ⟨D,_,hg⟩ := derivative_bound hg₀ k
  let B := max A D
  have hB : 1 ≤ B := le_max_of_le_left hA
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hB' : 1 ≤ 2^k * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hB
  refine ⟨B * (2^k * B)^N,by positivity,?_⟩
  intro r hr x a ha t ht hn
  let f := fun z => bump r a (x + r • z)
  let g := fun b z => 1 - bump r b (x + r • z)
  have hc : ContDiff ℝ ∞ (fun z : X n => x + r • z) := by fun_prop
  have hd : ContDiff ℝ ∞ f := (bump_smooth r a).comp hc
  have he (b) : ContDiff ℝ ∞ (g b) := contDiff_const.sub ((bump_smooth r b).comp hc)
  have h₁ (i) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i f 0‖ ≤ B :=
    (translate_bound hf hr ha i hi).trans (le_max_left _ _)
  have h₂ b (hb : b ∈ t) (i) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (g b) 0‖ ≤ B :=
    (translate_bound hg hr (hn b hb) i hi).trans (le_max_right _ _)
  have hl := product_bound t k f g hd he h₁ h₂ k le_rfl
  have hfg : (f * ∏ b ∈ t, g b) = fun z => piece r a t (x + r • z) := by
    funext z
    rw [Pi.mul_apply,Finset.prod_apply]
    rfl
  rw [hfg,TauCeti.norm_iteratedFDeriv_comp_add_const_smul,
    Real.norm_of_nonneg hr.le,smul_zero,add_zero,mul_comm] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB' ht) hB₀)

theorem piece_bound (n N k : ℕ) :
    ∃ C : ℝ, ∀ {r : ℝ}, 0 < r → ∀ (x a : X n) (t : Finset (X n)),
      (t.filter fun b => dist x b ≤ 4*r).card ≤ N →
      ‖iteratedFDeriv ℝ k (piece r a t) x‖ * r^k ≤ C := by
  obtain ⟨C,hC,h⟩ := local_piece_bound n N k
  refine ⟨C,?_⟩
  intro r hr x a t ht
  rcases le_or_gt (dist x a) (4*r) with ha|ha
  · rw [((piece_remove hr a t x).iteratedFDeriv ℝ k).eq_of_nhds]
    exact h hr ha _ ht fun b hb => (Finset.mem_filter.mp hb).2
  · rw [((piece_zero hr ha t).iteratedFDeriv ℝ k).eq_of_nhds]
    by_cases hk : k = 0
    · rw [hk,norm_iteratedFDeriv_zero,norm_zero,zero_mul]
      exact hC
    · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply,norm_zero,zero_mul]
      exact hC

end Net

end HarnackFlows.Invariant.Whitney
