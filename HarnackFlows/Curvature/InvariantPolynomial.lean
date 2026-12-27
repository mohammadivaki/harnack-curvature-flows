import HarnackFlows.Curvature.Examples
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Symmetric polynomial speeds in (2.5) and (2.6)

Newton's recursion in Example 2.2 converts the elementary symmetric
functions into polynomials in the power sums. The fundamental theorem
of symmetric polynomials then gives (2.5) on the whole space, including
points with repeated coordinates.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


open MvPolynomial Finset

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

def coord (n j : ℕ) : Poly n := if h : j - 1 < n then X ⟨j - 1,h⟩ else 0

def newton (n k : ℕ) : Poly n :=
  if k = 0 then 1 else
    C ((-1 : ℝ) ^ (k + 1)) * (∑ a ∈ ((antidiagonal k).filter (·.1 < k)).attach,
      C ((-1 : ℝ) ^ a.val.1) * newton n a.val.1 * coord n a.val.2) * C ((k:ℝ)⁻¹)
decreasing_by exact (mem_filter.mp a.property).2

theorem eval_coord (p : Fin n → ℝ) (j : ℕ) : eval p (coord n j) = powerSumCoord j p := by
  unfold coord powerSumCoord
  split <;> simp

theorem eval_newton (p : Fin n → ℝ) (k : ℕ) : eval p (newton n k) = elementaryPowerSum k p := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [newton, elementaryPowerSum]
    split
    · exact map_one _
    simp only [map_mul, eval_C, map_sum, eval_coord, div_eq_mul_inv]
    congr 2
    exact sum_congr rfl fun a _ => by rw [ih a.val.1 (mem_filter.mp a.property).2]

theorem newton_powerSum (x : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    eval (powerSumMap n x) (newton n k) = elementarySymm k x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [eval_newton, elementaryPowerSum]
    split
    · subst k
      simp [elementarySymm]
    rename_i hn
    have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hn
    have he := congrArg (eval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum, eval_X] at he
    rw [div_eq_iff hne, mul_comm (elementarySymm k x), elementarySymm, he]
    congr 1
    rw [← sum_attach ((antidiagonal k).filter (·.1 < k))
      (fun a => (-1:ℝ)^a.1 * eval x (esymm (Fin n) ℝ a.1) * ∑ i, (x i)^a.2)]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨ha, ha'⟩ := mem_filter.mp a.property
    have := mem_antidiagonal.mp ha
    rw [← eval_newton, ih a.val.1 ha' (by omega), powerSumCoord, dite_eq_left (by omega)]
    simp only [elementarySymm, powerSumMap, powerSumVec, Nat.sub_add_cancel (show 1 ≤ a.val.2 by omega)]

theorem eval_subst (p : Fin n → ℝ) (h : Fin n → Poly n) (q : Poly n) :
    eval p (aeval h q) = eval (fun i => eval p (h i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => rw [map_add, map_add, hq, hr, map_add]
  | mul_X q i hq => rw [map_mul, map_mul, hq, aeval_X, map_mul, eval_X]

def invariants (p : Fin n → ℝ) : Fin n → ℝ := fun i =>
  eval p (newton n (i.val+1))

theorem invariants_powerSum (x : Fin n → ℝ) :
    invariants (powerSumMap n x) = fun i : Fin n => elementarySymm (i.val+1) x :=
  funext fun i => newton_powerSum x i.isLt

theorem symmetric_polynomial {q : Poly n} (hq : q.IsSymmetric) :
    ∃ r : Poly n, ∀ x : Fin n → ℝ, eval (powerSumMap n x) r = eval x q := by
  obtain ⟨p,hp⟩ := esymmAlgHom_surjective ℝ (show Fintype.card (Fin n) ≤ n by simp) ⟨q,hq⟩
  have he : aeval (fun i : Fin n => esymm (Fin n) ℝ (i.val+1)) p = q := by
    rw [← esymmAlgHom_apply, hp]
  refine ⟨aeval (fun i : Fin n => newton n (i.val+1)) p, fun x => ?_⟩
  rw [← he, eval_subst, eval_subst]
  exact congrArg (fun z => eval z p) (invariants_powerSum x)

theorem eval_smooth (p : Poly n) : ContDiff ℝ ∞ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (contDiff_apply ℝ _ _)

theorem invariants_smooth : ContDiff ℝ ∞ (invariants (n := n)) :=
  contDiff_pi.mpr fun _ => eval_smooth _

/-- The operator function from a smooth function of the elementary invariants. -/
def ofElementary {Γ U : Set (Fin n → ℝ)} (g : (Fin n → ℝ) → ℝ)
    (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hm : ∀ x ∈ Γ, (fun i : Fin n => elementarySymm (i.val+1) x) ∈ U) :
    OperatorCurvatureFn n Γ where
  m := n
  ρ := g ∘ invariants
  Ω_ρ := invariants ⁻¹' U
  isOpen_Ω_ρ := hu.preimage invariants_smooth.continuous
  ρ_smooth := hg.comp invariants_smooth.contDiffOn (fun _ hx => hx)
  mem_Ω_ρ := fun x hx => by rw [Set.mem_preimage, invariants_powerSum]; exact hm x hx

theorem ofElementary_Φ {Γ U : Set (Fin n → ℝ)} (g : (Fin n → ℝ) → ℝ)
    (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hm : ∀ x ∈ Γ, (fun i : Fin n => elementarySymm (i.val+1) x) ∈ U)
    (x : Fin n → ℝ) :
    (ofElementary g hu hg hm).Φ x = g (fun i : Fin n => elementarySymm (i.val+1) x) :=
  congrArg g (invariants_powerSum x)

theorem polynomial_operator {q : Poly n} (hq : q.IsSymmetric) (Γ : Set (Fin n → ℝ)) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ ∀ x, F.Φ x = eval x q := by
  obtain ⟨r, hr⟩ := symmetric_polynomial hq
  exact ⟨⟨n, fun z => eval z r, Set.univ, isOpen_univ, (eval_smooth r).contDiffOn,
    fun _ _ => Set.mem_univ _⟩, rfl, hr⟩

/-- A symmetric polynomial in the coordinates of a variable vector, vanishing
precisely on the permutation orbit of a fixed vector. -/
def orbitPolynomial (x : Fin n → ℝ) : Poly n :=
  ∏ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (X (σ i) - C (x i))^2

theorem orbit_symmetric (x : Fin n → ℝ) : (orbitPolynomial x).IsSymmetric := by
  intro τ
  simp only [orbitPolynomial, map_prod, map_sum, map_pow, map_sub, rename_X, rename_C]
  exact Equiv.prod_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin n) => ∑ i : Fin n, (X (σ i) - C (x i))^2)

theorem eval_orbit_zero (x y : Fin n → ℝ) :
    eval y (orbitPolynomial x) = 0 ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  simp only [orbitPolynomial, map_prod, map_sum, map_pow, map_sub, eval_X, eval_C,
    prod_eq_zero_iff]
  apply exists_congr
  intro σ
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [funext_iff, sub_eq_zero]
  exact forall_congr' fun i => eq_comm

theorem powerSum_eq_iff (x y : Fin n → ℝ) :
    powerSumMap n x = powerSumMap n y ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := symmetric_polynomial (orbit_symmetric x)
    rw [← eval_orbit_zero, ← hr, ← h, hr, eval_orbit_zero]
    exact ⟨1,rfl⟩
  · rintro ⟨σ,rfl⟩
    exact powerSumMap_perm n y σ

end HarnackFlows.Invariant

