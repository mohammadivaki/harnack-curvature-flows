import HarnackFlows.Curvature.DualOperator
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Quotient.Elliptic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Example 2.11. Elementary symmetric functions and their quotients

The Hessian cone Γₖ is the set where the first k elementary symmetric functions
are positive. Strict monotonicity and concavity below hold on the stated Hessian
cones. As in Definition 2.5 we take the dual on Γ₊, the positive orthant.
The dual of the quotient sₖ / sₖ₋₁ is sₙ₋ₖ₊₁ / sₙ₋ₖ there.
-/

open TauCeti Finset MvPolynomial
open scoped ContDiff

noncomputable section

namespace HarnackFlows

variable {n k m : ℕ}

/-- The elementary symmetric function sₖ, with no binomial normalization. -/
def elementarySymm (k : ℕ) (κ : Fin n → ℝ) : ℝ :=
  eval κ (esymm (Fin n) ℝ k)

theorem mem_hessianCone_iff (κ : Fin n → ℝ) (k : ℕ) :
    κ ∈ hessianCone n k ↔ ∀ j, 1 ≤ j → j ≤ k → 0 < elementarySymm j κ := by
  simp [hessianCone, elementarySymm]

/-- The j-th power sum in a tuple indexed starting at zero. -/
def powerSumCoord (j : ℕ) (z : Fin m → ℝ) : ℝ :=
  if h : j - 1 < m then z ⟨j - 1, h⟩ else 0

/-- Newton's recursion for sₖ in the first m power sums, used for k ≤ m. -/
def elementaryPowerSum (k : ℕ) (z : Fin m → ℝ) : ℝ :=
  if k = 0 then 1 else
    (-1 : ℝ) ^ (k + 1) * (∑ a ∈ ((antidiagonal k).filter (·.1 < k)).attach,
      (-1 : ℝ) ^ a.val.1 * elementaryPowerSum a.val.1 z * powerSumCoord a.val.2 z) / k
decreasing_by exact (mem_filter.mp a.property).2

private theorem elementaryPowerSum_smooth (m k : ℕ) :
    ContDiff ℝ ∞ (elementaryPowerSum (m := m) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    change ContDiff ℝ ∞ (fun z : Fin m → ℝ => elementaryPowerSum k z)
    conv => arg -1; ext z; rw [elementaryPowerSum]
    split
    · exact contDiff_const
    refine ContDiff.div_const (contDiff_const.mul (ContDiff.sum ?_)) _
    intro a _
    refine (contDiff_const.mul (ih a.val.1 (mem_filter.mp a.property).2)).mul ?_
    unfold powerSumCoord
    split
    · exact contDiff_apply ℝ (fun _ : Fin m => ℝ) _
    · exact contDiff_const

private theorem elementaryPowerSum_eq (s p : ℕ → ℝ) (hs : s 0 = 1)
    (hrec : ∀ j : ℕ, (j : ℝ) * s j = (-1 : ℝ) ^ (j + 1) *
      ∑ a ∈ antidiagonal j with a.1 < j, (-1 : ℝ) ^ a.1 * s a.1 * p a.2)
    (hkm : k ≤ m) :
    elementaryPowerSum k (fun i : Fin m => p (i.val + 1)) = s k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [elementaryPowerSum]
    split
    · subst k
      exact hs.symm
    rename_i hk
    have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [div_eq_iff hne, mul_comm (s k), hrec k]
    congr 1
    rw [← sum_attach ((antidiagonal k).filter (·.1 < k))
      (fun a => (-1 : ℝ) ^ a.1 * s a.1 * p a.2)]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨ha, ha'⟩ := mem_filter.mp a.property
    have := mem_antidiagonal.mp ha
    rw [ih a.val.1 ha' (by omega), powerSumCoord, dite_eq_left (by omega)]
    simp only [Nat.sub_add_cancel (show 1 ≤ a.val.2 by omega)]

private theorem elementaryPowerSum_vec (κ : Fin n → ℝ) (hkm : k ≤ m) :
    elementaryPowerSum k (powerSumMap m κ) = elementarySymm k κ := by
  refine elementaryPowerSum_eq (fun j => elementarySymm j κ)
    (fun j => powerSumVec j κ) (by simp [elementarySymm]) ?_ hkm
  intro j
  simpa only [elementarySymm, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    psum, eval_X, powerSumVec] using
      congrArg (eval κ) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ j)

private theorem elementaryPowerSum_mat (W : Matrix (Fin n) (Fin n) ℝ) (hkm : k ≤ m) :
    elementaryPowerSum k (powerSumMatMap m W) = (-1 : ℝ) ^ k * W.charpolyRev.coeff k := by
  refine elementaryPowerSum_eq (fun j => (-1 : ℝ) ^ j * W.charpolyRev.coeff j)
    (fun j => powerSumMat j W) (by simp) ?_ hkm
  intro j
  let A := W.map Complex.ofRealHom
  have hsplit := IsAlgClosed.splits A.charpoly
  have htr (r : ℕ) : Complex.ofRealHom (powerSumMat r W) =
      (A.charpoly.roots.map (fun x => x ^ r)).sum := by
    rw [powerSumMat, AddMonoidHom.map_trace, Matrix.map_pow]
    simpa using Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplit (Polynomial.X ^ r)
  have hc (r : ℕ) : Complex.ofRealHom ((-1 : ℝ) ^ r * W.charpolyRev.coeff r) =
      A.charpoly.roots.esymm r := by
    rw [map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map, ← Matrix.charpolyRev_map]
    change (-1 : ℂ) ^ r * A.charpolyRev.coeff r = _
    rw [Matrix.coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits hsplit, ← mul_assoc, ← mul_pow]
    simp
  apply (show Function.Injective Complex.ofRealHom from Complex.ofReal_injective)
  simp only [hc, htr, map_mul, map_natCast, map_neg, map_one, map_pow, map_sum]
  exact Multiset.mul_esymm_eq_sum _ j

/-- The operator Hₖ of Example 2.11 on Γₖ. -/
def elementarySymmOp (n k : ℕ) : OperatorCurvatureFn n (hessianCone n k) where
  m := k
  ρ := elementaryPowerSum k
  Ω_ρ := Set.univ
  isOpen_Ω_ρ := isOpen_univ
  ρ_smooth := (elementaryPowerSum_smooth k k).contDiffOn
  mem_Ω_ρ := fun _ _ => Set.mem_univ _

theorem elementarySymmOp_Φ (k : ℕ) (κ : Fin n → ℝ) :
    (elementarySymmOp n k).Φ κ = elementarySymm k κ :=
  elementaryPowerSum_vec κ le_rfl

theorem elementarySymmOp_val (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    (elementarySymmOp n k).val W = (-1 : ℝ) ^ k * W.charpolyRev.coeff k :=
  elementaryPowerSum_mat W le_rfl

/-- All the elementary symmetric functions have positive coordinate derivatives
in the corresponding open Hessian cone. -/
theorem elementarySymmOp_strictMono (hk : 0 < k) {κ : Fin n → ℝ}
    (hκ : κ ∈ hessianCone n k) (i : Fin n) :
    0 < fderiv ℝ (elementarySymmOp n k).Φ κ (Pi.single i 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [funext (elementarySymmOp_Φ (n := n) (j + 1))]
  unfold elementarySymm
  rw [fderiv_eval_esymm_succ_single]
  exact eval_update_zero_esymm_pos_of_mem_hessianCone hκ i

theorem elementarySymmOp_Φ_one (κ : Fin n → ℝ) :
    (elementarySymmOp n 1).Φ κ = ∑ i, κ i := by
  simp [elementarySymmOp_Φ, elementarySymm, esymm_one]

theorem elementarySymmOp_val_one (W : Matrix (Fin n) (Fin n) ℝ) :
    (elementarySymmOp n 1).val W = W.trace := by
  change elementaryPowerSum 1 (powerSumMatMap 1 W) = W.trace
  have ha : (antidiagonal 1).filter (·.1 < 1) = {(0, 1)} := by
    ext a
    simp [Prod.ext_iff]
    omega
  have hz : elementaryPowerSum 0 (powerSumMatMap 1 W) = 1 := by
    rw [elementaryPowerSum, ite_eq_left rfl]
  rw [elementaryPowerSum, sum_attach _ (fun a : ℕ × ℕ =>
    (-1 : ℝ) ^ a.1 * elementaryPowerSum a.1 (powerSumMatMap 1 W) *
      powerSumCoord a.2 (powerSumMatMap 1 W)), ha, sum_singleton]
  simp [hz, powerSumCoord, powerSumMatMap, powerSumMat]

/-- Example 2.11(i). The trace has strictly positive partial derivatives
on Γ₁. Its reciprocal dual is concave on Γ₊. -/
theorem example_2_11_i (hn : 1 ≤ n) :
    (∀ W, (elementarySymmOp n 1).val W = W.trace) ∧
    (∀ κ ∈ hessianCone n 1, ∀ i, 0 < fderiv ℝ (elementarySymmOp n 1).Φ κ (Pi.single i 1)) ∧
    ConcaveOn ℝ (posCone n) (elementarySymmOp n 1).dualΦ := by
  refine ⟨elementarySymmOp_val_one, fun _ hκ => elementarySymmOp_strictMono one_pos hκ,
    (meanCurvatureOp_invConcave hn).congr ?_⟩
  intro κ _
  simp only [OperatorCurvatureFn.dualΦ, meanCurvatureOp_Φ, elementarySymmOp_Φ_one]

theorem elementarySymmOp_Φ_top (κ : Fin n → ℝ) :
    (elementarySymmOp n n).Φ κ = ∏ i, κ i := by
  rw [elementarySymmOp_Φ, elementarySymm, show esymm (Fin n) ℝ n = ∏ i, X i by
    simpa using esymm_card (Fin n) ℝ]
  simp

theorem elementarySymmOp_val_top (W : Matrix (Fin n) (Fin n) ℝ) :
    (elementarySymmOp n n).val W = W.det := by
  have hc := Matrix.coeff_charpolyRev_card W
  rw [Fintype.card_fin] at hc
  rw [elementarySymmOp_val, hc, ← mul_assoc, ← mul_pow]
  simp

/-- Example 2.11(ii). The determinant is strictly monotone on Γₙ = Γ₊. -/
theorem example_2_11_ii (hn : 1 ≤ n) :
    hessianCone n n = posCone n ∧
    (∀ W, (elementarySymmOp n n).val W = W.det) ∧
    (∀ κ ∈ hessianCone n n, ∀ i, 0 < fderiv ℝ (elementarySymmOp n n).Φ κ (Pi.single i 1)) :=
  ⟨hessianCone_self n, elementarySymmOp_val_top, fun _ hκ => elementarySymmOp_strictMono hn hκ⟩

/-- The quotient qₖ = sₖ / sₖ₋₁ on Γₖ. The denominator is positive throughout Γₖ. -/
def adjacentQuotientOp (n k : ℕ) : OperatorCurvatureFn n (hessianCone n k) where
  m := k
  ρ := fun z => elementaryPowerSum k z / elementaryPowerSum (k - 1) z
  Ω_ρ := {z | elementaryPowerSum (k - 1) z ≠ 0}
  isOpen_Ω_ρ := isOpen_ne.preimage (elementaryPowerSum_smooth k (k - 1)).continuous
  ρ_smooth := fun _ hz => (elementaryPowerSum_smooth k k).contDiffWithinAt.fun_div
    (elementaryPowerSum_smooth k (k - 1)).contDiffWithinAt hz
  mem_Ω_ρ := by
    intro κ hκ
    change elementaryPowerSum (k - 1) (powerSumMap k κ) ≠ 0
    rw [elementaryPowerSum_vec κ (Nat.sub_le k 1)]
    exact (eval_esymm_pos_of_mem_hessianCone
      (hessianCone_subset_hessianCone (Nat.sub_le k 1) hκ)).ne'

theorem adjacentQuotientOp_Φ (k : ℕ) (κ : Fin n → ℝ) :
    (adjacentQuotientOp n k).Φ κ = elementarySymm k κ / elementarySymm (k - 1) κ := by
  change elementaryPowerSum k (powerSumMap k κ) / elementaryPowerSum (k - 1) (powerSumMap k κ) = _
  rw [elementaryPowerSum_vec κ le_rfl, elementaryPowerSum_vec κ (Nat.sub_le k 1)]

theorem adjacentQuotientOp_val (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    (adjacentQuotientOp n k).val W =
      (elementarySymmOp n k).val W / (elementarySymmOp n (k - 1)).val W := by
  change elementaryPowerSum k (powerSumMatMap k W) /
    elementaryPowerSum (k - 1) (powerSumMatMap k W) = _
  rw [elementaryPowerSum_mat W le_rfl, elementaryPowerSum_mat W (Nat.sub_le k 1),
    elementarySymmOp_val, elementarySymmOp_val]

theorem adjacentQuotientOp_eq_hessianQuotient (n : ℕ) (hk : 0 < k) :
    (adjacentQuotientOp n k).Φ = hessianQuotient k (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  funext κ
  rw [adjacentQuotientOp_Φ, Nat.succ_eq_add_one, Nat.add_sub_cancel, hessianQuotient_succ_self,
    hessianAdjacentRatio_def]
  rfl

theorem adjacentQuotientOp_pos (hk : 0 < k) {κ : Fin n → ℝ} (hκ : κ ∈ hessianCone n k) :
    0 < (adjacentQuotientOp n k).Φ κ := by
  rw [adjacentQuotientOp_eq_hessianQuotient n hk]
  exact hessianQuotient_pos hκ

theorem adjacentQuotientOp_oneHomogeneous (hk : 0 < k) {κ : Fin n → ℝ}
    (hκ : κ ∈ hessianCone n k) {t : ℝ} (ht : 0 < t) :
    (adjacentQuotientOp n k).Φ (t • κ) = t * (adjacentQuotientOp n k).Φ κ := by
  rw [adjacentQuotientOp_eq_hessianQuotient n hk]
  exact hessianQuotient_smul (by omega) ht hκ

theorem adjacentQuotientOp_strictMono (hk : 0 < k) {κ : Fin n → ℝ}
    (hκ : κ ∈ hessianCone n k) (i : Fin n) :
    0 < fderiv ℝ (adjacentQuotientOp n k).Φ κ (Pi.single i 1) := by
  rw [adjacentQuotientOp_eq_hessianQuotient n hk]
  exact fderiv_hessianQuotient_single_pos hκ (by omega) i

theorem adjacentQuotientOp_concave (n : ℕ) (hk : 0 < k) :
    ConcaveOn ℝ (hessianCone n k) (adjacentQuotientOp n k).Φ := by
  rw [adjacentQuotientOp_eq_hessianQuotient n hk]
  exact concaveOn_hessianQuotient n k (k - 1)

/-- Taking complements in the numerator and denominator identifies the dual quotient. -/
theorem adjacentQuotientOp_dual (hk : 0 < k) (hkn : k ≤ n) {κ : Fin n → ℝ}
    (hκ : κ ∈ posCone n) :
    (adjacentQuotientOp n k).dualΦ κ = (adjacentQuotientOp n (n - k + 1)).Φ κ := by
  have hne := (eval_esymm_pos_of_mem_hessianCone (mem_hessianCone_of_pos hκ le_rfl)).ne'
  simp only [OperatorCurvatureFn.dualΦ, adjacentQuotientOp_Φ, elementarySymm,
    OperatorCurvatureFn.eval_esymm_inv hkn κ hκ,
    OperatorCurvatureFn.eval_esymm_inv ((Nat.sub_le k 1).trans hkn) κ hκ,
    div_div_div_cancel_right₀ hne, inv_div, Nat.add_sub_cancel,
    show n - (k - 1) = n - k + 1 by omega]

theorem adjacentQuotientOp_invConcave (hk : 0 < k) (hkn : k ≤ n) :
    ConcaveOn ℝ (posCone n) (adjacentQuotientOp n k).dualΦ := by
  have hsub : posCone n ⊆ hessianCone n (n - k + 1) :=
    fun _ hκ => mem_hessianCone_of_pos hκ (by omega)
  exact ((adjacentQuotientOp_concave n (Nat.succ_pos (n - k))).subset hsub
    (convex_posCone n)).congr fun _ hκ => (adjacentQuotientOp_dual hk hkn hκ).symm

/-- Example 2.11(iii). The quotients are strictly monotone and concave on Γₖ.
Their duals are concave on Γ₊. -/
theorem example_2_11_iii (hk : 0 < k) (hkn : k ≤ n) :
    (∀ κ ∈ hessianCone n k, ∀ i, 0 < fderiv ℝ (adjacentQuotientOp n k).Φ κ (Pi.single i 1)) ∧
    ConcaveOn ℝ (hessianCone n k) (adjacentQuotientOp n k).Φ ∧
    ConcaveOn ℝ (posCone n) (adjacentQuotientOp n k).dualΦ :=
  ⟨fun _ hκ => adjacentQuotientOp_strictMono hk hκ,
    adjacentQuotientOp_concave n hk, adjacentQuotientOp_invConcave hk hkn⟩

end HarnackFlows
