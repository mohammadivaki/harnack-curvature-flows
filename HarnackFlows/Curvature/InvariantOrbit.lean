import HarnackFlows.Curvature.InvariantImage

/-!
# Uniform control of spectra by their power sums

The orbit polynomial is symmetric in the second tuple. We apply the
fundamental theorem of symmetric polynomials over the polynomial ring in
the first tuple. Newton's identities then express the orbit polynomial as
a smooth function of the first tuple and the power sums of the second.
On compact sets this function is Lipschitz. Bounding each factor from below
by the squared distance to the nearest permutation gives the exponent
$2n!$ in the estimate.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}

open MvPolynomial

/-- The coefficients are polynomials in the entries of the first tuple. -/
def universalOrbit (n : ℕ) : MvPolynomial (Fin n) (Poly n) :=
  ∏ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (X (σ i) - C (X i)) ^ 2

theorem universalOrbit_symmetric (n : ℕ) : (universalOrbit n).IsSymmetric := by
  intro τ
  simp only [universalOrbit, map_prod, map_sum, map_pow, map_sub, rename_X, rename_C]
  exact Equiv.prod_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) =>
    ∑ i : Fin n, (X (σ i) - C (X i : Poly n)) ^ 2)

theorem specialize_orbit (x : Tuple n) :
    MvPolynomial.map (eval x) (universalOrbit n) = orbitPolynomial x := by
  simp only [universalOrbit, orbitPolynomial, map_prod, map_sum, map_pow, map_sub,
    map_X, map_C, eval_X]

/-- Joint evaluation is smooth, including on the diagonals. -/
theorem joint_eval_smooth (p : MvPolynomial (Fin n) (Poly n)) :
    ContDiff ℝ ∞ (fun z : Tuple n × Tuple n =>
      eval (invariants z.2) (MvPolynomial.map (eval z.1) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C]
    exact (eval_smooth a).comp contDiff_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, map_X, eval_X]
    exact hp.mul ((contDiff_apply ℝ _ i).comp (invariants_smooth.comp contDiff_snd))

theorem orbit_factorization (n : ℕ) :
    ∃ F : Tuple n × Tuple n → ℝ, ContDiff ℝ ∞ F ∧
      ∀ x y, F (x,P n y) = eval y (orbitPolynomial x) := by
  obtain ⟨p,hp⟩ := esymmAlgHom_surjective (Poly n) (show Fintype.card (Fin n) ≤ n by simp)
    ⟨universalOrbit n,universalOrbit_symmetric n⟩
  have he : aeval (fun i : Fin n => esymm (Fin n) (Poly n) (i.val+1)) p = universalOrbit n := by
    rw [← esymmAlgHom_apply,hp]
  refine ⟨_,joint_eval_smooth p,fun x y => ?_⟩
  rw [← specialize_orbit x, ← he, map_aeval_eq_aeval_map_map, eval_subst]
  simp only [P, invariants_powerSum, map_esymm, elementarySymm]

/-- A Lipschitz constant independent of the first tuple on a bounded ball. -/
theorem orbit_upper (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Tuple n, ‖x‖ ≤ R → ‖y‖ ≤ R →
      eval y (orbitPolynomial x) ≤ C * ‖P n x - P n y‖ := by
  obtain ⟨F,hF,he⟩ := orbit_factorization n
  let B := closedBall (0 : Tuple n) R
  have hB : IsCompact B := isCompact_closedBall _ _
  have hK : IsCompact (B ×ˢ (P n '' B)) :=
    hB.prod (hB.image (contDiff_powerSumMap n).continuous)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (hF.of_le (show 1 ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  refine ⟨L+1,by positivity,?_⟩
  intro x y hx hy
  have hx' : x ∈ B := by simpa [B, mem_closedBall] using hx
  have hy' : y ∈ B := by simpa [B, mem_closedBall] using hy
  have h := hL.norm_sub_le (x := (x,P n y)) (y := (x,P n x))
    ⟨hx',mem_image_of_mem _ hy'⟩ ⟨hx',mem_image_of_mem _ hx'⟩
  have hz : F (x,P n x) = 0 := (he x x).trans ((eval_orbit_zero x x).mpr ⟨1,rfl⟩)
  rw [hz,sub_zero,he,Prod.norm_def] at h
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h
  rw [norm_sub_rev (P n y)] at h
  exact (Real.le_norm_self _).trans (h.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (norm_nonneg _)))

theorem orbit_lower (x y : Tuple n) :
    ∃ σ : Equiv.Perm (Fin n),
      ‖x - y ∘ σ‖ ^ (2 * Fintype.card (Equiv.Perm (Fin n))) ≤ eval y (orbitPolynomial x) := by
  obtain ⟨σ,_,hσ⟩ := Finset.univ.exists_min_image
    (fun τ : Equiv.Perm (Fin n) => ‖x - y ∘ τ‖) Finset.univ_nonempty
  refine ⟨σ,?_⟩
  simp only [orbitPolynomial, map_prod, map_sum, map_pow, map_sub, eval_X, eval_C, pow_mul]
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun τ hτ => ?_
  have hd : ‖x - y ∘ τ‖ ≤ Real.sqrt (∑ i, (y (τ i) - x i)^2) := by
    rw [norm_sub_rev]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hi := Finset.single_le_sum (f := fun j => (y (τ j) - x j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mp ((hσ τ hτ).trans hd)

/-- Uniform Hölder control of the inverse of the power sums modulo permutation. -/
theorem orbit_bound {n : ℕ} (R : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 < d ∧ 0 < C ∧
      ∀ x y : Tuple n, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ∃ σ : Equiv.Perm (Fin n), ‖x - y ∘ σ‖ ^ d ≤ C * ‖P n x - P n y‖ := by
  obtain ⟨C,hC,h⟩ := orbit_upper n R
  refine ⟨2 * Fintype.card (Equiv.Perm (Fin n)),C,
    Nat.mul_pos (by decide) Fintype.card_pos,hC,?_⟩
  intro x y hx hy
  obtain ⟨σ,hσ⟩ := orbit_lower x y
  exact ⟨σ,hσ.trans (h x y hx hy)⟩

end HarnackFlows.Invariant
