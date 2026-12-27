import HarnackFlows.Curvature.InvariantExtension
import HarnackFlows.Curvature.InvariantSecondFormula

/-!
# Smooth functions of the elementary invariants and Theorem 2.3

The extension gives one function on an open set for all admissible
spectra. Newton's identities pass from the elementary symmetric functions
to the traces as in (2.5) and (2.6). The same operator has both of the
differentials in Theorem 2.3 in every matrix direction.
-/

open Filter Function Set Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ} {Γ : Set (Tuple n)} {f : Tuple n → ℝ}

section Elementary

open MvPolynomial Finset

def elementaryMap (x : Tuple n) : Tuple n := fun i => elementarySymm (i.val+1) x

theorem power_in_elementary (m : ℕ) :
    ∃ r : Poly n, ∀ x : Tuple n, eval (elementaryMap x) r = powerSumVec m x := by
  let q : Poly n := ∑ i : Fin n, X i ^ m
  have hq : q.IsSymmetric := by
    intro σ
    simp only [q,map_sum,map_pow,rename_X]
    exact Equiv.sum_comp σ (fun i : Fin n => (X i : Poly n)^m)
  obtain ⟨p,hp⟩ := esymmAlgHom_surjective ℝ (show Fintype.card (Fin n) ≤ n by simp) ⟨q,hq⟩
  have he : aeval (fun i : Fin n => esymm (Fin n) ℝ (i.val+1)) p = q := by
    rw [← esymmAlgHom_apply,hp]
  refine ⟨p,fun x => ?_⟩
  have h := eval_subst x (fun i : Fin n => esymm (Fin n) ℝ (i.val+1)) p
  rw [he] at h
  exact h.symm.trans (by simp [q,powerSumVec])

/-- The assertion about elementary symmetric functions on p. 13. -/
theorem elementary_representation (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ (U : Set (Tuple n)) (g : Tuple n → ℝ),
      IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧ MapsTo elementaryMap Γ U ∧
        EqOn (g ∘ elementaryMap) f Γ := by
  obtain ⟨F,_,hF⟩ := power_sum_representation ho hΓ hs hf
  choose r hr using fun i : Fin F.m => power_in_elementary (n := n) (i.val+1)
  let A : Tuple n → Tuple F.m := fun x i => eval x (r i)
  have hc : ContDiff ℝ ∞ A := contDiff_pi.mpr fun i => eval_smooth _
  have he (x : Tuple n) : A (elementaryMap x) = powerSumMap F.m x :=
    funext fun i => hr i x
  refine ⟨A ⁻¹' F.Ω_ρ,F.ρ ∘ A,F.isOpen_Ω_ρ.preimage hc.continuous,
    F.ρ_smooth.comp hc.contDiffOn (fun _ hx => hx),?_,?_⟩
  · intro x hx
    rw [Set.mem_preimage,he]
    exact F.mem_Ω_ρ _ hx
  · intro x hx
    rw [comp_apply,comp_apply,he]
    exact hF hx

end Elementary

open Matrix

/-- Equations (2.5) and (2.6), using the first n power sums. -/
theorem eq_2_5_2_6 (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ EqOn F.Φ f Γ ∧
      IsOpen F.Ω ∧ ContDiffOn ℝ ∞ F.val F.Ω ∧
      ∀ x ∈ Γ, ∀ U V : Mat n, V * U = 1 → U * V = 1 →
        U * diagonal x * V ∈ F.Ω ∧ F.val (U * diagonal x * V) = f x := by
  obtain ⟨W,g,hw,hg,hm,he⟩ := elementary_representation ho hΓ hs hf
  let F : OperatorCurvatureFn n Γ := ofElementary g hw hg hm
  have hF : EqOn F.Φ f Γ := fun x hx => (ofElementary_Φ g hw hg hm x).trans (he hx)
  refine ⟨F,rfl,hF,F.isOpen_Ω,F.contDiffOn_val,?_⟩
  intro x hx U V hv hu
  refine ⟨F.conj_mem_Ω (F.diag_mem_Ω hx) hv hu,?_⟩
  rw [F.val_conj _ _ _ hv hu,F.val_diagonal,hF hx]

/-- One operator on an open set. The direction B need not be symmetric
or preserve the set of matrices with real spectrum. -/
theorem theorem_2_3 (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ EqOn F.Φ f Γ ∧
      IsOpen F.Ω ∧ ContDiffOn ℝ ∞ F.val F.Ω ∧
      (∀ W ∈ F.Ω, ∀ B, fderiv ℝ F.val W B = (F.gradOp W * B).trace) ∧
      ∀ x ∈ Γ, ∀ U V : Mat n, V * U = 1 → U * V = 1 →
        U * diagonal x * V ∈ F.Ω ∧ F.val (U * diagonal x * V) = f x ∧
        F.gradOp (U * diagonal x * V) = U * diagonal (fun i => partialAt f i x) * V ∧
        ∀ B : Mat n, secondDirDeriv F.val (U * diagonal x * V) B =
          (∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fderiv ℝ f) x
            (Pi.single i 1) (Pi.single j 1) * (V * B * U) i i * (V * B * U) j j) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            divided f x i j * (V * B * U) i j * (V * B * U) j i := by
  obtain ⟨F,hm,he,hu,hv,hd⟩ := eq_2_5_2_6 ho hΓ hs hf
  refine ⟨F,hm,he,hu,hv,fun _ hW => F.fderiv_val_apply hW,?_⟩
  intro x hx U V hVU hUV
  have h : F.Φ =ᶠ[𝓝 x] f := (ho.eventually_mem hx).mono fun _ hy => he hy
  obtain ⟨ha,hb⟩ := hd _ hx U V hVU hUV
  refine ⟨ha,hb,?_,?_⟩
  · rw [F.gradOp_conj _ _ _ hVU hUV,F.gradOp_diagonal hx,h.fderiv_eq]
    rfl
  · intro B
    rw [variation_eq F hx h.fderiv_eq (second_congr h) hVU hUV,variation,
      hessian_sum ((hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp))]
    rfl

end HarnackFlows.Invariant
