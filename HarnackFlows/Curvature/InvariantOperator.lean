import HarnackFlows.Curvature.InvariantImage
import HarnackFlows.Curvature.Bilinear

/-!
# Operator derivatives along a real spectrum

If the first $n$ traces are the power sums of a tuple in $Γ$, the
representative on the image gives an operator value. This applies in
particular to every smooth family of diagonalizable operators with
real eigenvalues in $Γ$. No smoothly varying eigenbasis is required.

At a fixed tuple we realize the first derivative by an affine function
of the traces. Thus the trace formula in Theorem 2.3(i) applies to
arbitrary variations of the family, including non-selfadjoint ones.
-/

open Filter Function Set Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def domain (Γ : Set (Tuple n)) : Set (Mat n) := powerSumMatMap n ⁻¹' (P n '' Γ)

def val (f : Tuple n → ℝ) : Mat n → ℝ := desc f ∘ powerSumMatMap n

variable {Γ : Set (Tuple n)} {f : Tuple n → ℝ}
    {x : Tuple n} {U V W : Mat n}

theorem mem_domain (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1) :
    U * diagonal x * V ∈ domain Γ := by
  rw [domain,mem_preimage,powerSumMatMap_conj _ _ _ _ hVU hUV,powerSumMatMap_diagonal]
  exact ⟨x,hx,rfl⟩

theorem val_eigenbasis (hs : SymmetricOn Γ f) (hx : x ∈ Γ)
    (hVU : V * U = 1) (hUV : U * V = 1) : val f (U * diagonal x * V) = f x := by
  rw [val,Function.comp_apply,powerSumMatMap_conj _ _ _ _ hVU hUV,powerSumMatMap_diagonal,desc_eq hs hx]

theorem val_eq_operator (F : OperatorCurvatureFn n Γ) (hx : x ∈ Γ)
    (hVU : V * U = 1) (hUV : U * V = 1) :
    val F.Φ (U * diagonal x * V) = F.val (U * diagonal x * V) := by
  have hs : SymmetricOn Γ F.Φ := fun z _ σ => F.Φ_perm z σ
  rw [val_eigenbasis hs hx hVU hUV,F.val_conj _ _ _ hVU hUV,F.val_diagonal]

theorem val_smooth (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) : ContDiffOn ℝ ∞ (val f) (domain Γ) :=
  (desc_contDiffOn ho hΓ hs hf).comp (contDiff_powerSumMatMap n).contDiffOn (fun _ hw => hw)

theorem val_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    {A : E → Mat n} {D : Set E} (hA : ContDiffOn ℝ ∞ A D)
    (hm : ∀ t ∈ D, ∃ (y : Tuple n) (U V : Mat n), y ∈ Γ ∧ V * U = 1 ∧ U * V = 1 ∧
      A t = U * diagonal y * V) :
    ContDiffOn ℝ ∞ (fun t => val f (A t)) D := by
  apply (val_smooth ho hΓ hs hf).comp hA
  intro t ht
  obtain ⟨y,U,V,hy,hVU,hUV,he⟩ := hm t ht
  rw [he]
  exact mem_domain hy hVU hUV

/-- This operator matches the value and derivative at the specified spectrum.
It is used only at that spectrum. -/
def affineOperator (Γ : Set (Tuple n)) (x : Tuple n) (c : ℝ) (L : Form n) :
    OperatorCurvatureFn n Γ where
  m := n
  ρ := fun z => c + L (z - P n x)
  Ω_ρ := univ
  isOpen_Ω_ρ := isOpen_univ
  ρ_smooth := (contDiff_const.add (L.contDiff.comp
    (contDiff_id.sub contDiff_const))).contDiffOn
  mem_Ω_ρ := fun _ _ => mem_univ _

theorem affine_deriv (x : Tuple n) (c : ℝ) (L : Form n) (p : Tuple n) :
    HasFDerivAt (fun z => c + L (z - P n x)) L p := by
  simpa using! (L.hasFDerivAt (x := p)).sub_const (L (P n x)) |>.const_add c

theorem first_jet (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ F.Φ x = f x ∧
      fderiv ℝ F.Φ x = fderiv ℝ f x ∧
      ∀ W : Mat n, powerSumMatMap n W = P n x →
        W ∈ F.Ω ∧ F.val W = val f W ∧
        HasFDerivWithinAt (val f) (fderiv ℝ F.val W) (domain Γ) W := by
  obtain ⟨a,ha,he⟩ := gradient ho hΓ hs hf
  let L := form a x
  let F := affineOperator Γ x (f x) L
  have hd : HasFDerivWithinAt (desc f) L (P n '' Γ) (P n x) :=
    derivative_within ho hs hf (form_smooth (fun i => (ha i).1)).continuousOn
      (fun z hz v => (he z hz v).trans (form_apply a z _).symm) hx
  refine ⟨F,rfl,?_,?_,?_⟩
  · change f x + L (P n x - P n x) = f x
    simp
  · have hP := (contDiff_powerSumMap n).differentiable (by simp) x
    have d : HasFDerivAt F.Φ (L.comp (fderiv ℝ (P n) x)) x :=
      (affine_deriv x (f x) L _).comp x hP.hasFDerivAt
    rw [d.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    exact (form_apply a x _).trans (he x hx v).symm
  intro W hW
  refine ⟨Set.mem_univ _,?_,?_⟩
  · change f x + L (powerSumMatMap n W - P n x) = desc f (powerSumMatMap n W)
    rw [hW,sub_self,map_zero,add_zero]
    exact (desc_eq hs hx).symm
  · have hP := (contDiff_powerSumMatMap n).differentiable (by simp) W
    have d : HasFDerivAt F.val (L.comp (fderiv ℝ (powerSumMatMap n) W)) W :=
      (affine_deriv x (f x) L _).comp W hP.hasFDerivAt
    rw [d.fderiv]
    rw [← hW] at hd
    exact hd.comp W hP.hasFDerivAt.hasFDerivWithinAt (fun _ h => h)

theorem theorem_2_3_i (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1) :
    ∃ D : Mat n →L[ℝ] ℝ, HasFDerivWithinAt (val f) D (domain Γ) (U * diagonal x * V) ∧
      ∀ B, D B = (U * diagonal (fun i => partialAt f i x) * V * B).trace := by
  obtain ⟨F,_,_,hd,hw⟩ := first_jet ho hΓ hs hf hx
  obtain ⟨hm,_,hd'⟩ := hw (U * diagonal x * V) (by
    rw [powerSumMatMap_conj _ _ _ _ hVU hUV,powerSumMatMap_diagonal])
  refine ⟨_,hd',fun B => ?_⟩
  rw [F.fderiv_val_apply hm,F.gradOp_conj _ _ _ hVU hUV,F.gradOp_diagonal hx,hd]
  rfl

/-- No symmetry assumption on the derivative of the matrix curve. -/
theorem along_curve (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1)
    {A : ℝ → Mat n} {t : ℝ} (ht : A t = U * diagonal x * V)
    (hm : ∀ᶠ s in 𝓝 t, A s ∈ domain Γ) (hd : HasDerivAt A W t) :
    HasDerivAt (fun s => val f (A s))
      (U * diagonal (fun i => partialAt f i x) * V * W).trace t := by
  obtain ⟨D,hD,he⟩ := theorem_2_3_i ho hΓ hs hf hx hVU hUV
  rw [← ht] at hD
  rw [← he W]
  exact hD.comp_hasDerivAt t hd hm

end HarnackFlows.Invariant

