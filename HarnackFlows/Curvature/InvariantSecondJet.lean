import HarnackFlows.Curvature.InvariantJet

/-!
# The quadratic approximation in power sums

At a fixed admissible spectrum we construct a quadratic polynomial
of the traces. Its composition with every admissible smooth family
agrees through order two with the prescribed symmetric function.
-/

open Filter Function Set Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ} {Γ : Set (Tuple n)} {f : Tuple n → ℝ}
    {x : Tuple n} {U V W : Mat n}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivatives_on_image (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ a : Tuple n → Form n, (∀ z ∈ P n '' Γ, HasFDerivWithinAt (desc f) (a z) (P n '' Γ) z) ∧
      ContDiffOn ℝ ∞ a (P n '' Γ) := by
  obtain ⟨b,hb,he⟩ := gradient ho hΓ hs hf
  let d : Data n := fun i => desc (b i)
  refine ⟨form d,?_,form_smooth (fun i => desc_contDiffOn ho hΓ (hb i).2 (hb i).1)⟩
  rintro _ ⟨y,hy,rfl⟩
  have hh : form d (P n y) = form b y := by
    unfold form
    exact Finset.sum_congr rfl fun i _ => by rw [show d i (P n y) = b i y from desc_eq (hb i).2 hy]
  rw [hh]
  exact derivative_within ho hs hf (form_smooth (fun i => (hb i).1)).continuousOn
    (fun z hz v => (he z hz v).trans (form_apply b z _).symm) hy

theorem second_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    secondDirDeriv f x v = secondDirDeriv g x v := by
  unfold secondDirDeriv
  apply Filter.EventuallyEq.deriv_eq
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x v 0).continuousAt.tendsto
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr h)] with t ht
  change f =ᶠ[𝓝 (x+t • v)] g at ht
  rw [ht.fderiv_eq]

def quadraticOperator (Γ : Set (Tuple n)) (x : Tuple n) (c : ℝ)
    (L : Form n) (B : Tuple n →L[ℝ] Form n) : OperatorCurvatureFn n Γ where
  m := n
  ρ := quad (P n x) c L B
  Ω_ρ := univ
  isOpen_Ω_ρ := isOpen_univ
  ρ_smooth := (quad_smooth _ _ _ _).contDiffOn
  mem_Ω_ρ := fun _ _ => mem_univ _

/-- One operator polynomial suffices for all parameter families
through the specified spectrum. -/
theorem second_jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ F.Φ x = f x ∧
      fderiv ℝ F.Φ x = fderiv ℝ f x ∧
      (∀ v, secondDirDeriv F.Φ x v = secondDirDeriv f x v) ∧
      ∀ (A : E → Mat n) (p : E), powerSumMatMap n (A p) = P n x →
        ContDiffAt ℝ 2 A p → (∀ᶠ y in 𝓝 p, A y ∈ domain Γ) →
        (F.val ∘ A) p = (val f ∘ A) p ∧
        fderiv ℝ (F.val ∘ A) p = fderiv ℝ (val f ∘ A) p ∧
        ∀ v, secondDirDeriv (F.val ∘ A) p v = secondDirDeriv (val f ∘ A) p v := by
  obtain ⟨a,ha,hsma⟩ := derivatives_on_image ho hΓ hs hf
  let B := fderivWithin ℝ a (P n '' Γ) (P n x)
  let F := quadraticOperator Γ x (desc f (P n x)) (a (P n x)) B
  have hb : HasFDerivWithinAt a B (P n '' Γ) (P n x) :=
    (hsma.differentiableOn (by simp) _ (mem_image_of_mem _ hx)).hasFDerivWithinAt
  have hm : ∀ᶠ y in 𝓝 x, P n y ∈ P n '' Γ :=
    (ho.eventually_mem hx).mono fun _ hy => mem_image_of_mem _ hy
  have he : desc f ∘ P n =ᶠ[𝓝 x] f :=
    (ho.eventually_mem hx).mono fun _ hy => desc_eq hs hy
  obtain ⟨h₀,h₁,h₂⟩ := second_jet_within ha hb
    ((contDiff_powerSumMap n).contDiffAt.of_le (by simp)) hm
  refine ⟨F,rfl,h₀.trans he.self_of_nhds,h₁.trans he.fderiv_eq,
    fun v => (h₂ v).trans (second_congr he v),?_⟩
  intro A p heq hA hmem
  let T := powerSumMatMap n ∘ A
  have hh : ContDiffAt ℝ 2 T p :=
    ((contDiff_powerSumMatMap n).contDiffAt.of_le (by simp)).comp p hA
  have hp : T p = P n x := heq
  rw [← hp] at hb
  have h := second_jet_within (h := T) ha hb hh hmem
  dsimp only at h
  rw [hp] at h
  exact h

/-- The divided difference in (2.7), including its value at a
repeated eigenvalue. Only the terms with distinct indices occur. -/
def divided (f : Tuple n → ℝ) (x : Tuple n) (i j : Fin n) : ℝ :=
  if x i = x j then
    (1 / 2 : ℝ) * secondDirDeriv f x (Pi.single i 1 - Pi.single j 1)
  else (partialAt f i x - partialAt f j x) / (x i - x j)

/-- The quadratic expression in (2.7) in an eigenbasis. -/
def variation (f : Tuple n → ℝ) (x : Tuple n) (B : Mat n) : ℝ :=
  secondDirDeriv f x (diag B) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, divided f x i j * B i j * B j i

theorem divided_eq (F : OperatorCurvatureFn n Γ) (hx : x ∈ Γ)
    (hd : fderiv ℝ F.Φ x = fderiv ℝ f x)
    (he : ∀ v, secondDirDeriv F.Φ x v = secondDirDeriv f x v)
    {i j : Fin n} (hij : i ≠ j) : F.offDiagCoeff x i j = divided f x i j := by
  by_cases h : x i = x j
  · rw [divided,ite_eq_left h,F.offDiagCoeff_eq_half_secondDirDeriv_of_eq hx hij h,he]
  · rw [divided,ite_eq_right h,F.offDiagCoeff_eq_div hx h,hd]
    rfl

theorem variation_eq (F : OperatorCurvatureFn n Γ) (hx : x ∈ Γ)
    (hd : fderiv ℝ F.Φ x = fderiv ℝ f x)
    (he : ∀ v, secondDirDeriv F.Φ x v = secondDirDeriv f x v)
    (hVU : V * U = 1) (hUV : U * V = 1) (B : Mat n) :
    secondDirDeriv F.val (U * diagonal x * V) B = variation f x (V * B * U) := by
  have hh : U * (V * B * U) * V = B := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hUV,Matrix.one_mul,
      Matrix.mul_assoc,hUV,Matrix.mul_one]
  have hc := F.secondDirDeriv_val_conj (F.diag_mem_Ω hx) hVU hUV (V * B * U)
  rw [hh,F.secondDirDeriv_val_diagonal hx,he] at hc
  rw [hc,variation]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [divided_eq F hx hd he (Finset.mem_erase.mp hj).1.symm]

/-- The second variation along a family consists of (2.7) and the
first derivative applied to the acceleration of the family. The
matrix in the variation term need not be self-adjoint. -/
theorem theorem_2_3_ii (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1)
    {A : E → Mat n} {p : E} (hp : A p = U * diagonal x * V)
    (hm : ∀ᶠ y in 𝓝 p, A y ∈ domain Γ) (hA : ContDiffAt ℝ 2 A p) (v : E) :
    secondDirDeriv (val f ∘ A) p v =
      variation f x (V * fderiv ℝ A p v * U) +
      (U * diagonal (fun i => partialAt f i x) * V * fderiv ℝ (fderiv ℝ A) p v v).trace := by
  obtain ⟨F,_,_,hd,he,h⟩ := second_jet E ho hΓ hs hf hx
  have hh : powerSumMatMap n (A p) = P n x := by
    rw [hp,powerSumMatMap_conj _ _ _ _ hVU hUV,powerSumMatMap_diagonal]
  have hw : A p ∈ F.Ω := hp.symm ▸ F.conj_mem_Ω (F.diag_mem_Ω hx) hVU hUV
  have hF := (F.contDiffAt_val hw).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  rw [← (h A p hh hA hm).2.2 v, second_comp hF hA, F.fderiv_val_apply hw,hp,
    F.gradOp_conj _ _ _ hVU hUV,F.gradOp_diagonal hx,hd,variation_eq F hx hd he hVU hUV]
  rfl

theorem acceleration {A : ℝ → E} {t : ℝ} (hA : ContDiffAt ℝ 2 A t) :
    fderiv ℝ (fderiv ℝ A) t 1 1 = deriv (deriv A) t := by
  have hd := (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh := hd.hasDerivAt.clm_apply (hasDerivAt_const t (1 : ℝ))
  simp only [map_zero,add_zero,deriv] at hh
  exact hh.deriv.symm

/-- At the time of evaluation a diagonalization is required. Nearby,
only the first $n$ traces must be the power sums of an admissible tuple. -/
theorem second_along_curve (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1)
    {A : ℝ → Mat n} {t : ℝ} (ht : A t = U * diagonal x * V)
    (hm : ∀ᶠ s in 𝓝 t, A s ∈ domain Γ) (hA : ContDiffAt ℝ 2 A t) :
    deriv (deriv (val f ∘ A)) t =
      variation f x (V * deriv A t * U) +
      (U * diagonal (fun i => partialAt f i x) * V * deriv (deriv A) t).trace := by
  have hh := theorem_2_3_ii ho hΓ hs hf hx hVU hUV ht hm hA 1
  rw [secondDirDeriv, acceleration hA] at hh
  have he : (fun r : ℝ => fderiv ℝ (val f ∘ A) (t + r • (1 : ℝ)) 1) =
      fun r => deriv (val f ∘ A) (t + r) := by
    simp only [smul_eq_mul,mul_one,deriv]
  rw [he,deriv_comp_const_add,add_zero] at hh
  exact hh


end HarnackFlows.Invariant

