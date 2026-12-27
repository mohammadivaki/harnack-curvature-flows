import HarnackFlows.Curvature.InvariantSecondJet

/-!
# Formula (2.7) and its value at coincident eigenvalues

We differentiate the identity defining the smooth quotient along
the line in direction $e_i-e_j$. At a coincidence the derivative of
the denominator is two.
-/

open Filter Function Set Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ} {Γ : Set (Tuple n)} {f : Tuple n → ℝ}
    {x : Tuple n} {U V : Mat n}

variable {i j : Fin n}

theorem divided_eq_divide (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hij : i ≠ j) (hx : x ∈ Γ) :
    divided f x i j = divide (partialAt f i - partialAt f j) i j x := by
  by_cases he : x i = x j
  · let d := partialAt f i - partialAt f j
    let q := divide d i j
    let v : Tuple n := Pi.single i 1 - Pi.single j 1
    let γ : ℝ → Tuple n := fun t => x + t • v
    have hz : ∀ y ∈ Γ, y i = y j → d y = 0 :=
      fun _ hy hy' => sub_eq_zero.mpr (partial_coincide ho hf hs hy hy')
    have hq : ContDiffOn ℝ ∞ q Γ := divide_smooth ho
      ((partial_smooth ho hf i).sub (partial_smooth ho hf j)) hz
    have hd : HasDerivAt γ v 0 := line_deriv _ _ _
    have ht : Tendsto γ (𝓝 0) (𝓝 x) := by simpa [γ] using hd.continuousAt.tendsto
    have ht' := ((hq.contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp [γ])
    have hh := ((hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)).mul ht'
    have hc : (fun t => fderiv ℝ f (γ t) v) =ᶠ[𝓝 (0:ℝ)]
        fun t => (2 * t) * (q ∘ γ) t := by
      filter_upwards [ht (ho.mem_nhds hx)] with t ht
      have heq : γ t i - γ t j = 2 * t := by
        simp [γ,v,he,hij,Ne.symm hij]
        ring
      rw [show fderiv ℝ f (γ t) v = d (γ t) by unfold v; rw [map_sub]; rfl,
        divide_eq hz ht,heq]
      rfl
    have h := (hh.congr_of_eventuallyEq hc).deriv
    simp only [mul_one,mul_zero,zero_mul,add_zero,Function.comp_apply,
      show γ 0 = x by simp [γ]] at h
    rw [divided,ite_eq_left he]
    change 1 / 2 * deriv (fun t => fderiv ℝ f (γ t) v) 0 = q x
    rw [h]
    ring
  · rw [divided,ite_eq_right he,divide,ite_eq_right he,Pi.sub_apply]

theorem divided_smooth (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hij : i ≠ j) :
    ContDiffOn ℝ ∞ (fun x => divided f x i j) Γ := by
  refine (divide_smooth ho ((partial_smooth ho hf i).sub (partial_smooth ho hf j))
    (i := i) (j := j) ?_).congr (fun _ hx => divided_eq_divide ho hs hf hij hx)
  exact fun _ hy hy' => sub_eq_zero.mpr (partial_coincide ho hf hs hy hy')

theorem divided_of_eq (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hij : i ≠ j) (hx : x ∈ Γ) (he : x i = x j) :
    divided f x i j = partialAt (partialAt f i - partialAt f j) i x := by
  rw [divided_eq_divide ho hs hf hij hx,divide,ite_eq_left he]
  simp [integralQ,path,he]

/-- Coordinate expansion of the Hessian on the diagonal entries. -/
theorem hessian_sum (hf : ContDiffAt ℝ 2 f x) (v : Tuple n) :
    secondDirDeriv f x v =
      ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fderiv ℝ f) x
        (Pi.single i 1) (Pi.single j 1) * v i * v j := by
  have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [secondDirDeriv_eq_fderiv2 hf]
  let L : (Tuple n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change L (fderiv ℝ (fderiv ℝ f) x v) = _
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i * (fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) v) = _
  conv_lhs => arg 2; rw [hv]
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul]
  ring

/-- On an admissible line, (2.7) has no acceleration term. -/
theorem eq_2_7 (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1)
    (B : Mat n) (hm : ∀ᶠ t in 𝓝 (0:ℝ), U * diagonal x * V + t • B ∈ domain Γ) :
    deriv (deriv (fun t : ℝ => val f (U * diagonal x * V + t • B))) 0 =
      (∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fderiv ℝ f) x
        (Pi.single i 1) (Pi.single j 1) * (V * B * U) i i * (V * B * U) j j) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        divided f x i j * (V * B * U) i j * (V * B * U) j i := by
  let A (t : ℝ) := U * diagonal x * V + t • B
  have hd : deriv A = fun _ => B := funext fun _ => (line_deriv _ _ _).deriv
  have h := second_along_curve (A := A) (t := 0) ho hΓ hs hf hx hVU hUV
    (by simp [A]) hm (by unfold A; fun_prop)
  have hc : ContDiffAt ℝ 2 f x := (hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  rw [hd,deriv_const',Matrix.mul_zero,Matrix.trace_zero,add_zero,variation,hessian_sum hc] at h
  exact h

/-- The same polynomial in the traces has (2.7) as its second
derivative in *all* matrix directions. Its second derivatives along
each admissible family are those of the spectral function.
No admissibility condition on the matrix direction $B$ occurs in
the formula for the second variation. -/
theorem eq_2_7_jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ F.Φ x = f x ∧
      fderiv ℝ F.Φ x = fderiv ℝ f x ∧
      (∀ U V B : Mat n, V * U = 1 → U * V = 1 →
        secondDirDeriv F.val (U * diagonal x * V) B = variation f x (V * B * U)) ∧
      ∀ (A : E → Mat n) (p : E), powerSumMatMap n (A p) = P n x →
        ContDiffAt ℝ 2 A p → (∀ᶠ y in 𝓝 p, A y ∈ domain Γ) →
        (F.val ∘ A) p = (val f ∘ A) p ∧
        fderiv ℝ (F.val ∘ A) p = fderiv ℝ (val f ∘ A) p ∧
        ∀ v, secondDirDeriv (F.val ∘ A) p v = secondDirDeriv (val f ∘ A) p v := by
  obtain ⟨F,hm,hv,hd,he,ha⟩ := second_jet E ho hΓ hs hf hx
  exact ⟨F,hm,hv,hd,fun _ _ B hVU hUV => variation_eq F hx hd he hVU hUV B,ha⟩

end HarnackFlows.Invariant

