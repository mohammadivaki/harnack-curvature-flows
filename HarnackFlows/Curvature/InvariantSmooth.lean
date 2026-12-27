import HarnackFlows.Curvature.InvariantPolynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Smooth descent for distinct principal curvatures

The derivative of the first $n$ power sums is an invertible diagonal
matrix times the transpose of a Vandermonde matrix. The local inverses
give the same value of a symmetric function on overlaps, giving a
single smooth representative in (2.5) on the simple spectrum locus.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


open scoped Matrix

abbrev Tuple (n : ℕ) := Fin n → ℝ

theorem derivative_apply (x v : Tuple n) (i : Fin n) :
    fderiv ℝ (powerSumMap n) x v i =
      ((i.val+1 : ℕ) : ℝ) * ((Matrix.vandermonde x)ᵀ.mulVec v) i := by
  have hd : DifferentiableAt ℝ (powerSumMap n) x :=
    (contDiff_powerSumMap n).differentiable (by simp) x
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
    (x := powerSumMap n x)
  have he : fderiv ℝ (powerSumVec (i.val+1)) x v = fderiv ℝ (powerSumMap n) x v i :=
    congrArg (fun L => L v) (hp.comp x hd.hasFDerivAt).fderiv
  rw [← he, fderiv_powerSumVec_apply (i.val+1) (Nat.succ_pos _) x v, Nat.add_sub_cancel]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem derivative_injective {x : Tuple n} (hx : Injective x) :
    Injective (fderiv ℝ (powerSumMap n) x) := by
  have hu : IsUnit (Matrix.vandermonde x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    exact hx
  intro u v h
  apply Matrix.mulVec_injective_of_isUnit hu
  funext i
  have he := congrFun h i
  rw [derivative_apply, derivative_apply] at he
  exact mul_left_cancel₀ (by positivity) he

theorem local_section {x : Tuple n} (hx : Injective x) :
    ∃ s : Tuple n → Tuple n, s (powerSumMap n x) = x ∧
      ContDiffAt ℝ ∞ s (powerSumMap n x) ∧
      ∀ᶠ z in 𝓝 (powerSumMap n x), powerSumMap n (s z) = z := by
  let L := (fderiv ℝ (powerSumMap n) x).toLinearMap
  have hi : Injective L := derivative_injective hx
  let e := (LinearEquiv.ofBijective L
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hs : ContDiffAt ℝ ∞ (powerSumMap n) x := (contDiff_powerSumMap n).contDiffAt
  have hd : HasFDerivAt (powerSumMap n) (e : Tuple n →L[ℝ] Tuple n) x :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let P := hs.toOpenPartialHomeomorph (powerSumMap n) hd hn
  refine ⟨_,hs.localInverse_apply_image hd hn,hs.to_localInverse hd hn,?_⟩
  filter_upwards [P.open_target.mem_nhds (hs.image_mem_toOpenPartialHomeomorph_target hd hn)]
    with z hz
  exact P.right_inv hz

def desc (f : Tuple n → ℝ) : Tuple n → ℝ := f ∘ invFun (powerSumMap n)

def SymmetricOn (Γ : Set (Tuple n)) (f : Tuple n → ℝ) : Prop :=
  ∀ x ∈ Γ, ∀ σ : Equiv.Perm (Fin n), f (x ∘ σ) = f x

variable {Γ : Set (Tuple n)} {f : Tuple n → ℝ}

theorem desc_eq (hs : SymmetricOn Γ f) {x : Tuple n} (hx : x ∈ Γ) :
    desc f (powerSumMap n x) = f x := by
  have he : powerSumMap n (invFun (powerSumMap n) (powerSumMap n x)) = powerSumMap n x :=
    invFun_eq ⟨x,rfl⟩
  obtain ⟨σ,hσ⟩ := (powerSum_eq_iff _ _).mp he
  rw [desc, comp_apply, hσ, hs x hx σ]

theorem desc_smooth (ho : IsOpen Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    {x : Tuple n} (hx : x ∈ Γ) (hi : Injective x) :
    ContDiffAt ℝ ∞ (desc f) (powerSumMap n x) := by
  obtain ⟨s,he,hc,hr⟩ := local_section hi
  have hm : s (powerSumMap n x) ∈ Γ := he.symm ▸ hx
  have hn := ho.mem_nhds hm
  refine ((hf.contDiffAt hn).comp _ hc).congr_of_eventuallyEq ?_
  filter_upwards [hr,hc.continuousAt hn] with z hz hy
  exact (congrArg (desc f) hz).symm.trans (desc_eq hs hy)

theorem image_open (ho : IsOpen Γ) (hi : ∀ x ∈ Γ, Injective x) :
    IsOpen (powerSumMap n '' Γ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,he,hc,hr⟩ := local_section (hi x hx)
  have hm : s (powerSumMap n x) ∈ Γ := he.symm ▸ hx
  filter_upwards [hr,hc.continuousAt (ho.mem_nhds hm)] with z hz hy
  exact ⟨s z,hy,hz⟩

def simpleOperator (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hi : ∀ x ∈ Γ, Injective x) :
    OperatorCurvatureFn n Γ where
  m := n
  ρ := desc f
  Ω_ρ := powerSumMap n '' Γ
  isOpen_Ω_ρ := image_open ho hi
  ρ_smooth := by
    rintro _ ⟨x,hx,rfl⟩
    exact (desc_smooth ho hs hf hx (hi x hx)).contDiffWithinAt
  mem_Ω_ρ := fun x hx => ⟨x,hx,rfl⟩

theorem simpleOperator_Φ (ho : IsOpen Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hi : ∀ x ∈ Γ, Injective x) :
    EqOn (simpleOperator ho hs hf hi).Φ f Γ := fun _ hx => desc_eq hs hx

end HarnackFlows.Invariant

