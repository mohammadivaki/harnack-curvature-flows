import HarnackFlows.Curvature.InvariantSecondJet
import HarnackFlows.Curvature.InvariantForms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Mixed second derivatives and bilinear forms

We polarize (2.7). For a variation of the second fundamental form at
a fixed metric, the matrix $g^{-1}h_{\mathrm{sym}}$ depends linearly
on $h$. The acceleration term vanishes in this case.
-/

open Filter Function Set Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ} {Γ : Set (Tuple n)} {f : Tuple n → ℝ}
    {x : Tuple n} {U V W : Mat n}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mixedVariation (f : Tuple n → ℝ) (x : Tuple n) (B C : Mat n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (diag B) (diag C) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      divided f x i j * (B i j * C j i + C i j * B j i) / 2

theorem second_add {g : E → ℝ} {p : E} (hg : ContDiffAt ℝ 2 g p) (u v : E) :
    secondDirDeriv g p (u+v) =
      secondDirDeriv g p u + secondDirDeriv g p v + 2 * fderiv ℝ (fderiv ℝ g) p u v := by
  simp only [secondDirDeriv_eq_fderiv2 hg,map_add,FunLike.coe_add,Pi.add_apply]
  rw [(hg.isSymmSndFDerivAt (by simp)).eq v u]
  ring

theorem variation_add (hf : ContDiffAt ℝ 2 f x) (B C : Mat n) :
    variation f x (B+C) = variation f x B + variation f x C +
      2 * mixedVariation f x B C := by
  have he :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        divided f x i j * (B+C) i j * (B+C) j i) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, divided f x i j * B i j * B j i) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, divided f x i j * C i j * C j i) +
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        divided f x i j * (B i j * C j i + C i j * B j i) / 2) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.add_apply,Matrix.add_apply]
    ring
  unfold variation mixedVariation
  rw [Matrix.diag_add,second_add hf,he]
  ring

theorem val_comp_smooth (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) {A : E → Mat n} {p : E}
    (hm : ∀ᶠ y in 𝓝 p, A y ∈ domain Γ) (hA : ContDiffAt ℝ 2 A p) :
    ContDiffAt ℝ 2 (val f ∘ A) p := by
  have hu : A ⁻¹' domain Γ ∈ 𝓝 p := hm
  exact (((val_smooth ho hΓ hs hf _ hm.self_of_nhds).of_le (by simp)).comp p
    (hA.contDiffWithinAt (s := A ⁻¹' domain Γ)) (fun _ h => h)).contDiffAt hu

/-- The polarized second derivative of an arbitrary admissible family. -/
theorem mixed_along_family (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) (hx : x ∈ Γ) (hVU : V * U = 1) (hUV : U * V = 1)
    {A : E → Mat n} {p : E} (hp : A p = U * diagonal x * V)
    (hm : ∀ᶠ y in 𝓝 p, A y ∈ domain Γ) (hA : ContDiffAt ℝ 2 A p) (u v : E) :
    fderiv ℝ (fderiv ℝ (val f ∘ A)) p u v =
      mixedVariation f x (V * fderiv ℝ A p u * U) (V * fderiv ℝ A p v * U) +
      (U * diagonal (fun i => partialAt f i x) * V * fderiv ℝ (fderiv ℝ A) p u v).trace := by
  have hd := theorem_2_3_ii ho hΓ hs hf hx hVU hUV hp hm hA
  have h := hd (u+v)
  have hc : ContDiffAt ℝ 2 f x := (hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  rw [second_add (val_comp_smooth ho hΓ hs hf hm hA),hd u,hd v] at h
  simp only [map_add,FunLike.coe_add,Pi.add_apply,Matrix.mul_add,Matrix.add_mul,
    variation_add hc,Matrix.trace_add] at h
  rw [(hA.isSymmSndFDerivAt (by simp)).eq v u] at h
  linarith

open OperatorCurvatureFn

/-- Raising the first index at a fixed metric is linear in the form. -/
def raiseForm (g : Mat n) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => (matSym g)⁻¹ * matSym h
    map_add' := by
      intro A B
      simp only [matSym,transpose_add]
      rw [add_add_add_comm A B]
      simp only [smul_add,Matrix.mul_add]
    map_smul' := by
      intro c A
      simp only [matSym,transpose_smul,RingHom.id_apply]
      rw [← smul_add,smul_comm (1/2 : ℝ) c,Matrix.mul_smul]
  }

set_option maxHeartbeats 600000 in
theorem raise_near (ho : IsOpen Γ) {g h : Mat n} (hb : (g,h) ∈ pairDomain Γ) :
    ∀ᶠ z in 𝓝 h, raiseForm g z ∈ domain Γ := by
  have hc : ContinuousAt (fun z : Mat n => (g,z)) h := by fun_prop
  filter_upwards [hc ((pairDomain_open ho).mem_nhds hb)] with z hz
  change shape (g,z) ∈ domain Γ
  exact shape_mapsTo hz

theorem raise_deriv (g h : Mat n) : fderiv ℝ (raiseForm g) h = raiseForm g :=
  (raiseForm g).hasFDerivAt.fderiv

theorem raise_second (g h a b : Mat n) : fderiv ℝ (fderiv ℝ (raiseForm g)) h a b = 0 := by
  rw [show fderiv ℝ (raiseForm g) = fun _ => raiseForm g from funext (raise_deriv g)]
  simp

variable {g h : Mat n}

set_option maxHeartbeats 600000 in
/-- Formula (2.7) for a variation of the second fundamental form. -/
theorem pair_second (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ)
    (hb : (g,h) ∈ pairDomain Γ) (hx : x ∈ Γ)
    (hVU : V * U = 1) (hUV : U * V = 1) (he : shape (g,h) = U * diagonal x * V)
    (a : Mat n) :
    secondDirDeriv (fun z => pairVal f (g,z)) h a =
      variation f x (V * ((matSym g)⁻¹ * matSym a) * U) := by
  have hh := theorem_2_3_ii (A := raiseForm g) (p := h) ho hΓ hs hf hx hVU hUV he
    (raise_near ho hb) (raiseForm g).contDiff.contDiffAt a
  rw [raise_deriv,raise_second, Matrix.mul_zero, Matrix.trace_zero,add_zero] at hh
  exact hh

set_option maxHeartbeats 600000 in
/-- The Hessian with respect to the second fundamental form at a fixed metric. -/
theorem pair_mixed (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ)
    (hb : (g,h) ∈ pairDomain Γ) (hx : x ∈ Γ)
    (hVU : V * U = 1) (hUV : U * V = 1) (he : shape (g,h) = U * diagonal x * V)
    (a b : Mat n) :
    fderiv ℝ (fderiv ℝ (fun z => pairVal f (g,z))) h a b =
      mixedVariation f x (V * ((matSym g)⁻¹ * matSym a) * U)
        (V * ((matSym g)⁻¹ * matSym b) * U) := by
  have hh := mixed_along_family (A := raiseForm g) (p := h) ho hΓ hs hf hx hVU hUV he
    (raise_near ho hb) (raiseForm g).contDiff.contDiffAt a b
  rw [raise_deriv,raise_second, Matrix.mul_zero, Matrix.trace_zero,add_zero] at hh
  exact hh

end HarnackFlows.Invariant

