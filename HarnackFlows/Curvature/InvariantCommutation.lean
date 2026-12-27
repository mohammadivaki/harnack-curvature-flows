import HarnackFlows.Curvature.WhitneyData
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiation with respect to power sums

The factorization of the differential gives smooth symmetric coefficients.
The corresponding derivatives commute on simple spectra by the ordinary
Schwarz theorem and hence everywhere by continuity.
-/

open Filter Set Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

structure Sym (n : ℕ) where
  val : Tuple n → ℝ
  smooth : ContDiff ℝ ∞ val
  symm : SymmetricOn univ val

namespace Sym

variable {n : ℕ} (f : Sym n)

theorem coords : ∃ a : Fin n → Sym n, ∀ x v,
    fderiv ℝ f.val x v = ∑ i, (a i).val x * fderiv ℝ (P n) x v i := by
  obtain ⟨a,ha,he⟩ := gradient isOpen_univ (fun _ _ _ => mem_univ _) f.symm f.smooth.contDiffOn
  exact ⟨fun i => ⟨a i,contDiffOn_univ.mp (ha i).1,(ha i).2⟩,fun x => he _ (mem_univ x)⟩

def D (i : Fin n) : Sym n := f.coords.choose i

theorem derivative (x v : Tuple n) :
    fderiv ℝ f.val x v = ∑ i, (f.D i).val x * fderiv ℝ (P n) x v i :=
  f.coords.choose_spec _ _

theorem spectrum {x : Tuple n} (hi : Injective x) (i : Fin n) :
    (f.D i).val x = fderiv ℝ (desc f.val) (P n x) (Pi.single i 1) := by
  let a := fun i => (f.D i).val
  have hh : HasFDerivWithinAt (desc f.val) (form a x) (P n '' univ) (P n x) :=
    derivative_within isOpen_univ f.symm f.smooth.contDiffOn
      (form_smooth (k := ∞) (fun i => (f.D i).smooth.contDiffOn)).continuousOn
      (fun z _ v => (f.derivative z v).trans (form_apply a z _).symm) (mem_univ _)
  have mem : P n '' univ ∈ 𝓝 (P n x) := by
    obtain ⟨s,_,_,he⟩ := local_section hi
    filter_upwards [he] with z hz using ⟨s z,mem_univ _,hz⟩
  rw [(hh.hasFDerivAt mem).fderiv,form_apply]
  simp [Pi.single_apply,a]

theorem spectrum_snd {x : Tuple n} (hi : Injective x) (i j : Fin n) :
    ((f.D i).D j).val x =
      fderiv ℝ (fderiv ℝ (desc f.val)) (P n x) (Pi.single j 1) (Pi.single i 1) := by
  have h : desc (f.D i).val =ᶠ[𝓝 (P n x)]
      fun y => fderiv ℝ (desc f.val) y (Pi.single i 1) := by
    obtain ⟨s,he,hc,hr⟩ := local_section hi
    have hs : Injective (s (P n x)) := by rwa [show s (P n x) = x from he]
    filter_upwards [hr, hc.continuousAt (simple_open.mem_nhds hs)] with y hy hsy
    rw [← hy,desc_eq (f.D i).symm (mem_univ _)]
    exact f.spectrum hsy i
  have h₀ := desc_smooth isOpen_univ f.symm f.smooth.contDiffOn (mem_univ x) hi
  have h₁ := (h₀.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [(f.D i).spectrum hi j,h.fderiv_eq,fderiv_clm_apply h₁ (differentiableAt_const _)]
  simp

theorem injective_near (x : Tuple n) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Injective (fun i => x i + t * (i.val : ℝ)) := by
  unfold Injective
  simp only [eventually_all]
  intro i j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  by_cases hu : x i = x j
  · filter_upwards [self_mem_nhdsWithin] with t ht he
    rw [hu] at he
    have hij := mul_left_cancel₀ (show t ≠ 0 from ht) (add_left_cancel he)
    exact Fin.ext (by exact_mod_cast hij)
  · have hc : Continuous (fun t : ℝ => x i + t * (i.val : ℝ)) := by fun_prop
    have hd : Continuous (fun t : ℝ => x j + t * (j.val : ℝ)) := by fun_prop
    have hm : (0 : ℝ) ∈ {t : ℝ | x i + t * (i.val : ℝ) ≠ x j + t * (j.val : ℝ)} := by
      simpa using hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hc hd).mem_nhds hm)]
      with t ht he using (ht he).elim

@[ext] theorem ext {f g : Sym n} (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f; cases g
  congr
  exact funext h

theorem commute (i j : Fin n) : (f.D i).D j = (f.D j).D i := by
  apply ext
  intro x
  let r := fun t : ℝ => fun i : Fin n => x i + t * (i.val : ℝ)
  have ht : Tendsto r (𝓝[≠] 0) (𝓝 x) := by
    have hr : Continuous r := by unfold r; fun_prop
    have h₀ : r 0 = x := by ext; simp [r]
    exact h₀ ▸ (hr.continuousAt (x := 0)).continuousWithinAt.tendsto
  refine tendsto_nhds_unique_of_eventuallyEq (((f.D i).D j).smooth.continuous.continuousAt.tendsto.comp ht)
    (((f.D j).D i).smooth.continuous.continuousAt.tendsto.comp ht) ?_
  filter_upwards [injective_near x] with t ht'
  change ((f.D i).D j).val (r t) = ((f.D j).D i).val (r t)
  rw [f.spectrum_snd ht',f.spectrum_snd ht']
  exact (desc_smooth isOpen_univ f.symm f.smooth.contDiffOn (mem_univ _) ht').isSymmSndFDerivAt
    (by simp) _ _

end Sym
end HarnackFlows.Invariant
