import HarnackFlows.Curvature.InvariantOrbit
import HarnackFlows.Curvature.InvariantLocal
import HarnackFlows.Curvature.InvariantTaylorHigher
import HarnackFlows.Curvature.WhitneyRadius
import HarnackFlows.Curvature.WhitneySeries
import HarnackFlows.Curvature.WhitneyWeights

/-!
# Smooth representation by power sums, equation (2.5)

On a ball of spectra we compare Taylor polynomials at two centers after
matching the coordinates by a permutation. The uniform orbit estimate
allows one to choose a sufficiently high polynomial degree for each
desired order of contact on the image of the power sums. A Whitney
extension on this compact image and a partition of unity yield (2.5)
on an open neighborhood, including spectra with repeated coordinates.
-/

open Filter Set Function Topology Metric
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

open Whitney

variable {n : ℕ}

namespace Sym

variable (f : Sym n)

def sample (j : ℕ) (a : Tuple n) := f.poly j (invFun (P n) a)

theorem sample_eq (j : ℕ) (x : Tuple n) :
    f.sample j (P n x) = f.poly j x := by
  obtain ⟨σ,hσ⟩ := (powerSum_eq_iff _ x).mp (invFun_eq (f := P n) ⟨x,rfl⟩)
  funext y
  unfold sample
  rw [hσ,poly_perm]

theorem norm_perm (x : Tuple n) (σ : Equiv.Perm (Fin n)) :
    ‖x ∘ σ‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (σ i)

def order (d k : ℕ) := d*(k+3)+k

variable {R : ℝ} (hr : 0 < R)
  {d : ℕ} {C : ℝ} (hd : 0 < d) (hc : 0 < C)
  (hC : ∀ x y : Tuple n, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ∃ σ : Equiv.Perm (Fin n), ‖x - y ∘ σ‖ ^ d ≤ C * ‖P n x - P n y‖)

include hd hr hc hC in
theorem compatible (k j : ℕ) (hj : k ≤ j) :
    ∀ᶠ i in atTop, CompatibleAt (P n '' closedBall 0 R)
      (f.sample (order d k)) (f.sample (order d j)) k (radius i) := by
  have H (l : ℕ) (hl : l ≤ k) :
      ∀ᶠ i in atTop, ∀ x y p : Tuple n, ‖x‖ ≤ R → ‖y‖ ≤ R →
        dist p (P n x) ≤ 4 * radius i → dist p (P n y) ≤ 4 * radius i →
        ‖iteratedFDeriv ℝ l (fun z => f.poly (order d k) x z - f.poly (order d j) y z) p‖
          ≤ radius i ^ (k+2) := by
    have hm : order d k ≤ order d j := by unfold order;gcongr
    have h₁ : d*(k+3)+l ≤ order d k := Nat.add_le_add_left hl _
    obtain ⟨B,hb,h⟩ := f.compare_higher R hr (d*(k+3)) l _ _ h₁ (h₁.trans hm)
    filter_upwards [radius_control hd hc k hb] with i hi
    intro x y p hx hy hpx hpy
    obtain ⟨σ,hσ⟩ := hC x y hx hy
    have ha : ‖P n x - P n y‖ ≤ 8*radius i := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_left (P n x) (P n y) p]
    obtain ⟨δ,hδ,hl',hxy,hp,hb'⟩ := hi _ (norm_nonneg _)
      (hσ.trans (mul_le_mul_of_nonneg_left ha hc.le))
    have he : P n (y ∘ σ) = P n y := (powerSum_eq_iff _ _).mpr ⟨σ,rfl⟩
    rw [dist_eq_norm] at hpx hpy
    have hu := h x (y ∘ σ) p δ hx ((norm_perm y σ).trans hy) hδ hl' hxy
      (hpx.trans hp) (he.symm ▸ hpy.trans hp)
    simp only [poly_perm] at hu
    exact hu.trans hb'
  have hl := (eventually_all_finite (finite_Iic k)).mpr H
  filter_upwards [hl] with i hi
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ p hpx hpy l hkl
  rw [sample_eq,sample_eq]
  exact hi l hkl x y p (by simpa using hx) (by simpa using hy) hpx hpy

include hr in
theorem compact_extension :
    ∃ ρ : Tuple n → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ x : Tuple n, ‖x‖ ≤ R → ρ (P n x) = f.val x := by
  obtain ⟨d,C,hd,hc,hC⟩ := orbit_bound (n := n) R
  let K := P n '' closedBall (0 : Tuple n) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image (contDiff_powerSumMap n).continuous
  let m : Models K (desc f.val) := {
    T := fun k => f.sample (order d k)
    smooth := fun _ _ _ => f.poly_var _ _
    exact_center := by
      rintro j _ ⟨x,_,rfl⟩
      rw [sample_eq,center,desc_eq f.symm (mem_univ x)]
    coherent := fun k => (f.compatible hr hd hc hC k k le_rfl).and
      (f.compatible hr hd hc hC k (k+1) (Nat.le_succ k)) }
  obtain ⟨ρ,hρ,he⟩ := Whitney.extend m (Whitney.weights K hK)
  refine ⟨ρ,hρ,fun x hx => ?_⟩
  exact (he (show P n x ∈ K from ⟨x,by simpa using hx,rfl⟩)).trans
    (desc_eq f.symm (mem_univ x))

end Sym

/-- Smooth symmetric functions of the eigenvalues have a smooth power
sum representation on an open neighborhood of the admissible image.
This proves the assertion preceding (2.5), also for repeated roots. -/
theorem power_sum_representation {Γ : Set (Tuple n)} {f : Tuple n → ℝ}
    (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ EqOn F.Φ f Γ :=
  of_compact_extension (fun g _ hr => g.compact_extension hr) ho hΓ hs hf

end HarnackFlows.Invariant
