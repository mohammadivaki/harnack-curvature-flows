import HarnackFlows.Curvature.InvariantCommutation
import HarnackFlows.Curvature.InvariantForms

/-!
# Localizing a smooth symmetric function

The power sums of a spectrum in an open permutation-invariant set avoid
the closed image of its complement. Pulling back a bump supported away
from this image gives a symmetric cutoff. The resulting global function
agrees with the given function near the chosen spectrum.
-/

open Filter Function Set Metric Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ} {Γ : Set (Tuple n)} {f : Tuple n → ℝ}

/-- The cutoff is a function of the power sums, so it preserves symmetry. -/
theorem localize_symmetric (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) {x : Tuple n} (hx : x ∈ Γ) :
    ∃ g : Sym n, f =ᶠ[𝓝 x] g.val := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((admissible_open ho).mem_nhds ((admissible_iff hΓ x).mpr hx))
  let χ : ContDiffBump (P n x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g := fun y : Tuple n => χ (P n y) * f y
  have hp : ContDiff ℝ ∞ (P n) := contDiff_powerSumMap n
  have hz (y : Tuple n) (hy : y ∉ Γ) : ∀ᶠ z in 𝓝 y, χ (P n z) = 0 := by
    have hl : r < dist (P n y) (P n x) :=
      lt_of_not_ge fun h => hy ((admissible_iff hΓ y).mp (hsub (mem_closedBall.mpr h)))
    filter_upwards [(hp.continuous.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hl)] with z hz using χ.zero_of_le_dist hz.le
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Γ
    · exact (χ.contDiff.comp hp).contDiffAt.mul (hf.contDiffAt (ho.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz y hy] with z h
      simp only [g,h,zero_mul]
  have hsym : SymmetricOn univ g := by
    intro y _ σ
    unfold g
    rw [show P n (y ∘ σ) = P n y from powerSumMap_perm n y σ]
    by_cases hy : y ∈ Γ
    · rw [hs y hy σ]
    · rw [(hz y hy).self_of_nhds, zero_mul, zero_mul]
  refine ⟨⟨g,hg,hsym⟩,?_⟩
  filter_upwards [χ.eventuallyEq_one.comp_tendsto
    (hp.continuous.continuousAt (x := x)).tendsto] with y hy
  change χ (P n y) = 1 at hy
  change f y = χ (P n y) * f y
  rw [hy,one_mul]

/-- A smooth extension on each bounded ball suffices for the representation
in (2.5) on an arbitrary open symmetric set. -/
theorem of_compact_extension
    (hc : ∀ (g : Sym n) (R : ℝ), 0 < R →
      ∃ ρ : Tuple n → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ x : Tuple n, ‖x‖ ≤ R → ρ (P n x) = g.val x)
    (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ F : OperatorCurvatureFn n Γ, F.m = n ∧ EqOn F.Φ f Γ := by
  refine of_local_repeated ho hs hf ?_
  intro x hx _
  obtain ⟨g,hg⟩ := localize_symmetric ho hΓ hs hf hx
  obtain ⟨ρ,hρ,he⟩ := hc g (‖x‖+1) (by positivity)
  refine ⟨univ,univ_mem,ρ,hρ.contDiffOn,?_⟩
  have hr : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  filter_upwards [hg, continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with y hy hny
  exact hy.trans (he y hny.le).symm

end HarnackFlows.Invariant
