import HarnackFlows.Geometry.GlobalSupport
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Analysis.Normed.Module.ContinuousInverse

/-!
# Regularity of the unit normal

An immersion of class C^(k+1) has a Gauss map of class C^k. In a local
frame we solve the orthogonality equations with one linear normalization
and then impose the unit length condition, with the appropriate causal sign.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)

omit [IsManifold I 2 M] [T2Space M] in
theorem orthogonal_zero {x : M} {u : A}
    (hu : b.B u (D.X x) = 0) (hz : b.B u (D.Z x) = 0)
    (ht : ∀ v, b.B u (mvfderiv I D.X x v) = 0) : u = 0 := by
  by_contra hn
  have hb : b.B u ≠ 0 := fun h => hn (b.nondeg u (by simp [h]))
  have hcrit : mvfderiv I (b.B u ∘ D.X) x = 0 := by
    ext v
    rw [(b.B u).mvfderiv_comp_apply (D.hX.mdifferentiable (by simp) x), ht]
    rfl
  obtain ⟨a, ha, he⟩ := D.critical_normal _ hb hu hcrit
  have hτ : D.τ ≠ 0 := fun he => by simpa [he] using D.hτ
  rw [he] at hz
  change a * b.B (D.Z x) (D.Z x) = 0 at hz
  rw [D.unit] at hz
  exact mul_ne_zero ha hτ hz

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ A] [IsManifold I 2 M] in
theorem normalize_aux {p : M} {k : ℕ∞ω} (N : M → A) (hn : ContMDiffAt I 𝓘(ℝ,A) k N p)
    (he : ∀ᶠ y in 𝓝 p, D.Z y = b.B (D.Z p) (D.Z y) • N y) :
    ContMDiffAt I 𝓘(ℝ,A) k D.Z p := by
  let c (y : M) := b.B (D.Z p) (D.Z y)
  let d (y : M) := b.B (N y) (N y)
  have hc : Continuous c := (b.B _).continuous.comp D.hZ.continuous
  have hd : ContMDiffAt I 𝓘(ℝ) k d p :=
    (b.B.contDiff.contMDiff.contMDiffAt.comp p hn).clm_apply hn
  have ht : D.τ ≠ 0 := fun hh => by simpa [hh] using D.hτ
  have hs : ∀ᶠ y in 𝓝 p, D.τ = (c y)^2 * d y := by
    filter_upwards [he] with y hy
    have hu := D.unit y
    rw [hy] at hu
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hu
    dsimp [c, d]
    rw [← hu]
    ring
  have hdp : d p ≠ 0 := by
    intro hz
    exact ht ((hs.self_of_nhds).trans (by rw [hz,mul_zero]))
  have hp : ∀ᶠ y in 𝓝 p, 0 < D.τ * c y :=
    (continuous_const.mul hc).continuousAt.eventually (lt_mem_nhds
      (show 0 < D.τ * c p by dsimp [c]; rw [D.unit, ← sq, D.hτ]; norm_num))
  have hsqrt : ContDiffAt ℝ k Real.sqrt (D.τ / d p) :=
    contDiffAt_id.sqrt (div_ne_zero ht hdp)
  have hr : ContMDiffAt I 𝓘(ℝ) k (fun y => Real.sqrt (D.τ / d y)) p :=
    hsqrt.contMDiffAt.comp p (contMDiffAt_const.div₀ hd hdp)
  refine ((contMDiffAt_const (c := D.τ) |>.mul hr).smul hn).congr_of_eventuallyEq ?_
  filter_upwards [he, hs, hp, hd.continuousAt.eventually_ne hdp] with y hy hcy hpy hdy
  have hb : D.τ / d y = (D.τ * c y) ^ 2 := by rw [mul_pow, D.hτ, one_mul, div_eq_iff hdy]; exact hcy
  change D.Z y = (D.τ * Real.sqrt (D.τ / d y)) • N y
  rw [hb, Real.sqrt_sq hpy.le, ← mul_assoc, ← sq, D.hτ, one_mul]
  exact hy


set_option maxHeartbeats 850000 in
omit [IsManifold I 2 M] in
/-- Recovery of the C^k unit normal from the C^(k+1) position. -/
theorem normal_regularity {k : ℕ∞ω} [ENat.LEInfty k] [IsManifold I (k+1) M]
    (hk : 1 ≤ k) (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X) : ContMDiff I 𝓘(ℝ,A) k D.Z := by
  intro p
  have : IsManifold I k M := .of_le (n := k+1) (le_self_add)
  have : IsManifold I 1 M := .of_le hk
  let hfd : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let e := Module.finBasis ℝ (TangentSpace I p)
  let J := Fin (Module.finrank ℝ (TangentSpace I p))
  have : ContMDiffVectorBundle k E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  choose U hU hUp using fun i : J => exists_contMDiff_section_eq I E k (e i)
  let Y (i : J) (y : M) := mvfderiv I D.X y (U i y)
  have hY (i : J) : ContMDiffAt I 𝓘(ℝ,A) k (Y i) p :=
    ((hx p).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' E p (U i p))
      (m := k) le_rfl).comp p (hU i p)
  let F := ℝ × ℝ × (J → ℝ)
  let L : M → A →L[ℝ] F := fun y => (b.B (D.Z p)).prod
    ((b.B (D.X y)).prod (ContinuousLinearMap.pi fun i => b.B (Y i y)))
  have hL : ContMDiffAt I 𝓘(ℝ,A →L[ℝ] F) k L p := by
    refine contMDiffAt_clm_apply.mpr fun v => ?_
    have hX' : ContMDiffAt I 𝓘(ℝ,A) k D.X p := (hx p).of_le le_self_add
    have Bc {W : M → A} (hW : ContMDiffAt I 𝓘(ℝ,A) k W p) :
        ContMDiffAt I 𝓘(ℝ) k (fun y => b.B (W y) v) p :=
      (b.B.contDiff.contMDiff.contMDiffAt.comp p hW).clm_apply contMDiffAt_const
    refine ContMDiffAt.prodMk_space (contMDiffAt_const (c := b.B (D.Z p) v))
      ((Bc hX').prodMk_space ?_)
    exact contMDiffAt_pi_module_iff.mpr fun i => Bc (hY i)
  have hi : Injective (L p) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro u hu
    have hG : (b.B u).toLinearMap.comp (mvfderiv I D.X p).toLinearMap = 0 := by
      apply e.ext
      intro i
      change b.B u (mvfderiv I D.X p (e i)) = 0
      rw [← hUp i, b.symm]
      exact congrFun (congrArg (fun w : F => w.2.2) hu) i
    exact D.orthogonal_zero (x := p) (u := u)
      ((b.symm _ _).trans (congrArg (fun w : F => w.2.1) hu))
      ((b.symm _ _).trans (congrArg Prod.fst hu))
      (fun v => DFunLike.congr_fun hG v)
  obtain ⟨R,hR,hr⟩ := hL.exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain hi)
  let a : F := (1,0,0)
  refine D.normalize_aux _ (hR.clm_apply (contMDiffAt_const (c := a))) ?_
  filter_upwards [hr] with y hy
  have hu : L y (D.Z y) = b.B (D.Z p) (D.Z y) • a := by
    refine Prod.ext (by change _ = _ * (1 : ℝ); exact (mul_one _).symm) (Prod.ext ?_ ?_)
    · change b.B (D.X y) (D.Z y) = _ * (0 : ℝ)
      rw [b.symm, D.orthogonal, mul_zero]
    · ext i
      change b.B (Y i y) (D.Z y) = _ * (0 : ℝ)
      rw [b.symm, D.normal, mul_zero]
  have he := hy (D.Z y)
  rw [hu, map_smul] at he
  exact he.symm

end ConvexSlice
end HarnackFlows
