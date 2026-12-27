import HarnackFlows.Geometry.FlowCalculus
import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# The unit quadric of a nondegenerate symmetric form

The two polar targets in Theorem 1.9 are the level B(z,z) = 1 for the
Euclidean and the Lorentzian form. The other level is also useful for
the inverse Gauss map in Theorem 4.3. We construct the regular level,
its tangent space and the restriction of B.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-- The flat ambient scalar product in §4. -/
structure FlatForm (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] where
  B : A →L[ℝ] A →L[ℝ] ℝ
  symm : ∀ v w, B v w = B w v
  nondeg : ∀ v, (∀ w, B v w = 0) → v = 0

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

namespace FlatForm

variable (b : FlatForm A)

def bilinear : A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  { toFun := fun u => (b.B u).toLinearMap
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro c x; ext z; simp }

omit [FiniteDimensional ℝ A] in
theorem deriv_pair {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {p : M} {f g : M → A}
    (hf : MDifferentiableAt I 𝓘(ℝ,A) f p) (hg : MDifferentiableAt I 𝓘(ℝ,A) g p)
    (v : TangentSpace I p) :
    mvfderiv I (fun q => b.B (f q) (g q)) p v =
      b.B (mvfderiv I f p v) (g p) + b.B (f p) (mvfderiv I g p v) := by
  have hd : MDifferentiableAt I 𝓘(ℝ,A →L[ℝ] ℝ) (b.B ∘ f) p :=
    (mdifferentiableAt_iff_differentiableAt.mpr b.B.differentiableAt).comp p hf
  exact (mvfderiv_clm_apply hd hg v).trans (by rw [b.B.mvfderiv_comp_apply hf v]; rfl)

omit [FiniteDimensional ℝ A] in
theorem level_smooth :
    ContMDiff 𝓘(ℝ,A) 𝓘(ℝ) ∞ (fun z => b.B z z) :=
  (b.B.contDiff.clm_apply contDiff_id).contMDiff

omit [FiniteDimensional ℝ A] in
theorem deriv_level (z v : A) :
    mvfderiv 𝓘(ℝ,A) (fun u => b.B u u) z v = 2 * b.B v z := by
  have hd := b.deriv_pair (I := 𝓘(ℝ,A)) (p := z)
    mdifferentiableAt_id mdifferentiableAt_id v
  have hi : mvfderiv 𝓘(ℝ,A) id z v = v := by
    change mfderiv 𝓘(ℝ,A) 𝓘(ℝ,A) id z (show TangentSpace 𝓘(ℝ,A) z from v) = _
    erw [mfderiv_id]
    rfl
  rw [hi, id_eq, b.symm z, ← two_mul] at hd
  exact hd

omit [FiniteDimensional ℝ A] in
theorem regular {τ : ℝ} (hτ : τ ^ 2 = 1) :
    IsRegularValue 𝓘(ℝ,A) 𝓘(ℝ) (fun z => b.B z z) τ := by
  refine isRegularValue_iff.mpr fun z hz => ?_
  intro r
  change ℝ at r
  refine ⟨(r / 2 * τ) • z, ?_⟩
  change mvfderiv 𝓘(ℝ,A) (fun u => b.B u u) z ((r / 2 * τ) • z) = r
  rw [b.deriv_level, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hz]
  linear_combination r * hτ

omit [FiniteDimensional ℝ A] in
/-- The restriction to the orthogonal complement of a unit vector is nondegenerate. -/
theorem perp_nondeg {τ : ℝ} (hτ : τ ^ 2 = 1) {z u : A}
    (hz : b.B z z = τ) (hu : b.B u z = 0) (h : ∀ v, b.B v z = 0 → b.B u v = 0) :
    u = 0 := by
  apply b.nondeg
  intro v
  have hp : b.B (v - (τ * b.B v z) • z) z = 0 := by
    simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hz]
    linear_combination -b.B v z * hτ
  simpa only [map_sub, map_smul, hu, smul_zero, sub_zero] using h _ hp

end FlatForm

variable
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- A smooth parametrization of the entire quadric. -/
structure Quadric (b : FlatForm A) (τ : ℝ) (g : ContMDiffNondegenerateMetric (I := IN) (M := N)) where
  sign : τ ^ 2 = 1
  ι : N → A
  embedding : Manifold.IsSmoothEmbedding IN 𝓘(ℝ,A) ∞ ι
  unit : ∀ z, b.B (ι z) (ι z) = τ
  onto : ∀ z, b.B z z = τ → ∃ x, ι x = z
  tangent : ∀ z v, (∃ w, mvfderiv IN ι z w = v) ↔ b.B v (ι z) = 0
  isometry : ∀ z v w, b.B (mvfderiv IN ι z v) (mvfderiv IN ι z w) = g z v w

namespace FlatForm

variable (b : FlatForm A) {τ : ℝ}

omit [T2Space N] in
/-- The metric induced on a regular level. -/
def induced (hτ : τ ^ 2 = 1) (ι : N → A)
    (he : Manifold.IsSmoothEmbedding IN 𝓘(ℝ,A) ∞ ι)
    (hu : ∀ z, b.B (ι z) (ι z) = τ)
    (ht : ∀ z v, (∃ w, mvfderiv IN ι z w = v) ↔ b.B v (ι z) = 0) :
    ContMDiffNondegenerateMetric (I := IN) (M := N) where
  toContMDiffSection := ⟨fun z => (ContinuousLinearMap.precomp ℝ (mvfderiv IN ι z)).comp
    (b.B.comp (mvfderiv IN ι z)), by
      intro z
      refine contMDiffAt_bilinearField_of_apply₂ ?_
      intro V W hV hW
      have hh {X : ∀ y : N, TangentSpace IN y} (hX : CMDiffAt ∞ (T% X) z) :
          ContMDiffAt IN 𝓘(ℝ,A) ∞ (fun y => mvfderiv IN ι y (X y)) z :=
        ((he.contMDiff z).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' EN z (X z))
          (m := ∞) (by simp)).comp z hX
      exact (b.B.contDiff.contMDiff.contMDiffAt.comp z (hh hV)).clm_apply (hh hW)⟩
  symm z := ⟨fun _ _ => b.symm _ _⟩
  nondegenerate z := by
    have nd (u : TangentSpace IN z)
        (h : ∀ w, b.B (mvfderiv IN ι z u) (mvfderiv IN ι z w) = 0) : u = 0 := by
      have hi : Injective (mvfderiv IN ι z) :=
        he.isImmersion.mfderiv_injective (by simp) z
      apply hi
      rw [map_zero]
      refine b.perp_nondeg hτ (hu z) ((ht z _).mp ⟨u, rfl⟩) ?_
      intro v hv
      obtain ⟨w, rfl⟩ := (ht z v).mpr hv
      exact h w
    constructor
    · exact nd
    · intro u h
      exact nd u (fun w => (b.symm _ _).trans (h w))

/-- The ambient space used for the polar is obtained as a regular level.
Here n is the dimension of this ambient space. -/
theorem exists_quadric (hτ : τ ^ 2 = 1) {n : ℕ}
    (hn : Module.finrank ℝ A = n + 1) :
    ∃ (_ : ChartedSpace (Fin n → ℝ) {z : A // b.B z z = τ})
      (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {z : A // b.B z z = τ})
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := {z : A // b.B z z = τ})),
      Nonempty (Quadric b τ g) := by
  let f := fun z : A => b.B z z
  have hf : ∀ z, f z = τ → ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ) ∞ f z := fun z _ => b.level_smooth z
  have hd : Module.finrank ℝ A - Module.finrank ℝ ℝ = n := by simp [hn]
  have hreg := b.regular hτ
  let := regularLevelChartedSpace (fun x hx => (hf x hx).of_le (by simp : 1 ≤ ∞)) hreg hd
  let := isManifold_regularLevel (by simp) hf hreg hd
  have he := isSmoothEmbedding_coe_regularLevel (by simp) hf hreg hd
  have ht (z : {a : A // f a = τ}) (v : A) :
      (∃ w, mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : {a : A // f a = τ} → A) z w = v) ↔
        b.B v z.val = 0 := by
    have hr := range_mfderiv_coe_regularLevel (fun x hx => (hf x hx).of_le
      (by simp : 1 ≤ ∞)) hreg hd z
    change v ∈ LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,A) Subtype.val z).toLinearMap ↔ _
    rw [hr]
    change mvfderiv 𝓘(ℝ,A) (fun u => b.B u u) z.val v = 0 ↔ _
    rw [b.deriv_level]
    simp
  have hu : ∀ z : {a : A // f a = τ}, b.B z.val z.val = τ := fun z => z.property
  exact ⟨inferInstance, inferInstance, b.induced hτ _ he hu ht,
    ⟨⟨hτ, Subtype.val, he, hu, fun z hz => ⟨⟨z, hz⟩, rfl⟩, ht, fun _ _ _ => rfl⟩⟩⟩

end FlatForm
end HarnackFlows

