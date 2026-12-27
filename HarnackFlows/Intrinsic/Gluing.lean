import HarnackFlows.Intrinsic.Variation
import HarnackFlows.Intrinsic.Scalar

/-!
# From local isometries to the intrinsic shape operator

At each time we identify the local operators with a single endomorphism
determined by the metric variation. Equality on a neighborhood suffices
for Codazzi. No compatibility between the isometric immersions at
different times is required.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

variable [T2Space M] {b : Metric I M} {η : Minkowski L}
  {t : ℝ} {y : M}

/-- A smooth metric up to the initial time restricts to the interior. -/
def RegularMetric.interior {g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : ℝ} (h : RegularMetric g T) : Metric I M where
  T := T
  g := g
  pos t ht := h.positive t (Ioo_subset_Ico_self ht)
  smooth X Y hX hY x t ht :=
    (h.smooth X Y hX hY).contMDiffAt
      (mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (x,t) ∈ (univ : Set M) ×ˢ Ioo 0 T from ⟨mem_univ _,ht⟩))
          (prod_mono (Subset.refl _) Ioo_subset_Ico_self))

namespace Metric

/-- Select the positive determinant solution of the variation equation.
Only values at interior times enter the argument. -/
def operator (b : Metric I M) (t : ℝ) (y : M) : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
  Classical.epsilon fun A => b.VariesBy t y A ∧ 0 < LinearMap.det A

omit [T2Space M] in
lemma operator_eq (hd : Module.finrank ℝ E = 3)
    {A : TangentSpace I y →ₗ[ℝ] TangentSpace I y}
    (hv : b.VariesBy t y A) (hp : 0 < LinearMap.det A) : b.operator t y = A := by
  have hh : b.VariesBy t y (b.operator t y) ∧ 0 < LinearMap.det (b.operator t y) :=
    Classical.epsilon_spec (p := fun B => b.VariesBy t y B ∧ 0 < LinearMap.det B)
      ⟨A,hv,hp⟩
  exact unique_operator hd hh.1 hv hh.2 hp

theorem local_operator (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (hi : LocallyEmbeddable b η)
    (ht : t ∈ Ioo 0 b.T) (y : M) :
    ∃ (d : Immersion b t η) (n : d.Normal),
      ∀ᶠ z in 𝓝 y, z ∈ d.U ∧ n.Positive z ∧ n.A z = b.operator t z := by
  obtain ⟨d,hy⟩ := hi t ht y
  obtain ⟨n,h⟩ := d.convex_normal hd ht hy (hf.negative t ht)
  refine ⟨d,n,h.mono ?_⟩
  rintro z ⟨hz,hp⟩
  exact ⟨hz,hp,(operator_eq hd (n.variation hd ht hz hf hp) (n.det_pos hd ht hz hp)).symm⟩

lemma local_codazzi {d : Immersion b t η} (n : d.Normal) (hd : Module.finrank ℝ E = 3)
    (hy : y ∈ d.U) {B : ∀ z : M, Module.End ℝ (TangentSpace I z)}
    (h : ∀ᶠ z in 𝓝 y, n.A z = B z)
    {X Y : ∀ z : M, TangentSpace I z} (hX : MDiffAt (T% X) y)
    (hY : MDiffAt (T% Y) y) :
    (b.g t).leviCivitaConnection (fun z => B z (Y z)) y (X y) -
      (b.g t).leviCivitaConnection (fun z => B z (X z)) y (Y y) = B y (mlieBracket I X Y y) := by
  have he := h.self_of_nhds
  have hc {W : ∀ z : M, TangentSpace I z} (hW : MDiffAt (T% W) y) :
      (b.g t).leviCivitaConnection (fun z => n.A z (W z)) y =
        (b.g t).leviCivitaConnection (fun z => B z (W z)) y := by
    have hh : (fun z => n.A z (W z)) =ᶠ[𝓝 y] fun z => B z (W z) :=
      h.mono fun z hz => DFunLike.congr_fun hz (W z)
    have hm := n.A_md hy hW
    exact (b.g t).leviCivitaConnection.isCovariantDerivativeOn.congr_of_eventuallyEq hm
      (hm.congr_of_eventuallyEq (hh.symm.mono fun z hz =>
        congrArg (fun v : TangentSpace I z => TotalSpace.mk' E z v) hz)) Filter.univ_mem hh
  rw [← hc hY, ← hc hX, ← he]
  exact n.codazzi hd hy hX hY

/-- The identities of a convex spacelike slice hold for the operator
obtained directly from the intrinsic metric. -/
def shape (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (hi : LocallyEmbeddable b η) : Shape b where
  A := b.operator
  positive t ht y := by
    obtain ⟨d,n,h⟩ := local_operator hd hf hi ht y
    obtain ⟨_,hp,he⟩ := h.self_of_nhds
    rw [← he]
    exact hp
  det_pos t ht y := by
    obtain ⟨d,n,h⟩ := local_operator hd hf hi ht y
    obtain ⟨hy,hp,he⟩ := h.self_of_nhds
    rw [← he]
    exact n.det_pos hd ht hy hp
  adjoint t ht y := by
    obtain ⟨d,n,h⟩ := local_operator hd hf hi ht y
    obtain ⟨hy,_,he⟩ := h.self_of_nhds
    rw [← he]
    exact n.adjoint hy
  variation t ht y := by
    obtain ⟨d,n,h⟩ := local_operator hd hf hi ht y
    obtain ⟨hy,hp,he⟩ := h.self_of_nhds
    rw [← he]
    exact n.variation hd ht hy hf hp
  gauss t ht y := by
    obtain ⟨d,n,h⟩ := local_operator hd hf hi ht y
    obtain ⟨hy,_,he⟩ := h.self_of_nhds
    rw [← he]
    exact n.gauss hd hy
  codazzi t ht y X Y hX hY := by
    obtain ⟨d,n,h⟩ := local_operator hd hf hi ht y
    have hy := h.self_of_nhds.1
    exact local_codazzi n hd hy (B := b.operator t) (h.mono fun _ hz => hz.2.2) hX hY

end Metric

end HarnackFlows.CrossCurvature
