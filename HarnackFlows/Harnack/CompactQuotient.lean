import HarnackFlows.Harnack.Quotient
import HarnackFlows.Harnack.OpenTime

/-!
# Compact quotients in Theorem 1.1 and §6

The images of the interiors of compact neighborhoods form an open cover
of the quotient. A finite subcover determines a compact set meeting each
orbit. No choice of a smooth section of the quotient map is needed.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

/-- An open surjection onto a compact space maps some compact subset onto it. -/
theorem compact_representatives {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [LocallyCompactSpace M] [CompactSpace Q] {pr : M → Q}
    (ho : IsOpenMap pr) (hs : Surjective pr) :
    ∃ K : Set M, IsCompact K ∧ ∀ z, ∃ y ∈ K, pr y = pr z := by
  choose D hD hd using fun y : M => exists_compact_mem_nhds y
  let U := fun y => pr '' interior (D y)
  have hc : univ ⊆ ⋃ y : M, U y := by
    intro q _
    obtain ⟨y, rfl⟩ := hs q
    exact mem_iUnion.mpr ⟨y, y, mem_interior_iff_mem_nhds.mpr (hd y), rfl⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => ho _ isOpen_interior) hc
  refine ⟨⋃ y ∈ S, D y, S.finite_toSet.isCompact_biUnion (fun y _ => hD y), fun z => ?_⟩
  obtain ⟨v, hv⟩ := mem_iUnion.mp (hS (mem_univ (pr z)))
  obtain ⟨h, y, hy, he⟩ := mem_iUnion.mp hv
  exact ⟨y, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨h, interior_subset hy⟩⟩, he⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)}
  {x : NormalStaticFlow I M gN}

  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B}

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] in
/-- The compact representatives needed for the noncompact cases of Theorem 1.1. -/
theorem InteriorFamily.representatives_of_quotient {Q : Type*} [TopologicalSpace Q]
    [CompactSpace Q] {ρ : M → Q} {X : InteriorFamily I M gN}
    (ho : IsOpenMap ρ) (hs : Surjective ρ)
    (horbit : ∀ y z : M, ρ y = ρ z → ∃ A : M ≃ₘ^∞⟮I, I⟯ M, A y = z ∧ X.PreservesFlowData A) :
    ∃ K : Set M, X.CompactRepresentatives K := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hr⟩ := compact_representatives ho hs
  refine ⟨K, hK, fun z => ?_⟩
  obtain ⟨y, hy, he⟩ := hr z
  exact ⟨y, hy, horbit y z he⟩

namespace CrossCurvature

omit [T2Space M] [BoundarylessManifold I M] [T2Space N] [FiniteDimensional ℝ EB]
  [T2Space B] [IsManifold IB ∞ B] in
/-- For a cover of a compact base one only needs the symmetries of the data. -/
theorem DeckProjection.coverData [CompactSpace B] (p : DeckProjection Γ IB pr)
    (hp : ∀ A ∈ Γ, x.PreservesFlowData A)
    (he : ∀ A ∈ Γ, ∀ t ∉ Ioo 0 x.T, ∀ y,
      mfderiv I I A y (x.labelField t y) = x.labelField t (A y)) :
    ∃ K : Set M, CoverData x Γ K := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hr⟩ := compact_representatives p.smooth.isOpenMap p.onto
  refine ⟨K, hK, fun z => ?_, hp, he⟩
  obtain ⟨y, hy, hyz⟩ := hr z
  obtain ⟨A, ha, heq, _⟩ := p.orbit y z hyz
  exact ⟨y, hy, A, ha, heq⟩

/-- The intrinsic estimate on a compact base. The frame is chosen pointwise.
Its determinant formula defines the scalar at every point of the base. -/
theorem eq_6_1_compact_quotient [CompactSpace B] (x : NormalStaticFlow I M gN)
    (hn : Module.finrank ℝ E = 3) (hflat : IsFlatMetric gN) (hσ : x.σ = -1)
    (hspeed : ∀ y : M, ∀ t ∈ Ioo 0 x.T, x.f y t = gaussCurvature x y t)
    (p : DeckProjection Γ IB pr)
    (hp : ∀ A ∈ Γ, x.PreservesFlowData A)
    (he : ∀ A ∈ Γ, ∀ t ∉ Ioo 0 x.T, ∀ y,
      mfderiv I I A y (x.labelField t y) = x.labelField t (A y))
    (hdeck : ∀ A ∈ Γ, pr ∘ A = pr)
    (b : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B))
    (hb : RegularMetric b x.T) (hc : IsCrossCurvatureFlow b x.T)
    (hu : XCFUniqueness (b 0) x.T)
    (h₀ : ∀ (z : M) (v w : TangentSpace I z),
      b 0 (pr z) (mfderiv I IB pr z v) (mfderiv I IB pr z w) =
        gN (x.x (z,0)) (x.dx (z,0) v) (x.dx (z,0) w)) :
    ∃ e : ∀ y : B, ∀ t ∈ Ioo 0 x.T, Module.Basis (Fin 3) ℝ (TangentSpace IB y),
      let v := fun y : B => fun s : ℝ =>
        if hs : s ∈ Ioo 0 x.T then Real.sqrt (einstein (b s) (e y s hs)).det else 0
      ∀ y : B, ∀ t, ∀ ht : t ∈ Ioo 0 x.T,
        IsOrthonormal (b t) (e y t ht) ∧
        0 ≤ deriv (v y) t - 1 / v y t * contract (einstein (b t) (e y t ht))
            (fun i => mvfderiv IB (fun q => v q t) y (e y t ht i)) +
          3 / (4 * t) * v y t := by
  obtain ⟨K, d⟩ := p.coverData hp he
  let L := coverLabels (ofDetSpeed x hn hflat hspeed) d
  refine ⟨fun y t ht => L.quotientBasis p y ht, fun y t ht => ?_⟩
  exact eq_6_1_detSpeed_on_base x hn hflat hσ hspeed d p hdeck b hb hc hu h₀ y ht

end CrossCurvature
end HarnackFlows
