import HarnackFlows.Intrinsic.UniqueStandard

/-!
# The quotient estimate for a spacelike realization

Suppose a standard motion on the cover induces the lift of the base
metric at each time. A Gauss curvature flow in fixed normal coordinates
with the same initial immersion and normal induces the same metric
after the change of labels. We deduce uniqueness among these realizations
and (6.1) on the quotient.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {x y : NormalStaticFlow I M b.metric}

local notation "J" => I.prod 𝓘(ℝ)

variable {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {w w' : SpacelikeFamily I M b.metric}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}
  {a c : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B)}

/-- The time-dependent metric pulled up from the base is the first
fundamental form of the standard motion. -/
def Projects (w : SpacelikeFamily I M b.metric) (pr : M → B)
    (a : ℝ → ContMDiffNondegenerateMetric (I := IB) (M := B)) : Prop :=
  ∀ s, ∀ hs : s ∈ Ioo 0 w.T, ∀ (z : M) (u v : TangentSpace I z),
    a s (pr z) (mfderiv I IB pr z u) (mfderiv I IB pr z v) = w.gMetric s hs z u v

namespace StandardCover

variable (hw : StandardCover w Γ)
include hw

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- Two motions from the same data induce the same projection isometry. -/
theorem projected (gx : Gauss x) (dx : CoverData x Γ D)
    (h₀ : ∀ z, x.x (z,0) = w.x (z,0)) (hν : ∀ z, (x.ν (z,0) : A) = (w.ν (z,0) : A))
    (p : DeckProjection Γ IB pr) (ha : Projects w pr a)
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hx : t ∈ Ioo 0 x.T) (ht : t ∈ Ioo 0 w.T) :
    ((gx.labels dx).induced g₀ t).IsLocalIsometry (a t) pr := by
  have hs := (gx.labels dx).smoothInterior (dx.smooth (fl := gx.data))
  refine ⟨p.smooth.contMDiff, p.smooth.isInvertible_mfderiv (by simp), fun z u v => ?_⟩
  exact (ha t ht z u v).trans
    ((hw.metric_identification gx dx h₀ hν hx ht u v).symm.trans
      ((gx.labels dx).induced_realizes g₀ hs t hx z u v).symm)

theorem eq_6_1_on_base (gx : Gauss x) (dx : CoverData x Γ D)
    (h₀ : ∀ z, x.x (z,0) = w.x (z,0)) (hν : ∀ z, (x.ν (z,0) : A) = (w.ν (z,0) : A))
    (p : DeckProjection Γ IB pr) (ha : Projects w pr a) (hT : x.T ≤ w.T)
    (y : B) (ht : t ∈ Ioo 0 x.T) :
    let L := gx.labels dx
    IsOrthonormal (a t) (L.quotientBasis p y ht) ∧
    0 ≤ deriv (L.quotientSpeed p a y) t -
        1 / L.quotientSpeed p a y t * contract (einstein (a t) (L.quotientBasis p y ht))
          (fun i => mvfderiv IB (fun q => L.quotientSpeed p a q t) y (L.quotientBasis p y ht i)) +
      3 / (4 * t) * L.quotientSpeed p a y t := by
  let g₀ := w.gMetric t ⟨ht.1,ht.2.trans_le hT⟩
  exact CoverData.eq_6_1_base (fl := gx.data) dx p a g₀
    (ofDetSpeed_isGaussFlow x gx.dim b.flat gx.sign gx.speed)
    (fun s hs => hw.projected gx dx h₀ hν p ha g₀ hs ⟨hs.1,hs.2.trans_le hT⟩) y ht

variable [CompactSpace B]

omit [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] in
/-- Compactness of the quotient suffices for global relabeling. -/
theorem exists_normal (hn : Module.finrank ℝ E = 3) (p : DeckProjection Γ IB pr) :
    ∃ (x : NormalStaticFlow I M b.metric) (D : Set M), Gauss x ∧ CoverData x Γ D ∧
      x.T = w.T ∧ (∀ z, x.x (z,0) = w.x (z,0)) ∧
        ∀ z, (x.ν (z,0) : A) = (w.ν (z,0) : A) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K,hK,hr⟩ := compact_representatives p.smooth.isOpenMap p.onto
  have hk : w.CompactRepresentatives K := by
    refine ⟨hK, fun z => ?_⟩
    obtain ⟨q,hq,he⟩ := hr z
    obtain ⟨P,hP,hz,_⟩ := p.orbit q z he
    exact ⟨q,hq,P,hz,hw.deck P hP⟩
  let : w.CompleteLabels := hk.completeLabels
  let x := w.asNormal 0 hw.velocity
  obtain ⟨D,hd⟩ := p.coverData (x := x)
    (fun P hp => (hw.deck P hp).asNormal 0 hw.velocity)
    (fun _ hp t _ z => hw.equivariant hp t z)
  refine ⟨x,D,hw.gauss hn,hd,rfl,?_,?_⟩
  · intro z
    exact congrArg (fun q => w.x (q,0)) (w.backLabels_initial 0 z)
  · intro z
    exact congrArg (fun q => (w.ν (q,0) : A)) (w.backLabels_initial 0 z)

omit [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] in
/-- Uniqueness of the immersion before the change of labels. -/
theorem unique (hw' : StandardCover w' Γ) (hn : Module.finrank ℝ E = 3)
    (p : DeckProjection Γ IB pr) (h₀ : ∀ z, w.x (z,0) = w'.x (z,0))
    (hν : ∀ z, (w.ν (z,0) : A) = (w'.ν (z,0) : A))
    (ht : t ∈ Ioo 0 w.T) (ht' : t ∈ Ioo 0 w'.T) :
    (fun z => w.x (z,t)) = fun z => w'.x (z,t) := by
  obtain ⟨x,D,gx,dx,hT,ha,hb⟩ := hw.exists_normal hn p
  have hx : t ∈ Ioo 0 x.T := hT.symm ▸ ht
  exact (hw.identification gx dx ha hb hx ht).symm.trans
    (hw'.identification gx dx (fun z => (ha z).trans (h₀ z))
      (fun z => (hb z).trans (hν z)) hx ht')

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- Uniqueness of the resulting metrics on the compact base. -/
theorem unique_metric (hw' : StandardCover w' Γ) (hn : Module.finrank ℝ E = 3)
    (p : DeckProjection Γ IB pr) (h₀ : ∀ z, w.x (z,0) = w'.x (z,0))
    (hν : ∀ z, (w.ν (z,0) : A) = (w'.ν (z,0) : A))
    (ha : Projects w pr a) (hc : Projects w' pr c)
    (ht : t ∈ Ioo 0 w.T) (ht' : t ∈ Ioo 0 w'.T) : a t = c t := by
  obtain ⟨x,D,gx,dx,hT,hx₀,hxν⟩ := hw.exists_normal hn p
  have hx : t ∈ Ioo 0 x.T := hT.symm ▸ ht
  ext y u v
  obtain ⟨z,rfl⟩ := p.onto y
  have ho := (p.smooth.isInvertible_mfderiv (by simp) z).surjective
  obtain ⟨u,rfl⟩ := ho u
  obtain ⟨v,rfl⟩ := ho v
  rw [ha t ht,hc t ht',← hw.metric_identification gx dx hx₀ hxν hx ht]
  exact hw'.metric_identification gx dx (fun z => (hx₀ z).trans (h₀ z))
    (fun z => (hxν z).trans (hν z)) hx ht' u v

/-- The estimate (6.1) on the quotient of a standard spacelike Gauss
curvature flow whose first fundamental form descends at every positive time. -/
theorem eq_6_1_compact (hn : Module.finrank ℝ E = 3)
    (p : DeckProjection Γ IB pr) (ha : Projects w pr a) :
    ∃ e : ∀ y : B, ∀ t ∈ Ioo 0 w.T, Module.Basis (Fin 3) ℝ (TangentSpace IB y),
      let v := fun y : B => fun s : ℝ =>
        if hs : s ∈ Ioo 0 w.T then Real.sqrt (einstein (a s) (e y s hs)).det else 0
      ∀ y : B, ∀ t, ∀ ht : t ∈ Ioo 0 w.T,
        IsOrthonormal (a t) (e y t ht) ∧
        0 ≤ deriv (v y) t - 1 / v y t * contract (einstein (a t) (e y t ht))
            (fun i => mvfderiv IB (fun q => v q t) y (e y t ht i)) +
          3 / (4 * t) * v y t := by
  obtain ⟨x,D,gx,dx,hT,hx₀,hxν⟩ := hw.exists_normal hn p
  rw [← hT]
  refine ⟨fun y t ht => (gx.labels dx).quotientBasis p y ht, fun y t ht => ?_⟩
  exact hw.eq_6_1_on_base gx dx hx₀ hxν p ha hT.le y ht

end StandardCover

end HarnackFlows.CrossCurvature.Uniqueness
