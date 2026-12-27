import HarnackFlows.Intrinsic.MotionDevelopment
import HarnackFlows.Intrinsic.Integrability

/-!
# A compatible motion on the initial domain

Uniqueness for the linear system identifies local motions wherever
their initial immersions and orientations agree. We glue them on the
given open set and the full interval of the metric flow.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {b : Metric I M} {s t : ℝ} {x : M}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}

open Motion

namespace Shape

variable (a : Shape b) (c : Patch I M) {d : Immersion b s η} (n : d.Normal)


namespace Development

variable {a n} [BoundarylessManifold I M] {U : Set M}

def patch (c : Patch I M) (ho : IsOpen U) : Patch I M where
  U := c.U ∩ U
  open_U := c.open_U.inter ho
  e := c.e
  smooth := c.smooth
  basis y hy := c.basis y hy.1
  basis_eq y hy := c.basis_eq y hy.1
  commute y hy := c.commute y hy.1

theorem exists_near (hd : Module.finrank ℝ E = 3)
    (hs : s ∈ Ioo 0 b.T) (ho : IsOpen U) (hu : U ⊆ d.U)
    (ha : ∀ x ∈ U, n.A x = a.A s x) (hx : x ∈ U) :
    ∃ W, x ∈ W ∧ W ⊆ U ∧ Nonempty (a.Development n W) := by
  obtain ⟨c,hc⟩ := Patch.exists_at I hd x
  exact ⟨c.U ∩ U,⟨hc,hx⟩,inter_subset_right,
    ⟨a.developPatch (patch c ho) n hd hs
      (fun _ h => hu h.2) (fun y h => ha y h.2)⟩⟩

omit [BoundarylessManifold I M] [FiniteDimensional ℝ L] in
theorem glue (hd : Module.finrank ℝ E = 3) (hs : s ∈ Ioo 0 b.T)
    (ho : IsOpen U) (W : U → Set M) (D : ∀ y, a.Development n (W y))
    (hw : ∀ y : U, y.val ∈ W y) (hu : ∀ y, W y ⊆ U) :
    Nonempty (a.Development n U) := by
  classical
  let X := fun p : M × ℝ => if h : p.1 ∈ U then (D ⟨p.1,h⟩).pos p else 0
  let N := fun p : M × ℝ => if h : p.1 ∈ U then (D ⟨p.1,h⟩).normal p else 0
  have he (y : U) (x : M) (hx : x ∈ W y) (t : ℝ) (ht : t ∈ Ioo 0 b.T) :
      X (x,t) = (D y).pos (x,t) ∧ N (x,t) = (D y).normal (x,t) := by
    have hh := hu y hx
    dsimp only [X,N]
    rw [dite_eq_left hh,dite_eq_left hh]
    exact (D ⟨x,hh⟩).agree hd (D y) hs (hw _) hx ht
  have hp (y : U) (t : ℝ) (ht : t ∈ Ioo 0 b.T) :
      ∀ᶠ p in 𝓝 (y.val,t), X p = (D y).pos p ∧ N p = (D y).normal p := by
    filter_upwards [((D y).open_U.prod isOpen_Ioo).mem_nhds
      (show (y.val,t) ∈ W y ×ˢ Ioo 0 b.T from ⟨hw y,ht⟩)] with p h
    exact he y _ h.1 _ h.2
  have dx (y : U) (t : ℝ) (ht : t ∈ Ioo 0 b.T) :
      mvfderiv I (fun z => X (z,t)) y.val = (D y).dx y.val t := by
    apply Filter.EventuallyEq.mvfderiv_eq
    filter_upwards [(D y).open_U.mem_nhds (hw y)] with z hz using (he y _ hz _ ht).1
  have dn (y : U) (t : ℝ) (ht : t ∈ Ioo 0 b.T) :
      mvfderiv I (fun z => N (z,t)) y.val =
        mvfderiv I (fun z => (D y).normal (z,t)) y.val := by
    apply Filter.EventuallyEq.mvfderiv_eq
    filter_upwards [(D y).open_U.mem_nhds (hw y)] with z hz using (he y _ hz _ ht).2
  refine ⟨ho,X,N,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx t ht
    let y : U := ⟨x,hx⟩
    exact ((D y).smooth x (hw y) t ht).congr_of_eventuallyEq ((hp y t ht).mono fun _ h => h.1)
  · intro x hx t ht
    let y : U := ⟨x,hx⟩
    exact ((D y).regular x (hw y) t ht).congr_of_eventuallyEq ((hp y t ht).mono fun _ h => h.2)
  · intro x hx
    let y : U := ⟨x,hx⟩
    exact (he y x (hw y) s hs).1.trans ((D y).pos_start x (hw y))
  · intro x hx
    let y : U := ⟨x,hx⟩
    exact (he y x (hw y) s hs).2.trans ((D y).normal_start x (hw y))
  · intro x hx t ht v w
    let y : U := ⟨x,hx⟩
    rw [dx y t ht]
    exact (D y).metric x (hw y) t ht v w
  · intro x hx t ht
    let y : U := ⟨x,hx⟩
    rw [(he y x (hw y) t ht).2]
    exact (D y).unit x (hw y) t ht
  · intro x hx t ht v
    let y : U := ⟨x,hx⟩
    rw [(he y x (hw y) t ht).2, dx y t ht]
    exact (D y).ortho x (hw y) t ht v
  · intro x hx t ht v
    let y : U := ⟨x,hx⟩
    rw [dx y t ht,dn y t ht]
    exact (D y).weingarten x (hw y) t ht v
  · intro x hx t ht
    let y : U := ⟨x,hx⟩
    rw [(he y x (hw y) t ht).2]
    apply ((D y).velocity x (hw y) t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (he y x (hw y) r hr).1
  · intro x hx t ht
    let y : U := ⟨x,hx⟩
    rw [dx y t ht]
    apply ((D y).normal_dt x (hw y) t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (he y x (hw y) r hr).2
  · intro x hx t ht v
    let y : U := ⟨x,hx⟩
    rw [dx y t ht,(he y x (hw y) t ht).2]
    apply ((D y).tangent_dt x (hw y) t ht v).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using congrArg (fun A => A v) (dx y r hr)

theorem exists_on (hd : Module.finrank ℝ E = 3)
    (hs : s ∈ Ioo 0 b.T) (ho : IsOpen U) (hu : U ⊆ d.U)
    (ha : ∀ x ∈ U, n.A x = a.A s x) : Nonempty (a.Development n U) := by
  choose W hw hu' hd' using fun y : U => exists_near hd hs ho hu ha y.property
  exact glue hd hs ho W (fun y => (hd' y).some) hw hu'

end Development

theorem develop (hd : Module.finrank ℝ E = 3) [BoundarylessManifold I M]
    (hs : s ∈ Ioo 0 b.T) (hp : ∀ x ∈ d.U, n.Positive x) :
    Nonempty (a.Development n d.U) := by
  refine Development.exists_on hd hs d.open_U Subset.rfl ?_
  intro x hx
  rw [n.eq_O hd hs hx (hp x hx),a.eq_O hd hs]

theorem develop_near (hd : Module.finrank ℝ E = 3) [BoundarylessManifold I M]
    (hs : s ∈ Ioo 0 b.T) (hn : Negative (b.g s)) (d : Immersion b s η) (hx : x ∈ d.U) :
    ∃ (n : d.Normal) (U : Set M), x ∈ U ∧ U ⊆ d.U ∧ Nonempty (a.Development n U) := by
  obtain ⟨n,h⟩ := d.convex_normal hd hs hx hn
  obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp h
  have hw : U ⊆ d.U := fun _ h' => (hu h').1
  refine ⟨n,U,hx',hw,Development.exists_on hd hs ho hw ?_⟩
  intro y hy
  rw [n.eq_O hd hs (hw hy) (hu hy).2,a.eq_O hd hs]

end Shape

end HarnackFlows.CrossCurvature
