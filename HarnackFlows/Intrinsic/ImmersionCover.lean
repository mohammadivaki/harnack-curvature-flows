import HarnackFlows.Intrinsic.DiscreteCover
import HarnackFlows.Intrinsic.MotionCover
import HarnackFlows.Intrinsic.Rigidity

/-!
# An immersion on a cover of a locally embeddable time slice

On each open patch take an isometric immersion with positive shape
operator. The transition between two choices is a locally constant
affine isometry by Gauss and Weingarten. On the cover determined by
these transitions the immersions and the positive normals agree.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {b : Metric I M} {s : ℝ} {η : Minkowski L}

variable [T2Space M]

theorem Rigid.locally_constant {d e : Immersion b s η} (n : d.Normal) (m : e.Normal)
    (hd : Module.finrank ℝ E = 3) (hs : s ∈ Ioo 0 b.T)
    {x : M} (hx : x ∈ d.U) (hy : x ∈ e.U)
    (hn : ∀ᶠ z in 𝓝 x, n.Positive z) (hm : ∀ᶠ z in 𝓝 x, m.Positive z) :
    ∀ᶠ z in 𝓝 x, transition n m hd z = transition n m hd x := by
  filter_upwards [d.open_U.mem_nhds hx, e.open_U.mem_nhds hy,
    rigid_near n m hd hs hx hy hn hm] with z hz hz' hv
  apply Rigid.ext
  intro v
  rw [transition_act n m hd hz hz', transition_act n m hd hx hy]
  exact congrArg₂ (· + ·) (congrFun hv.1 v) hv.2

structure ImmersionAtlas (b : Metric I M) (s : ℝ) (η : Minkowski L) where
  dim : Module.finrank ℝ E = 3
  time : s ∈ Ioo 0 b.T
  immersion : M → Immersion b s η
  normal : ∀ i, (immersion i).Normal
  patch : M → Set M
  center : ∀ i, i ∈ patch i
  isOpen : ∀ i, IsOpen (patch i)
  domain : ∀ i, patch i ⊆ (immersion i).U
  positive : ∀ i, ∀ z ∈ patch i, (normal i).Positive z

namespace ImmersionAtlas

theorem exists_at (hd : Module.finrank ℝ E = 3) (hs : s ∈ Ioo 0 b.T)
    (hf : Negative (b.g s)) (hi : ∀ y, ∃ d : Immersion b s η, y ∈ d.U) :
    Nonempty (ImmersionAtlas b s η) := by
  choose d h using hi
  choose n hn using fun y => (d y).convex_normal hd hs (h y) hf
  choose U hu ho hc using fun y => mem_nhds_iff.mp (hn y)
  exact ⟨hd,hs,d,n,U,hc,ho,fun i _ hz => (hu i hz).1,fun i _ hz => (hu i hz).2⟩

variable (a : ImmersionAtlas b s η)

def transitions : Transitions M (Rigid η) where
  patch := a.patch
  center := a.center
  open_patch := a.isOpen
  change := fun i j => Rigid.transition (a.normal i) (a.normal j) a.dim
  diag := fun i _ hx => Rigid.diagonal _ a.dim (a.domain i hx)
  cocycle := fun i j k _ hi hj hk =>
    Rigid.cocycle _ _ a.dim (a.domain i hi) (a.domain j hj) _ (a.domain k hk)
  constant := fun i j _ hi hj =>
    Rigid.locally_constant _ _ a.dim a.time (a.domain i hi) (a.domain j hj)
      (((a.isOpen i).eventually_mem hi).mono (a.positive i))
      (((a.isOpen j).eventually_mem hj).mono (a.positive j))

abbrev Cover := a.transitions.Space

def X (z : a.Cover) := Rigid.act z.label ((a.immersion z.proj).x z.proj)
def ν (z : a.Cover) := Rigid.lin z.label ((a.normal z.proj).ν z.proj)

theorem agree (z : a.Cover) :
    ∀ᶠ w in 𝓝 z, a.X w = Rigid.act z.label ((a.immersion z.proj).x w.proj) ∧
      a.ν w = Rigid.lin z.label ((a.normal z.proj).ν w.proj) := by
  filter_upwards [(a.transitions.open_region _ _).mem_nhds (a.transitions.mem_region z)]
    with w hw
  obtain ⟨x,hx,rfl⟩ := hw
  have hi := a.domain x (a.center x)
  have hj := a.domain z.proj hx
  exact ⟨congrArg (Rigid.act z.label) (Rigid.position (a.normal x) (a.normal z.proj) a.dim hi hj),
    congrArg (Rigid.lin z.label) (Rigid.normal (a.normal x) (a.normal z.proj) a.dim hi hj)⟩

/-- A global isometric immersion of the lift at time s. The construction
only uses local immersions of this single metric. -/
theorem realization (ha : 0 < b.T) :
    let p := a.transitions.projection I
    ∃ d : Immersion (p.lift b ha) s η, ∃ n : d.Normal,
      d.U = univ ∧ (∀ x, n.Positive x) ∧ d.x = a.X ∧ n.ν = a.ν := by
  intro p
  apply DeckProjection.immersion p b ha a.time a.X a.ν
  intro z
  exact ⟨a.immersion z.proj,a.normal z.proj,z.label,a.domain _ (a.center _),
    a.positive _ _ (a.center _),a.agree z⟩

end ImmersionAtlas
end HarnackFlows.CrossCurvature
