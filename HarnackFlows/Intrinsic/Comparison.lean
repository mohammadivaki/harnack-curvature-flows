import HarnackFlows.Intrinsic.UniqueDeck
import HarnackFlows.Intrinsic.UniqueCover

/-!
# Forward uniqueness in the locally embeddable class

Two solutions of the cross curvature flow agree at a positive time.
A spacelike immersion of the common lifted metric, with its positive
normal, gives the same initial data for the two Gauss curvature flows.
Uniqueness for these flows identifies the two metrics on later slices.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {s t : ℝ}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}


namespace Immersion

omit [T2Space M] [FiniteDimensional ℝ L] in
lemma same_metric {a b : Metric I M} (h : a.g s = b.g s)
    (d : Immersion a s η) (n : d.Normal) (hp : ∀ x, n.Positive x) :
    ∃ e : Immersion b s η, ∃ m : e.Normal,
      e.U = d.U ∧ (∀ x, m.Positive x) ∧ e.x = d.x ∧ m.ν = n.ν := by
  let e : Immersion b s η :=
    ⟨d.U,d.open_U,d.x,d.smooth,fun x hx v w => by rw [← h,d.isometry _ hx]⟩
  let m : e.Normal := ⟨n.ν,n.smooth,n.unit,n.ortho⟩
  refine ⟨e,m,rfl,?_,rfl,rfl⟩
  intro x v hv
  rw [m.second]
  have hpos := hp x v hv
  rw [n.second] at hpos
  exact hpos

end Immersion

namespace DeckProjection

variable (p : DeckProjection Γ IB pr) (a : Metric IB B) (ha : 0 < a.T)
  [BoundarylessManifold I M]

open Uniqueness

/-- A positive immersion of the lift at `s` gives a Gauss curvature flow
with the translated base metric on each interior slab starting at `s`. -/
theorem realizes (hd : Module.finrank ℝ E = 3) (hf : IsCrossCurvatureFlow a.g a.T)
    (hi : LocallyEmbeddable a η) (hs : s ∈ Ioo 0 a.T)
    {d : Immersion (p.lift a ha) s η} (n : d.Normal) (hu : d.U = univ)
    (hp : ∀ x, n.Positive x) {r : ℝ} (hsr : s < r) (hr : r < a.T) :
    ∃ w : SpacelikeFamily I M η.toFlatForm.metric,
      StandardCover w (transformations I pr) ∧ Projects w pr (fun u => a.g (s+u)) ∧
      w.T = r - s ∧ (∀ x, w.x (x,0) = d.x x) ∧ ∀ x, (w.ν (x,0) : L) = n.ν x := by
  let S := Metric.shape hd (p.lift_xcf a ha hf) (p.lift_embeddable a ha hi)
  obtain ⟨D⟩ := S.develop_univ n hd hs hu hp
  obtain ⟨τ⟩ := TimeClamp.nonempty hs.1 hsr.le hr
  exact ⟨D.family hd hs τ hsr, p.standard_cover a ha S hd hs τ hsr D,
    p.projects a ha S hd hs τ hsr D, rfl,
    fun x => (D.family_initial hd hs τ hsr x).1, fun x => (D.family_initial hd hs τ hsr x).2⟩

/-- Uniqueness for two locally embeddable solutions from a common
interior slice, using an immersion of that slice on a regular cover. -/
theorem unique [CompactSpace B] (b : Metric IB B)
    (hd : Module.finrank ℝ E = 3)
    (fa : IsCrossCurvatureFlow a.g a.T) (ia : LocallyEmbeddable a η)
    (fb : IsCrossCurvatureFlow b.g b.T) (ib : LocallyEmbeddable b η)
    (sa : s ∈ Ioo 0 a.T) (sb : s ∈ Ioo 0 b.T) (h : a.g s = b.g s)
    {d : Immersion (p.lift a ha) s η} (n : d.Normal) (hu : d.U = univ)
    (hp : ∀ x, n.Positive x) (hst : s < t) (ta : t < a.T) (tb : t < b.T) :
    a.g t = b.g t := by
  have hb : 0 < b.T := sb.1.trans sb.2
  have h₀ : (p.lift a ha).g s = (p.lift b hb).g s := by
    ext x v w
    rw [p.lift_apply a ha sa,p.lift_apply b hb sb,h]
  obtain ⟨e,m,he,hm,hx,hν⟩ := d.same_metric h₀ n hp
  obtain ⟨r,htr,hr⟩ := exists_between (lt_min ta tb)
  have hsr := hst.trans htr
  obtain ⟨w,hw,pw,tw,xw,nw⟩ := p.realizes a ha hd fa ia sa n hu hp hsr (lt_min_iff.mp hr).1
  obtain ⟨z,hz,pz,tz,xz,nz⟩ :=
    p.realizes b hb hd fb ib sb m (he.trans hu) hm hsr (lt_min_iff.mp hr).2
  have hpos (x : M) : w.x (x,0) = z.x (x,0) := by
    rw [xw,xz,hx]
  have hnorm (x : M) : (w.ν (x,0) : L) = (z.ν (x,0) : L) := by
    rw [nw,nz,hν]
  have ht : t-s ∈ Ioo 0 (r-s) := ⟨sub_pos.mpr hst,sub_lt_sub_right htr _⟩
  have heq := hw.unique_metric hz hd p.full hpos hnorm pw pz
    (t := t-s) (tw.symm ▸ ht) (tz.symm ▸ ht)
  simpa only [add_sub_cancel] using heq

end DeckProjection

end HarnackFlows.CrossCurvature
