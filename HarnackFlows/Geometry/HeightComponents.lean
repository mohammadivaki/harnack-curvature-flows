import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Convex.Topology

/-!
# Connected components of open half-spaces on a hypersurface

At a regular zero of a height the positive set has a half-ball chart.
At an isolated minimum it locally contains a punctured ball, connected
in dimension at least two. An isolated maximum does not belong to its
closure. Consequently the components containing two fixed positive
points cannot merge or split as the height varies. Compactness is used
for the separation of two different components.
-/

open Filter Function Set Topology

noncomputable section

namespace HarnackFlows.Height

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]

def pos (f : M → ℝ) : Set M := {x | 0 < f x}

def nonneg (f : M → ℝ) : Set M := {x | 0 ≤ f x}

/-- Local behavior at a zero approached from the positive side. -/
def RegularSide (f : M → ℝ) : Prop :=
  ∀ x, f x = 0 → x ∈ closure (pos f) →
    ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ pos f) ∧ V ∩ nonneg f ⊆ closure (V ∩ pos f)

theorem pos_open {f : M → ℝ} (hf : Continuous f) : IsOpen (pos f) :=
  isOpen_lt continuous_const hf

theorem closure_pos_subset {f : M → ℝ} (hf : Continuous f) :
    closure (pos f) ⊆ nonneg f :=
  closure_minimal (fun x hx => (show 0 < f x from hx).le) (isClosed_le continuous_const hf)

/-- The closure of a positive component is open relative to the closed
superlevel set. -/
theorem closure_component [LocallyConnectedSpace M] {f : M → ℝ}
    (hf : Continuous f) (hr : RegularSide f) (x : M) :
    let C := connectedComponentIn (pos f) x
    Disjoint (closure C) (closure (nonneg f \ closure C)) := by
  intro C
  have hs : C ⊆ pos f := connectedComponentIn_subset _ _
  apply Set.disjoint_left.mpr
  intro z hz h
  have hp := closure_mono hs hz
  have hnn : 0 ≤ f z := closure_pos_subset hf hp
  rcases hnn.eq_or_lt with he | he
  · obtain ⟨V, hV, hcon, hcl⟩ := hr z he.symm hp
    obtain ⟨a, ha, hac⟩ := mem_closure_iff_nhds.mp hz V hV
    have hsub : V ∩ pos f ⊆ C := by
      unfold C
      rw [connectedComponentIn_eq hac]
      exact hcon.subset_connectedComponentIn ⟨ha, hs hac⟩ inter_subset_right
    obtain ⟨y, hy, hy', hyc⟩ := mem_closure_iff_nhds.mp h V hV
    exact hyc (closure_mono hsub (hcl ⟨hy, hy'⟩))
  · have ho : IsOpen (connectedComponentIn (pos f) z) := (pos_open hf).connectedComponentIn
    have hm := ho.mem_nhds (mem_connectedComponentIn (show z ∈ pos f from he))
    obtain ⟨a, ha, hac⟩ := mem_closure_iff_nhds.mp hz _ hm
    have hEq : C = connectedComponentIn (pos f) z :=
      (connectedComponentIn_eq hac).trans (connectedComponentIn_eq ha).symm
    obtain ⟨y, hy, _, hyc⟩ := mem_closure_iff_nhds.mp h _ hm
    exact hyc (subset_closure (hEq.symm ▸ hy))

/-- Uniform persistence of positivity on a compact set. -/
theorem persistent {f : U → M → ℝ} (hf : Continuous (uncurry f))
    {u : U} {K : Set M} (hK : IsCompact K) (hp : K ⊆ pos (f u)) :
    ∀ᶠ v in 𝓝 u, K ⊆ pos (f v) := by
  obtain ⟨V, W, hV, _, hu, hW, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := u)) hK (pos_open hf) (by
      rintro ⟨a, y⟩ ⟨ha, hy⟩
      obtain rfl : a = u := ha
      exact hp hy)
  filter_upwards [hV.mem_nhds (hu (mem_singleton _))] with v hv
  exact fun y hy => h (show (v,y) ∈ V ×ˢ W from ⟨hv, hW hy⟩)

theorem together [LocallyPathConnectedSpace M] {f : U → M → ℝ}
    (hf : Continuous (uncurry f)) {u : U} {x y : M}
    (hx : x ∈ pos (f u)) (h : y ∈ connectedComponentIn (pos (f u)) x) :
    ∀ᶠ v in 𝓝 u, y ∈ connectedComponentIn (pos (f v)) x := by
  have hu : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have ho : IsOpen (connectedComponentIn (pos (f u)) x) := (pos_open hu).connectedComponentIn
  obtain ⟨γ,hγ⟩ := (ho.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hx)).joinedIn x (mem_connectedComponentIn hx) y h
  have hs : range γ ⊆ pos (f u) := by
    rintro _ ⟨s,rfl⟩
    exact connectedComponentIn_subset _ _ (hγ s)
  filter_upwards [persistent hf (isCompact_range γ.continuous) hs] with v hv
  exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
    (show x ∈ range γ from ⟨0, γ.source⟩) hv ⟨1, γ.target⟩

theorem apart [CompactSpace M] [T2Space M] {f : U → M → ℝ} (hf : Continuous (uncurry f))
    {u : U} {x y : M} {A : Set M} (ha : IsClosed A) (hx : x ∈ A)
    (hy : y ∈ nonneg (f u) \ A) (hd : Disjoint A (closure (nonneg (f u) \ A))) :
    ∀ᶠ v in 𝓝 u, x ∈ pos (f v) → y ∉ connectedComponentIn (pos (f v)) x := by
  obtain ⟨V, W, hV, hW, hv, hw, hdis⟩ := normal_separation ha isClosed_closure hd
  let K := (V ∪ W)ᶜ
  have hk : IsCompact K := (hV.union hW).isClosed_compl.isCompact
  have hl : K ⊆ pos (fun z => -f u z) := by
    intro z hz
    change 0 < -f u z
    refine neg_pos.mpr (lt_of_not_ge ?_)
    intro hn
    by_cases h : z ∈ A
    · exact hz (Or.inl (hv h))
    · exact hz (Or.inr (hw (subset_closure ⟨hn,h⟩)))
  filter_upwards [persistent (f := fun a z => -f a z) hf.neg hk hl] with v hneg
  intro hp h
  have hs : connectedComponentIn (pos (f v)) x ⊆ V ∪ W := by
    intro z hz
    by_contra hn
    exact (not_lt_of_ge (le_of_lt (show 0 < f v z from connectedComponentIn_subset _ _ hz)))
      (neg_pos.mp (hneg hn))
  rcases isPreconnected_connectedComponentIn.subset_or_subset hV hW hdis hs with h₁ | h₂
  · exact disjoint_left.mp hdis (h₁ h) (hw (subset_closure hy))
  · exact disjoint_left.mp hdis (hv hx) (h₂ (mem_connectedComponentIn hp))

theorem component_stable [CompactSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {f : U → M → ℝ} (hf : Continuous (uncurry f)) {u : U} (hr : RegularSide (f u))
    {x y : M} (hx : x ∈ pos (f u)) (hy : y ∈ pos (f u)) :
    ∀ᶠ v in 𝓝 u, (y ∈ connectedComponentIn (pos (f u)) x ↔
      y ∈ connectedComponentIn (pos (f v)) x) := by
  by_cases h : y ∈ connectedComponentIn (pos (f u)) x
  · exact (together hf hx h).mono fun _ hv => iff_of_true h hv
  have hu : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have hy' : y ∉ closure (connectedComponentIn (pos (f u)) x) := by
    intro hcl
    have ho : IsOpen (connectedComponentIn (pos (f u)) y) := (pos_open hu).connectedComponentIn
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hcl _ ho (mem_connectedComponentIn hy)
    apply h
    rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy
  filter_upwards [apart hf isClosed_closure (subset_closure (mem_connectedComponentIn hx))
    (show y ∈ nonneg (f u) \ _ from ⟨(show 0 < f u y from hy).le,hy'⟩) (closure_component hu hr x),
    persistent hf isCompact_singleton (singleton_subset_iff.mpr hx)] with v hv hv'
  exact iff_of_false h (hv (hv' (mem_singleton _)))

/-- The two points stay in the same component, or in different
components, throughout a connected set of parameters. -/
theorem continue_component [CompactSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {f : U → M → ℝ} (hf : Continuous (uncurry f))
    {x y : M} {S : Set U} (hs : IsPreconnected S)
    (hr : ∀ u ∈ S, RegularSide (f u))
    (hp : ∀ u ∈ S, x ∈ pos (f u) ∧ y ∈ pos (f u)) {u v : U} (hu : u ∈ S) (hv : v ∈ S) :
    y ∈ connectedComponentIn (pos (f u)) x ↔ y ∈ connectedComponentIn (pos (f v)) x :=
  hs.induction₂ (fun a b => y ∈ connectedComponentIn (pos (f a)) x ↔
    y ∈ connectedComponentIn (pos (f b)) x)
    (fun a ha => (component_stable hf (hr a ha) (hp a ha).1 (hp a ha).2).filter_mono
      nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hu hv

end HarnackFlows.Height

