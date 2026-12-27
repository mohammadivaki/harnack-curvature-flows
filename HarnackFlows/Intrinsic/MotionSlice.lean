import HarnackFlows.Intrinsic.MotionTransport

/-!
# Initial conditions from a single spacelike immersion

The spatial equations and the Gram matrix at the initial time follow
from the chosen immersion. The time system does not use any of the
other immersions allowed in the hypotheses of §6.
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


def data (c : Patch I M) {d : Immersion b s η} (n : d.Normal) : Option Idx → M → L
  | none => d.x
  | some none => n.ν
  | some (some i) => d.push (c.e i)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ L] [T2Space M] in
lemma data_smooth (hu : c.U ⊆ d.U) (i : Option Idx) (y : M) (hy : y ∈ c.U) :
    ContMDiffAt I 𝓘(ℝ,L) ∞ (data c n i) y := by
  match i with
  | none => exact d.smooth _ (hu hy)
  | some none => exact n.smooth _ (hu hy)
  | some (some i) => exact d.push_smooth (hu hy) (c.smooth i y)

abbrev System := c.Solution (a.motion c).full (data c n) s

variable (w : a.System c n) (hs : s ∈ Ioo 0 b.T)

omit [FiniteDimensional ℝ L] in
lemma read_initial (l : L →L[ℝ] ℝ) (p : Pair (c.Ring b.T)) (hx : x ∈ c.U) (hs : s ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,s),hx,hs⟩ (ChartFlow.read (w.component l) p) =
      l (mvfderiv I d.x x (c.field b.T p.1 s x) +
        c.atPoint b.T ⟨(x,s),hx,hs⟩ p.2 • n.ν x) := by
  change c.atPoint b.T ⟨(x,s),hx,hs⟩ (∑ i, coord p i * w.component l i) = _
  rw [Fintype.sum_option, map_add, map_sum,c.field_eval _ _ hx hs,c.frame_apply]
  simp only [map_mul,Patch.Solution.component,Patch.Solution.row_eval,
    w.start _ x hx,coord,data,Immersion.push,map_add,map_smul,map_sum,smul_eq_mul,Evaluation.vec]
  rw [add_comm]
  rfl

omit [FiniteDimensional ℝ L] in
lemma field_inner (i j : Idx) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 b.T) :
    c.atPoint b.T ⟨(x,t),hx,ht⟩ ((a.motion c).gamma (basis i) (basis j)) =
      b.g t x (c.field b.T (basis i).1 t x) (c.field b.T (basis j).1 t x) -
        c.atPoint b.T ⟨(x,t),hx,ht⟩ (basis i).2 *
          c.atPoint b.T ⟨(x,t),hx,ht⟩ (basis j).2 := by
  rw [ChartFlow.gamma,map_sub,map_mul]
  exact congrArg (fun r => r - _) (b.G_eval _ _ _ hx ht)

omit [FiniteDimensional ℝ L] in
lemma initial_gram (hx : x ∈ c.U) (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U)
    (i j : Idx) :
    η.B (data c n (some i) x) (data c n (some j) x) =
      c.atPoint b.T ⟨(x,s),hx,hs⟩ ((a.motion c).gamma (basis i) (basis j)) := by
  have hz : c.field b.T 0 s x = 0 := by simp [c.field_eval _ _ hx hs, Evaluation.vec]
  rw [a.field_inner c _ _ hx hs]
  cases i <;> cases j <;>
    simp [basis, data, Immersion.push, c.unit_field _ hx hs, hz, n.unit x (hu hx),
      d.isometry x (hu hx), n.ortho x (hu hx)]
  rw [η.symm,n.ortho x (hu hx)]

omit [FiniteDimensional ℝ L] in
lemma initial_dir (l : L →L[ℝ] ℝ) (i : Fin 3) (j : Option Idx) (hx : x ∈ c.U)
    (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U) :
    c.atPoint b.T ⟨(x,s),hx,hs⟩ ((a.motion c).d.along (unitVec i) (w.row l j)) =
      l (mvfderiv I (data c n j) x (c.e i x)) := by
  have he := c.spatial_eq b.T (a := w.row l j) hs (f := l ∘ data c n j)
    (fun y hy => by rw [Patch.Solution.row_eval,w.start j y hy]; rfl) hx
  change c.atPoint b.T ⟨(x,s),hx,hs⟩ ((c.directions b.T).along (unitVec i) (w.row l j)) = _
  rw [c.along_eval _ _ _ hx hs,he.mvfderiv_eq,c.unit_field _ hx hs]
  exact l.mvfderiv_comp_apply ((data_smooth c n hu j x hx).mdifferentiableAt (by simp)) _

lemma initial_space (hd : Module.finrank ℝ E = 3)
    (hx : x ∈ c.U) (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U) (ha : n.A x = a.A s x)
    (i : Fin 3) (j : Idx) :
    let p := (a.motion c).space (unitVec i) (basis j)
    mvfderiv I (data c n (some j)) x (c.e i x) =
      mvfderiv I d.x x (c.field b.T p.1 s x) + c.atPoint b.T ⟨(x,s),hx,hs⟩ p.2 • n.ν x := by
  cases j with
  | none =>
    have hz : (a.motion c).cov (unitVec i) 0 = 0 := by
      simpa using (a.motion c).cov_sub_right (unitVec i) 0 0
    simp only [ChartFlow.space,basis,data,hz,one_smul,zero_add,Derivation.map_one_eq_zero,
      map_zero,zero_smul,add_zero]
    rw [n.weingarten hd (hu hx),ha]
    exact congrArg (mvfderiv I d.x x) (by
      rw [← c.unit_field i hx hs]
      exact (a.shape_apply c _ hx hs).symm)
  | some j =>
    simp only [ChartFlow.space,basis,data,zero_smul,add_zero,map_zero,zero_add]
    change mvfderiv I (d.push (c.e j)) x (c.e i x) =
      mvfderiv I d.x x (c.field b.T (b.cov c (unitVec i) (unitVec j)) s x) +
        c.atPoint b.T ⟨(x,s),hx,hs⟩ (a.second c (unitVec i) (unitVec j)) • n.ν x
    have he : d.push (c.e j) =ᶠ[𝓝 x] d.push (c.field b.T (unitVec j) s) := by
      filter_upwards [c.open_U.mem_nhds hx] with y hy
      rw [Immersion.push,Immersion.push,c.unit_field _ hy hs]
    rw [he.mvfderiv_eq,n.gauss_formula hd (hu hx) (c.field_md _ _ hx hs),
      a.second_eval _ _ _ hx hs,b.cov_eval _ _ _ hx hs,c.unit_field i hx hs,ha]

lemma initial_spatial (hd : Module.finrank ℝ E = 3)
    (hx : x ∈ c.U) (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U) (ha : n.A x = a.A s x)
    (l : L →L[ℝ] ℝ) (i : Fin 3) (j : Idx) :
    c.atPoint b.T ⟨(x,s),hx,hs⟩ (w.spatial l i j) = 0 := by
  change c.atPoint b.T ⟨(x,s),hx,hs⟩
    ((a.motion c).d.along (unitVec i) (ChartFlow.read (w.component l) (basis j)) -
      ChartFlow.read (w.component l) ((a.motion c).space (unitVec i) (basis j))) = 0
  rw [map_sub,ChartFlow.read_basis,Patch.Solution.component,a.initial_dir c n w l i _ hx hs hu,
    a.read_initial c n w l _ hx hs,a.initial_space c n hd hx hs hu ha i j,sub_self]

omit [FiniteDimensional ℝ L] in
lemma initial_dx (hx : x ∈ c.U) (hs : s ∈ Ioo 0 b.T) (hu : c.U ⊆ d.U)
    (l : L →L[ℝ] ℝ) (i : Fin 3) :
    c.atPoint b.T ⟨(x,s),hx,hs⟩ (w.displacement l i) = 0 := by
  rw [Patch.Solution.displacement,map_sub,a.initial_dir c n w l i _ hx hs hu,
    Patch.Solution.component,Patch.Solution.row_eval,w.start _ x hx]
  exact sub_self _

end Shape

end HarnackFlows.CrossCurvature
