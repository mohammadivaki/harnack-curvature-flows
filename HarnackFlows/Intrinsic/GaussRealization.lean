import HarnackFlows.Harnack.InteriorMean
import HarnackFlows.Intrinsic.Equivariance

/-!
# Realization of a locally embeddable cross curvature flow

Choose the covering from any one positive-time slice. The Gauss curvature
flow in the original labels realizes the prescribed metrics over the whole
open time interval. The ambient isometries of that slice act at every time.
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
  [T2Space M] [BoundarylessManifold I M]

open Rigid Transitions

/-- A motion on one fixed covering over the full interval (0,T).
The normal velocity is the Gauss curvature. The two other identities identify
the speed and first fundamental form with the lifts of the given data. -/
structure RealizesFlow (b : Metric I M) (η : Minkowski L)
    (c : Transitions M (Rigid η))
    (w : InteriorFamily I c.Space η.toFlatForm.metric) : Prop where
  covering : IsCoveringMap (Space.proj (c := c))
  projection : DeckProjection (range (c.deck I)) I (Space.proj (c := c))
  time : w.T = b.T
  sign : w.σ = -1
  standard : w.Standard
  curvature : ∀ t ∈ Ioo 0 b.T, ∀ z, w.f z t = LinearMap.det (w.shapeEnd (z,t))
  speed : ∀ t ∈ Ioo 0 b.T, ∀ z, w.f z t = rootDet (b.g t) z.proj
  isometry : ∀ t ∈ Ioo 0 b.T, ∀ z u v,
    η.B (w.dx (z,t) u) (w.dx (z,t) v) =
      b.g t z.proj (mfderiv I I Space.proj z u) (mfderiv I I Space.proj z v)
  equivariant : ∀ t ∈ Ioo 0 b.T, ∀ g z,
    w.x (c.deck I g z,t) = act g (w.x (z,t)) ∧
      (w.ν (c.deck I g z,t) : L) = lin g (w.ν (z,t))

namespace ImmersionAtlas

variable (a : ImmersionAtlas b s η)

theorem evolve (hf : IsCrossCurvatureFlow b.g b.T) (hi : LocallyEmbeddable b η) :
    ∃ w : InteriorFamily I a.Cover η.toFlatForm.metric,
      RealizesFlow b η a.transitions w ∧
      ∀ z, w.x (z,s) = a.X z ∧ (w.ν (z,s) : L) = a.ν z := by
  let p := a.transitions.projection I
  have ha := a.time.1.trans a.time.2
  obtain ⟨d,n,hu,hp,hx,hn⟩ := a.realization ha
  let S := Metric.shape a.dim (p.lift_xcf b ha hf) (p.lift_embeddable b ha hi)
  obtain ⟨D⟩ := S.develop_univ n a.dim a.time hu hp
  let w := D.interior a.dim a.time
  refine ⟨w,⟨a.transitions.covering,p,rfl,rfl,D.standard a.dim a.time,?_,?_,?_,?_⟩,?_⟩
  · intro t ht z
    have H : w.shapeEnd (z,t) = S.A t z :=
      LinearMap.ext (D.interior_shape a.dim a.time z ht)
    rw [H]
    exact D.speed_eq a.dim a.time z ht
  · intro t ht z
    exact (D.speed_eq a.dim a.time z ht).trans (p.speed_eq b ha S a.dim ht z)
  · intro t ht z u v
    rw [← p.lift_apply b ha ht]
    refine Eq.trans ?_ (D.metric z (mem_univ _) _ ht u v)
    exact congrArg₂ (fun e f => η.B e f)
      (Shape.Development.slice_derivative (f := D.pos) (q := (z,t))
        (D.smooth z (mem_univ _) _ ht) u)
      (Shape.Development.slice_derivative (f := D.pos) (q := (z,t))
        (D.smooth z (mem_univ _) _ ht) v)
  · intro t ht g z
    let P := a.transitions.deck I g
    have hP : (Space.proj (c := a.transitions)) ∘ P = Space.proj := rfl
    have hw (y : a.Cover) : act g⁻¹ (d.x (P y)) = d.x y := by
      rw [hx]
      change act g⁻¹ (act (g * y.label) _) = act y.label _
      rw [← act_mul,inv_mul_cancel_left]
      rfl
    have hv (y : a.Cover) : lin g⁻¹ (n.ν (P y)) = n.ν y := by
      rw [hn]
      change lin g⁻¹ (lin (g * y.label) _) = lin y.label _
      rw [← lin_mul,inv_mul_cancel_left]
      rfl
    obtain ⟨e,f⟩ := D.equivariant P g⁻¹ hw hv a.dim
      (fun _ => p.invariant b ha hP) (fun _ => p.shape_invariant b ha S a.dim hP)
      (fun _ => p.speed_invariant b ha S a.dim hP)
      (fun _ => p.tangential_invariant b ha S a.dim hP) a.time ht z
    have e' := congrArg (act g) e
    have f' := congrArg (lin g) f
    rw [← act_mul,mul_inv_cancel] at e'
    rw [← lin_mul,mul_inv_cancel] at f'
    exact ⟨e',f'⟩
  · intro z
    exact ⟨(D.pos_start z (mem_univ _)).trans (congrFun hx z),
      (D.normal_start z (mem_univ _)).trans (congrFun hn z)⟩

end ImmersionAtlas

/-- The assertion on p. 38 preceding (6.1), in covering coordinates.
No compactness, family of embeddings or uniqueness principle is needed. -/
theorem gauss_flow_on_cover (hd : Module.finrank ℝ E = 3) (ha : 0 < b.T)
    (hf : IsCrossCurvatureFlow b.g b.T) (hi : LocallyEmbeddable b η) :
    ∃ (c : Transitions M (Rigid η)) (w : InteriorFamily I c.Space η.toFlatForm.metric),
      RealizesFlow b η c w := by
  obtain ⟨s,h₁,h₂⟩ := exists_between ha
  obtain ⟨a⟩ := ImmersionAtlas.exists_at hd ⟨h₁,h₂⟩ (hf.negative s ⟨h₁,h₂⟩) (hi s ⟨h₁,h₂⟩)
  obtain ⟨w,hw,_⟩ := a.evolve hf hi
  exact ⟨a.transitions,w,hw⟩

end HarnackFlows.CrossCurvature
