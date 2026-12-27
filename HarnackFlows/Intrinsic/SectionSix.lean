import HarnackFlows.Intrinsic.ImmersionCover
import HarnackFlows.Intrinsic.Comparison
import HarnackFlows.Intrinsic.UniqueShift
import HarnackFlows.Intrinsic.Integrability

/-!
# Section 6 via the Harnack inequality for the Gauss curvature flow

At an arbitrary positive time s we construct a cover and an immersion
of the lifted metric. We evolve this immersion using the intrinsic flow
equation. On the compact quotient the estimate follows from Theorem 1.1
with exponent three. Letting s decrease to zero gives (6.1).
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

variable [T2Space M] [BoundarylessManifold I M] [CompactSpace M] {t : ℝ}

/-- Forward uniqueness in the locally embeddable class, starting at an
arbitrary common interior time. No common immersion is prescribed. -/
theorem unique_embeddable {a : Metric I M} (hd : Module.finrank ℝ E = 3)
    (fa : IsCrossCurvatureFlow a.g a.T) (ia : LocallyEmbeddable a η)
    (fb : IsCrossCurvatureFlow b.g b.T) (ib : LocallyEmbeddable b η)
    (sa : s ∈ Ioo 0 a.T) (sb : s ∈ Ioo 0 b.T) (h : a.g s = b.g s)
    (hst : s < t) (ta : t < a.T) (tb : t < b.T) : a.g t = b.g t := by
  obtain ⟨c⟩ := ImmersionAtlas.exists_at hd sa (fa.negative s sa) (ia s sa)
  have ha := sa.1.trans sa.2
  obtain ⟨d,n,hu,hp,_⟩ := c.realization ha
  exact (c.transitions.projection I).unique a ha b hd fa ia fb ib sa sb h n hu hp hst ta tb

/-- The estimate relative to an interior slice. At time s the cover and
its isometric immersion are constructed from the local data on the base. -/
theorem eq_6_1_from_slice (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (hi : LocallyEmbeddable b η)
    (hs : s ∈ Ioo 0 b.T) (hst : s < t) (ht : t ∈ Ioo 0 b.T)
    {x : M} (e : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (ho : IsOrthonormal (b.g t) e) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * contract (einstein (b.g t) e)
        (fun i => mvfderiv I (rootDet (b.g t)) x (e i)) +
      3 / (4 * (t-s)) * rootDet (b.g t) x := by
  obtain ⟨c⟩ := ImmersionAtlas.exists_at hd hs (hf.negative s hs) (hi s hs)
  have hb := hs.1.trans hs.2
  obtain ⟨d,n,hu,hp,_⟩ := c.realization hb
  exact (c.transitions.projection I).eq_6_1_shifted b hd hb hf hi hs n hu hp hst ht e ho

/-- Equation (6.1), deduced from Theorem 1.1 on the cover. -/
theorem eq_6_1_via_gauss_flow (hd : Module.finrank ℝ E = 3)
    (hf : IsCrossCurvatureFlow b.g b.T) (hi : LocallyEmbeddable b η)
    (x : M) (ht : t ∈ Ioo 0 b.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (ho : IsOrthonormal (b.g t) e) :
    0 ≤ deriv (fun r => rootDet (b.g r) x) t -
      1 / rootDet (b.g t) x * contract (einstein (b.g t) e)
        (fun i => mvfderiv I (rootDet (b.g t)) x (e i)) +
      3 / (4 * t) * rootDet (b.g t) x := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num]
  refine speed_estimate_limit (p := 3) ht.1 (isClosed_Ici (a := 0)) ?_
  intro s hs
  rw [show (3 : ℝ) + 1 = 4 by norm_num]
  exact eq_6_1_from_slice hd hf hi ⟨hs.1,hs.2.trans ht.2⟩ hs.2 ht e ho

end HarnackFlows.CrossCurvature
