import HarnackFlows.Intrinsic.UniqueDeck
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The estimate (6.1) from an immersion at a positive time

We start the lifted motion at time $s$ and apply the quotient
estimate on a slab whose right endpoint lies strictly beyond $t$.
Translation preserves the derivative and replaces $t$ by $t-s$ in
the last term. We need a global immersion on the cover only at time $s$.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Γ : Set (M ≃ₘ^∞⟮I, I⟯ M)} {D : Set M}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {pr : M → B} {t : ℝ}

namespace DeckProjection

variable (p : DeckProjection Γ IB pr) (a : Metric IB B)
    {s : ℝ} {y : B} (hd : Module.finrank ℝ EB = 3)

include p hd in
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] in
theorem dim_cover (y : B) : Module.finrank ℝ E = 3 := by
  obtain ⟨z,_⟩ := p.onto y
  let e := (p.smooth z).mfderivToContinuousLinearEquiv (by simp)
  exact (show Module.finrank ℝ E = Module.finrank ℝ EB from e.toLinearEquiv.finrank_eq).trans hd

include hd in
theorem translated (S : Shape a) (ht : t ∈ Ioo 0 a.T) {R : ℝ} (hu : t-s ∈ Ioo 0 R)
    (F : ∀ y : B, ∀ u ∈ Ioo 0 R, Module.Basis (Fin 3) ℝ (TangentSpace IB y))
    (v : B → ℝ → ℝ)
    (hv : ∀ y : B, ∀ u, ∀ hu : u ∈ Ioo 0 R,
      IsOrthonormal (a.g (s+u)) (F y u hu) ∧
      v y u = Real.sqrt (einstein (a.g (s+u)) (F y u hu)).det)
    (h : 0 ≤ deriv (v y) (t-s) -
      1 / v y (t-s) * contract (einstein (a.g (s+(t-s))) (F y (t-s) hu))
        (fun i => mvfderiv IB (fun q => v q (t-s)) y (F y (t-s) hu i)) +
      3 / (4 * (t-s)) * v y (t-s))
    (e : Module.Basis (Fin 3) ℝ (TangentSpace IB y)) (ho : IsOrthonormal (a.g t) e) :
    0 ≤ deriv (fun r => rootDet (a.g r) y) t -
      1 / rootDet (a.g t) y * contract (einstein (a.g t) e)
        (fun i => mvfderiv IB (rootDet (a.g t)) y (e i)) +
      3 / (4 * (t-s)) * rootDet (a.g t) y := by
  have he (z : B) (u : ℝ) (hu' : u ∈ Ioo 0 R) : v z u = rootDet (a.g (s+u)) z :=
    (hv z u hu').2.trans (rootDet_frame (hv z u hu').1).symm
  have htime : v y =ᶠ[𝓝 (t-s)] fun u => rootDet (a.g (s+u)) y :=
    (isOpen_Ioo.eventually_mem hu).mono (he y)
  have heq : s + (t-s) = t := by ring
  have hderiv : deriv (v y) (t-s) = deriv (fun r => rootDet (a.g r) y) t := by
    rw [htime.deriv_eq,deriv_comp_const_add (fun r => rootDet (a.g r) y) s (t-s),heq]
  have hx : (fun q => v q (t-s)) = rootDet (a.g t) :=
    funext fun q => (he q (t-s) hu).trans (by rw [heq])
  have hf : IsOrthonormal (a.g t) (F y (t-s) hu) := by
    simpa only [heq] using (hv y (t-s) hu).1
  have hg : rootDet (a.g t) = fun q => S.speed q t := funext (S.rootDet_eq hd ht)
  rw [hderiv,heq,hx,congrFun hx y,hg,S.einstein_correction hd ht hf] at h
  rw [hg,S.einstein_correction hd ht ho]
  exact h

variable [CompactSpace B] [BoundarylessManifold I M]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {η : Minkowski L}

include hd in
/-- The cover estimate with the initial time translated to an interior
slice. The hypotheses on the base hold on the whole open interval. -/
theorem eq_6_1_shifted (ha : 0 < a.T) (hf : IsCrossCurvatureFlow a.g a.T)
    (hi : LocallyEmbeddable a η) (hs : s ∈ Ioo 0 a.T)
    {d : Immersion (p.lift a ha) s η} (n : d.Normal) (hu : d.U = univ)
    (hp : ∀ z, n.Positive z) (hst : s < t) (ht : t ∈ Ioo 0 a.T)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace IB y)) (ho : IsOrthonormal (a.g t) e) :
    0 ≤ deriv (fun r => rootDet (a.g r) y) t -
      1 / rootDet (a.g t) y * contract (einstein (a.g t) e)
        (fun i => mvfderiv IB (rootDet (a.g t)) y (e i)) +
      3 / (4 * (t-s)) * rootDet (a.g t) y := by
  have hm := p.dim_cover hd y
  let S := Metric.shape hm (p.lift_xcf a ha hf) (p.lift_embeddable a ha hi)
  obtain ⟨D⟩ := S.develop_univ n hm hs hu hp
  obtain ⟨r,htr,hr⟩ := exists_between ht.2
  have hsr := hst.trans htr
  obtain ⟨τ⟩ := TimeClamp.nonempty hs.1 hsr.le hr
  have hw := p.standard_cover a ha S hm hs τ hsr D
  obtain ⟨F,hF⟩ := hw.eq_6_1_compact hm p.full (p.projects a ha S hm hs τ hsr D)
  have ht' : t-s ∈ Ioo 0 (D.family hm hs τ hsr).T := ⟨sub_pos.mpr hst,sub_lt_sub_right htr s⟩
  let v := fun q : B => fun u : ℝ => if h : u ∈ Ioo 0 (D.family hm hs τ hsr).T then
    Real.sqrt (einstein (a.g (s+u)) (F q u h)).det else 0
  exact translated a hd (Metric.shape hd hf hi) ht ht' F v
    (fun q u h => ⟨(hF q u h).1,by simp only [v,dite_eq_left h]⟩)
    (hF y _ ht').2 e ho

end DeckProjection

end HarnackFlows.CrossCurvature
