import HarnackFlows.Intrinsic.UniqueLift
import HarnackFlows.Intrinsic.LorentzMotion

/-!
# The initial immersion on the cover

On each lifted chart the position differs from the local immersion by
a Lorentz isometry. The linear part acts on its normal. It preserves
the first and second fundamental forms, so the lifted immersion has
the prescribed metric and positive second fundamental form.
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
  {pr : M → B} {s : ℝ}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {η : Minkowski L}

namespace DeckProjection

variable (p : DeckProjection Γ IB pr) (a : Metric IB B) (ha : 0 < a.T)

open Rigid

include p in
omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ EB] [T2Space B]
  [IsManifold I ∞ M] [IsManifold IB ∞ B] in
lemma affine_lift {F : B → L} {Y : M → L} {z : M}
    (g : Rigid η) (c : L) (hf : ContMDiffAt IB 𝓘(ℝ,L) ∞ F (pr z))
    (he : ∀ᶠ u in 𝓝 z, Y u = lin g (F (pr u)) + c) :
    ContMDiffAt I 𝓘(ℝ,L) ∞ Y z ∧ ∀ v,
      mvfderiv I Y z v = lin g (mvfderiv IB F (pr z) (mfderiv I IB pr z v)) := by
  let G := F ∘ pr
  have hG : ContMDiffAt I 𝓘(ℝ,L) ∞ G z := hf.comp z (p.smooth.contMDiff z)
  have he' : Y =ᶠ[𝓝 z] fun u => (lin g ∘ G) u + c := he
  constructor
  · exact (((lin g).contMDiff.contMDiffAt.comp z hG).add contMDiffAt_const).congr_of_eventuallyEq he'
  · intro v
    rw [he'.mvfderiv_eq, mvfderiv_add_const,
      (lin g).mvfderiv_comp_apply (hG.mdifferentiableAt (by simp))]
    exact congrArg (lin g) (mvfderiv_comp_apply z (hf.mdifferentiableAt (by simp))
      ((p.smooth z).mdifferentiableAt (by simp)) v)

omit [T2Space M] in
theorem immersion (hs : s ∈ Ioo 0 a.T) (X ν : M → L)
    (h : ∀ y : M, ∃ d : Immersion a s η, ∃ n : d.Normal, ∃ g : Rigid η,
      pr y ∈ d.U ∧ n.Positive (pr y) ∧
        ∀ᶠ z in 𝓝 y, X z = act g (d.x (pr z)) ∧ ν z = lin g (n.ν (pr z))) :
    ∃ d' : Immersion (p.lift a ha) s η, ∃ m : d'.Normal,
      d'.U = univ ∧ (∀ x, m.Positive x) ∧ d'.x = X ∧ m.ν = ν := by
  have H (y : M) : ContMDiffAt I 𝓘(ℝ,L) ∞ X y ∧
      (∀ v w, η.B (mvfderiv I X y v) (mvfderiv I X y w) = (p.lift a ha).g s y v w) ∧
      ContMDiffAt I 𝓘(ℝ,L) ∞ ν y ∧ η.B (ν y) (ν y) = -1 ∧
      (∀ v, η.B (ν y) (mvfderiv I X y v) = 0) ∧
      (∀ v, v ≠ 0 → 0 < η.B (mvfderiv I ν y v) (mvfderiv I X y v)) := by
    obtain ⟨d,n,g,hy,hpos,he⟩ := h y
    obtain ⟨hx,dx⟩ := p.affine_lift (Y := X) g (act g 0) (d.smooth _ hy)
      (he.mono fun z hz => hz.1.trans (act_eq _ _))
    obtain ⟨hn,dn⟩ := p.affine_lift (Y := ν) g 0 (n.smooth _ hy)
      (he.mono fun z hz => hz.2.trans (add_zero _).symm)
    have hν : ν y = lin g (n.ν (pr y)) := he.self_of_nhds.2
    refine ⟨hx,?_,hn,?_,?_,?_⟩
    · intro v w
      rw [dx,dx,form,d.isometry _ hy,p.lift_apply a ha hs]
    · rw [hν,form,n.unit _ hy]
    · intro v
      rw [hν,dx,form,n.ortho _ hy]
    · intro v hv
      rw [dn,dx,form,← n.second]
      exact hpos _ (fun h₀ => hv ((p.smooth.isInvertible_mfderiv (by simp) y).injective
        (h₀.trans (map_zero _).symm)))
  let d : Immersion (p.lift a ha) s η :=
    ⟨univ, isOpen_univ, X, fun y _ => (H y).1, fun y _ => (H y).2.1⟩
  let m : d.Normal :=
    ⟨ν, fun y _ => (H y).2.2.1, fun y _ => (H y).2.2.2.1, fun y _ => (H y).2.2.2.2.1⟩
  refine ⟨d,m,rfl,?_,rfl,rfl⟩
  intro y v hv
  rw [m.second]
  exact (H y).2.2.2.2.2 v hv

end DeckProjection

end HarnackFlows.CrossCurvature
