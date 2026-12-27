import HarnackFlows.Geometry.GlobalPolar
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Achronality in Theorem 4.2

In the hyperbolic case each position has a positive definite orthogonal
complement. The derivative of the height of any timelike curve against
a position vector is therefore never zero. The tangent heights at the two
endpoints would have derivatives of opposite signs. Connectedness and
Darboux's theorem exclude this, even for an everywhere differentiable
causal curve with nonzero velocity.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows


namespace FlatForm

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (b : FlatForm A)

/-- Achronality in the ambient bilinear space, hence also for the
induced metric on a quadric. -/
def Achronal (S : Set A) : Prop :=
  ∀ (γ : ℝ → A) (a c : ℝ), a < c → γ a ∈ S → γ c ∈ S →
    ContinuousOn γ (Icc a c) → (∀ t ∈ Ioo a c, b.B (deriv γ t) (deriv γ t) < 0) → False

/-- On a straight chord the sign constraint is the same. -/
theorem height_slope {a c : ℝ} (hac : a < c)
    {γ w : ℝ → A} (hγ : ContinuousOn γ (Icc a c))
    (hw : ∀ t ∈ Ioo a c, HasDerivAt γ (w t) t) (v : A) :
    ∃ t ∈ Ioo a c, b.B v (w t) = (b.B v (γ c) - b.B v (γ a)) / (c-a) := by
  refine exists_hasDerivAt_eq_slope (fun t => b.B v (γ t)) (fun t => b.B v (w t)) hac
    ((b.B v).continuous.comp_continuousOn hγ) ?_
  intro t ht
  simpa only [FunLike.coe_zero, Pi.zero_apply, zero_add] using
    (hasDerivAt_const t (b.B v)).clm_apply (hw t ht)

end FlatForm

namespace ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)

/-- Positive definiteness of the induced first fundamental form. -/
def Spacelike : Prop := ∀ x v, v ≠ 0 →
  0 < b.B (mvfderiv I D.X x v) (mvfderiv I D.X x v)

omit [IsManifold I 2 M] [T2Space M] in
theorem polar_spacelike (hs : D.Spacelike) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < b.B (mvfderiv I D.Z x v) (mvfderiv I D.Z x v) := by
  obtain ⟨w, hw⟩ := D.tangent x (mvfderiv I D.Z x v)
    ((b.symm _ _).trans (D.dZ_normal x v)) (D.dZ_orthogonal x v)
  rw [← hw]
  refine hs x w fun he => hv (D.dZ_injective x ?_)
  rw [← hw, he, map_zero, map_zero]

omit [IsManifold I 2 M] [T2Space M] in
theorem orthogonal_positive (hs : D.Spacelike) (ht : D.τ = 1) (x : M) (v : A)
    (hv : v ≠ 0) (ho : b.B (D.X x) v = 0) : 0 < b.B v v := by
  let r := b.B v (D.Z x)
  let u := v - r • D.Z x
  have hx : b.B u (D.X x) = 0 := by
    simp [u, D.orthogonal, b.symm v (D.X x), ho]
  have hz : b.B u (D.Z x) = 0 := by simp [u,r,D.unit,ht]
  obtain ⟨w,hw⟩ := D.tangent x u hx hz
  have h : b.B u u = b.B v v - r^2 := by
    simp only [u, r, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, D.unit, ht, b.symm (D.Z x) v]
    ring
  by_cases hn : w = 0
  · have hu : u = 0 := by rw [← hw,hn,map_zero]
    have hr : r ≠ 0 := fun h0 => hv (by simpa [u,h0] using hu)
    rw [hu,map_zero] at h
    change 0 = b.B v v - r ^ 2 at h
    nlinarith [sq_pos_of_ne_zero hr]
  · have hp := hs x w hn
    rw [hw,h] at hp
    nlinarith [sq_nonneg r]

variable [ConnectedSpace M] [CompactSpace M]

theorem acausal (hd : 2 ≤ Module.finrank ℝ E) (hs : D.Spacelike) (ht : D.τ = 1)
    {γ w : ℝ → A} {a c : ℝ} (hac : a < c)
    (ha : γ a ∈ range D.Z) (hc : γ c ∈ range D.Z)
    (hγ : ContinuousOn γ (Icc a c)) (hw : ∀ t ∈ Ioo a c, HasDerivAt γ (w t) t)
    (hcausal : ∀ t ∈ Ioo a c, w t ≠ 0 ∧ b.B (w t) (w t) ≤ 0) : False := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  have hn (t) (ht' : t ∈ Ioo a c) (z : M) : b.B (D.X z) (w t) ≠ 0 :=
    fun he => not_lt_of_ge (hcausal _ ht').2
      (D.orthogonal_positive hs ht z _ (hcausal _ ht').1 he)
  obtain ⟨r, hr, h1⟩ := b.height_slope hac hγ hw (D.X x)
  obtain ⟨s, hs', h2⟩ := b.height_slope hac hγ hw (D.X y)
  have h3 : b.B (D.X x) (w r) ≤ 0 := by
    rw [h1, ← hx, ← hy, b.symm (D.X x) (D.Z x), D.orthogonal, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (D.support_le hd x y) (sub_nonneg.mpr hac.le)
  have h4 : 0 ≤ b.B (D.X y) (w s) := by
    rw [h2, ← hx, ← hy, b.symm (D.X y) (D.Z y), D.orthogonal, zero_sub]
    exact div_nonneg (neg_nonneg.mpr (D.support_le hd y x)) (sub_nonneg.mpr hac.le)
  have h5 : b.B (D.X y) (w r) ≤ 0 := by
    by_contra! h
    have hcont : Continuous (fun z => b.B (D.X z) (w r)) :=
      (b.B.continuous.comp D.hX.continuous).clm_apply continuous_const
    obtain ⟨z,hz⟩ := intermediate_value_univ x y hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨h3,h.le⟩)
    exact hn _ hr z hz
  have hcon : OrdConnected ((fun t => b.B (D.X y) (w t)) '' Ioo a c) := by
    refine ordConnected_Ioo.image_hasDerivWithinAt (f := fun t => b.B (D.X y) (γ t)) ?_
    intro t ht'
    apply HasDerivAt.hasDerivWithinAt
    simpa only [FunLike.coe_zero, Pi.zero_apply, zero_add] using
      (hasDerivAt_const t (b.B (D.X y))).clm_apply (hw t ht')
  obtain ⟨t, ht', h⟩ := hcon.out (mem_image_of_mem _ hr) (mem_image_of_mem _ hs')
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h5,h4⟩)
  exact hn _ ht' y h

theorem achronal (hd : 2 ≤ Module.finrank ℝ E) (hs : D.Spacelike) (ht : D.τ = 1) :
    b.Achronal (range D.Z) := by
  intro γ a c hac ha hc hg hw
  have hn (t) (h : t ∈ Ioo a c) : deriv γ t ≠ 0 := by
    intro he
    have H := hw t h
    rw [he, map_zero] at H
    exact lt_irrefl _ H
  exact D.acausal hd hs ht hac ha hc hg
    (fun t h => (differentiableAt_of_deriv_ne_zero (hn t h)).hasDerivAt)
    (fun t h => ⟨hn t h,(hw t h).le⟩)

end ConvexSlice
end HarnackFlows
