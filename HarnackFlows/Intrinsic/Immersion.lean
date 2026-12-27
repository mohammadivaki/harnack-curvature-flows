import HarnackFlows.Intrinsic.Metric
import HarnackFlows.Geometry.Quadric
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# A single local isometric immersion in Minkowski space

Project a fixed timelike vector onto the normal space and normalize the
result. The argument is local in space and takes place at a single time.
In particular the input gives neither a time-dependent immersion nor its
normal.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Evaluation
open scoped Matrix

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

/-- Four-dimensional flat space with a timelike direction. The existence
of a three-dimensional spacelike tangent plane then fixes the signature. -/
structure Minkowski (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] extends FlatForm L where
  dimension : Module.finrank ℝ L = 4
  timelike : ∃ a, B a a < 0

/-- An isometric parametrization on an open subset. Since the induced
metric is positive definite, the differential is injective there. -/
structure Immersion (b : Metric I M) (t : ℝ) (η : Minkowski L) where
  U : Set M
  open_U : IsOpen U
  x : M → L
  smooth : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ,L) ∞ x y
  isometry : ∀ y ∈ U, ∀ v w, η.B (mvfderiv I x y v) (mvfderiv I x y w) = b.g t y v w

/-- The slice-by-slice local isometric embeddability assumption in §6. -/
def LocallyEmbeddable (b : Metric I M) (η : Minkowski L) : Prop :=
  ∀ t ∈ Ioo 0 b.T, ∀ y, ∃ d : Immersion b t η, y ∈ d.U

namespace Immersion

variable {b : Metric I M} {t : ℝ} {η : Minkowski L} (d : Immersion b t η) {y : M}

/-- Tangent image of a spatial field. -/
def push (X : ∀ z : M, TangentSpace I z) (z : M) : L := mvfderiv I d.x z (X z)

/-- Tangential projection, written as an intrinsic vector. -/
def pull (y : M) : L →ₗ[ℝ] TangentSpace I y where
  toFun := fun a => (b.g t y).inverse ((η.B a).comp (mvfderiv I d.x y))
  map_add' := by
    intro a w
    rw [map_add, ContinuousLinearMap.add_comp, map_add]
  map_smul' := by
    intro r a
    rw [map_smul, ContinuousLinearMap.smul_comp, map_smul, RingHom.id_apply]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
lemma push_smooth (hy : y ∈ d.U) {X : ∀ z : M, TangentSpace I z}
    (hX : ContMDiffAt I I.tangent ∞ (fun z => TotalSpace.mk' E z (X z)) y) :
    ContMDiffAt I 𝓘(ℝ,L) ∞ (d.push X) y :=
  ((d.smooth y hy).contMDiffAt_mvfderiv_apply (m := ∞) (p := TotalSpace.mk' E y (X y))
    (by simp)).comp y hX

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
lemma push_md (hy : y ∈ d.U) {X : ∀ z : M, TangentSpace I z}
    (hX : MDifferentiableAt I I.tangent (fun z => TotalSpace.mk' E z (X z)) y) :
    MDifferentiableAt I 𝓘(ℝ,L) (d.push X) y :=
  (((d.smooth y hy).contMDiffAt_mvfderiv_apply (m := ∞) (p := TotalSpace.mk' E y (X y))
    (by simp)).mdifferentiableAt (by simp)).comp y hX

omit [FiniteDimensional ℝ L] in
lemma pull_pair (a : L) (v : TangentSpace I y) :
    b.g t y (d.pull y a) v = η.B a (mvfderiv I d.x y v) :=
  (b.g t).isStrong.apply_inverse_apply _ _ _

omit [FiniteDimensional ℝ L] in
lemma pull_push (hy : y ∈ d.U) (v : TangentSpace I y) :
    d.pull y (mvfderiv I d.x y v) = v := by
  apply sub_eq_zero.mp
  apply ((b.g t).nondegenerate y).1
  intro w
  change b.g t y (_ - v) w = 0
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, pull_pair, d.isometry y hy, sub_self]

omit [FiniteDimensional ℝ L] in
lemma pull_smooth (hy : y ∈ d.U) (a : L) :
    ContMDiffAt I I.tangent ∞ (fun z => TotalSpace.mk' E z (d.pull z a)) y := by
  let f := η.B a ∘ d.x
  have hf : ContMDiffAt I 𝓘(ℝ) (∞ + 1) f y := by
    simpa [f] using (η.B a).contMDiff.contMDiffAt.comp y (d.smooth y hy)
  have hc := (b.g t).isStrong.contMDiffAt_inverse_apply le_rfl
    (ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv (n := ∞) hf)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [d.open_U.mem_nhds hy] with z hz
  have he : mvfderiv I f z = (η.B a).comp (mvfderiv I d.x z) := by
    ext v
    exact (η.B a).mvfderiv_comp_apply ((d.smooth z hz).mdifferentiableAt (by simp)) v
  rw [he]
  rfl

/-- Subtract the tangent projection of a fixed vector. -/
def normalPart (a : L) (z : M) : L := a - mvfderiv I d.x z (d.pull z a)

omit [FiniteDimensional ℝ L] in
lemma normalPart_ortho (hy : y ∈ d.U) (a : L) (v : TangentSpace I y) :
    η.B (d.normalPart a y) (mvfderiv I d.x y v) = 0 := by
  rw [normalPart, map_sub, FunLike.coe_sub, Pi.sub_apply, d.isometry y hy, pull_pair, sub_self]

omit [FiniteDimensional ℝ L] in
lemma normalPart_negative (ht : t ∈ Ioo 0 b.T) (hy : y ∈ d.U) {a : L} (ha : η.B a a < 0) :
    η.B (d.normalPart a y) (d.normalPart a y) < 0 := by
  have hp : 0 ≤ b.g t y (d.pull y a) (d.pull y a) := by
    by_cases h : d.pull y a = 0
    · simp [h]
    exact (b.pos t ht y _ h).le
  have h := d.normalPart_ortho hy a (d.pull y a)
  conv_lhs => rhs; rw [normalPart]
  rw [map_sub, h, sub_zero, normalPart, map_sub, FunLike.coe_sub, Pi.sub_apply,
    η.symm (mvfderiv I d.x y (d.pull y a)) a, ← d.pull_pair]
  linarith

/-- The projection of a differentiable ambient field is differentiable. -/
lemma pull_md (hy : y ∈ d.U) {Y : M → L} (hY : MDifferentiableAt I 𝓘(ℝ,L) Y y) :
    MDifferentiableAt I I.tangent (fun z => TotalSpace.mk' E z (d.pull z (Y z))) y := by
  let e := Module.finBasis ℝ L
  let l := fun i => (e.coord i).toContinuousLinearMap
  have he : (fun z => TotalSpace.mk' E z (d.pull z (Y z))) =
      fun z => TotalSpace.mk' E z (∑ i, l i (Y z) • d.pull z (e i)) := by
    funext z
    congr 1
    change d.pull z (Y z) = ∑ i, e.repr (Y z) i • d.pull z (e i)
    simpa only [map_sum, map_smul] using congrArg (d.pull z) (e.sum_repr (Y z)).symm
  rw [he]
  refine MDifferentiableAt.sum_section
    (t := fun i z => l i (Y z) • d.pull z (e i)) ?_
  intro i _
  have hi := ((l i).contMDiff (n := ∞) (Y y)).mdifferentiableAt (by simp)
  exact (hi.comp y hY).fun_smul_section ((d.pull_smooth hy _).mdifferentiableAt (by simp))

/-- A timelike normal of length one on the patch. -/
structure Normal (d : Immersion b t η) where
  ν : M → L
  smooth : ∀ y ∈ d.U, ContMDiffAt I 𝓘(ℝ,L) ∞ ν y
  unit : ∀ y ∈ d.U, η.B (ν y) (ν y) = -1
  ortho : ∀ y ∈ d.U, ∀ v, η.B (ν y) (mvfderiv I d.x y v) = 0

/-- The orthogonal projection of a fixed timelike vector never vanishes
on a spacelike hypersurface. Normalize it to obtain a smooth normal. -/
def normal (ht : t ∈ Ioo 0 b.T) : Normal d := by
  let a := Classical.choose η.timelike
  have ha : η.B a a < 0 := Classical.choose_spec η.timelike
  let N := d.normalPart a
  let r := fun z => -(η.B (N z) (N z))
  have hr (z : M) (hz : z ∈ d.U) : 0 < r z := neg_pos.mpr (d.normalPart_negative ht hz ha)
  refine ⟨fun z => (√(r z))⁻¹ • N z, ?_, ?_, ?_⟩
  · intro z hz
    have hn : ContMDiffAt I 𝓘(ℝ,L) ∞ N z :=
      contMDiffAt_const.sub (d.push_smooth hz (d.pull_smooth hz a))
    have hr' : ContMDiffAt I 𝓘(ℝ) ∞ r z :=
      (((η.B.contMDiff.contMDiffAt.comp z hn).clm_apply hn)).neg
    have hs : ContDiffAt ℝ ∞ (fun w : ℝ => (√w)⁻¹) (r z) :=
      (Real.contDiffAt_sqrt (hr z hz).ne').inv (Real.sqrt_pos.mpr (hr z hz)).ne'
    exact ((contMDiffAt_iff_contDiffAt.mpr hs).comp z hr').smul hn
  · intro z hz
    have he : η.B (N z) (N z) = -(r z) := (neg_neg _).symm
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hr z hz).le, he, mul_neg,
      inv_mul_cancel₀ (hr z hz).ne']
  · intro z hz v
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, d.normalPart_ortho hz a, smul_zero]

end Immersion

end HarnackFlows.CrossCurvature
