import HarnackFlows.Geometry.FlowCalculus
import HarnackFlows.Intrinsic.PointEstimate
import HarnackFlows.Intrinsic.Minimum
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Coordinate patches for the intrinsic flow

Fix a commuting spatial frame on an open set. We use global smooth extensions
of the frame so that smoothness of a metric family may be tested on global
fields. Algebraic identities for functions on the patch use only values on the
patch.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- An open coordinate patch and its time-independent coordinate fields. -/
structure Patch (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  U : Set M
  open_U : IsOpen U
  e : Fin 3 → ∀ y : M, TangentSpace I y
  smooth : ∀ i, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (e i y))
  basis : ∀ y, y ∈ U → Module.Basis (Fin 3) ℝ (TangentSpace I y)
  basis_eq : ∀ y (hy : y ∈ U) i, basis y hy i = e i y
  commute : ∀ y ∈ U, ∀ i j, mlieBracket I (e i) (e j) y = 0

namespace Patch

omit [BoundarylessManifold I M] in
theorem exists_at (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (hd : Module.finrank ℝ E = 3) (x : M) : ∃ c : Patch I M, x ∈ c.U := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let b := Module.finBasisOfFinrankEq ℝ E hd
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have he : e.baseSet = (extChartAt I x).source := by
    rw [extChartAt_source, TangentBundle.trivializationAt_baseSet]
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) _
  obtain ⟨X,hX,hXe⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hx
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp
    (Filter.Eventually.and (e.open_baseSet.eventually_mem hx) hXe)
  refine ⟨⟨U,ho,X,hX,fun y hy => e.basisAt b (hU hy).1,?_,?_⟩,hxU⟩
  · intro y hy i
    rw [(hU hy).2 i, e.localFrame_apply_of_mem_baseSet b (hU hy).1]
  · intro y hy i j
    have hh (k : Fin 3) : X k =ᶠ[𝓝 y] e.localFrame b k := by
      filter_upwards [ho.mem_nhds hy] with z hz
      exact (hU hz).2 k
    rw [(hh i).mlieBracket_vectorField_eq (hh j)]
    exact mlieBracket_localFrame_trivializationAt b x (he ▸ (hU hy).1) i j

variable (c : Patch I M) (T : ℝ)

/-- The cylinder on which we use the patch. -/
def domain : Set (M × ℝ) := c.U ×ˢ Ioo 0 T

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma open_domain : IsOpen (c.domain T) := c.open_U.prod isOpen_Ioo

/-- Extend a function on the cylinder by zero. No regularity is required
at the boundary. -/
def extend (a : c.domain T → ℝ) (p : M × ℝ) : ℝ := by
  classical
  exact if h : p ∈ c.domain T then a ⟨p,h⟩ else 0

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma extend_eq (a : c.domain T → ℝ) {p : M × ℝ} (hp : p ∈ c.domain T) :
    c.extend T a p = a ⟨p,hp⟩ := by simp [extend, hp]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma extend_congr (a : c.domain T → ℝ) {f : M × ℝ → ℝ}
    (h : ∀ p : c.domain T, a p = f p) {p : M × ℝ} (hp : p ∈ c.domain T) :
    c.extend T a =ᶠ[𝓝 p] f := by
  filter_upwards [(c.open_domain T).mem_nhds hp] with y hy
  exact (c.extend_eq T a hy).trans (h ⟨y,hy⟩)

/-- Smooth scalar functions on an open space-time patch. -/
def functions : Subalgebra ℝ (c.domain T → ℝ) where
  carrier := {a | ∀ p ∈ c.domain T, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (c.extend T a) p}
  add_mem' := by
    intro a b ha hb p hp
    exact ((ha p hp).add (hb p hp)).congr_of_eventuallyEq
      (c.extend_congr T _ (fun y => by rw [Pi.add_apply, Pi.add_apply, c.extend_eq T a y.2,
        c.extend_eq T b y.2]) hp)
  mul_mem' := by
    intro a b ha hb p hp
    exact ((ha p hp).mul (hb p hp)).congr_of_eventuallyEq
      (c.extend_congr T _ (fun y => by rw [Pi.mul_apply, Pi.mul_apply, c.extend_eq T a y.2,
        c.extend_eq T b y.2]) hp)
  algebraMap_mem' := by
    intro r p hp
    exact (contMDiffAt_const (c := r)).congr_of_eventuallyEq
      (c.extend_congr T (fun _ => r) (f := fun _ => r) (fun _ => rfl) hp)

def Ring := ↥(c.functions T)

instance : CommRing (c.Ring T) := inferInstanceAs (CommRing ↥(c.functions T))

instance : Algebra ℝ (c.Ring T) := inferInstanceAs (Algebra ℝ ↥(c.functions T))

def toFunOn (a : c.Ring T) : c.domain T → ℝ := (show ↥(c.functions T) from a).val

/-- Evaluation at a point of the open patch. -/
def atPoint (p : c.domain T) : c.Ring T →ₐ[ℝ] ℝ where
  toFun := fun a => (c.toFunOn T a) p
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

/-- A representative of a scalar function on the ambient product. -/
def raw (a : c.Ring T) := c.extend T (c.toFunOn T a)

/-- Restrict a scalar function to the patch. -/
def ofFun (f : M × ℝ → ℝ)
    (hf : ∀ p ∈ c.domain T, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f p) : c.Ring T :=
  ⟨fun p => f p,fun p hp => (hf p hp).congr_of_eventuallyEq
    (c.extend_congr T _ (fun _ => rfl) hp)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma ring_ext {a b : c.Ring T} (h : ∀ p, c.atPoint T p a = c.atPoint T p b) : a = b :=
  Subtype.ext (α := c.domain T → ℝ) (p := fun x => x ∈ c.functions T) (funext h)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma raw_eq (a : c.Ring T) {p : M × ℝ} (hp : p ∈ c.domain T) :
    c.raw T a p = c.atPoint T ⟨p,hp⟩ a := c.extend_eq T (c.toFunOn T a) hp

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma raw_smooth (a : c.Ring T) {p : M × ℝ} (hp : p ∈ c.domain T) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (c.raw T a) p := (show ↥(c.functions T) from a).property p hp

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma raw_congr {a : c.Ring T} {f : M × ℝ → ℝ} (h : ∀ p, c.atPoint T p a = f p.val)
    {p : M × ℝ} (hp : p ∈ c.domain T) : c.raw T a =ᶠ[𝓝 p] f :=
  c.extend_congr T _ h hp

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
lemma atPoint_ofFun (p : c.domain T) (f : M × ℝ → ℝ) (hf) :
    c.atPoint T p (c.ofFun T f hf) = f p.val := rfl

end Patch

end HarnackFlows.CrossCurvature
