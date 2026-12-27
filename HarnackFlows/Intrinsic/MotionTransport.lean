import HarnackFlows.Intrinsic.MotionFrame
import HarnackFlows.Intrinsic.MotionSystem
import HarnackFlows.Intrinsic.GaussCodazzi

/-!
# Propagation of the Gauss and Weingarten formulas

The discrepancy in each spatial equation satisfies the same linear
system as the frame. The discrepancies in the scalar products satisfy
the induced system on pairs of indices. Both vanish identically when
they vanish on one slice.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

open Motion

namespace Patch

variable (c : Patch I M) {T s t : ℝ} {x : M}

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma unit_field (i : Fin 3) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 T) :
    c.field T (unitVec i) t x = c.e i x := by
  rw [field_eval _ _ _ hx ht,frame_apply]
  simp [Evaluation.vec,unitVec,Pi.single_apply,apply_ite]

lemma initial_zero (a : c.Ring T) (hd : (c.directions T).time a = 0)
    (hs : s ∈ Ioo 0 T)
    (h₀ : ∀ x (hx : x ∈ c.U), c.atPoint T ⟨(x,s),hx,hs⟩ a = 0) : a = 0 := by
  exact c.sys_zero (fun _ _ : Unit => 0) (fun _ => a) (by simp [hd]) hs
    (fun x hx _ => h₀ x hx) ()

variable {c} {m : ChartFlow (c.Ring T)}

lemma gram_zero (m : ChartFlow (c.Ring T)) (hd : m.d = c.directions T)
    (Y : Idx → Idx → c.Ring T)
    (he : ∀ i j, m.d.time (Y i j) =
      (∑ k, m.components i k * Y k j) + (∑ k, m.components j k * Y i k))
    (hs : s ∈ Ioo 0 T)
    (h₀ : ∀ x (hx : x ∈ c.U) i j, c.atPoint T ⟨(x,s),hx,hs⟩ (Y i j) = 0) :
    ∀ i j, Y i j = 0 := by
  let C := fun (p q : Idx × Idx) =>
    (if q.2 = p.2 then m.components p.1 q.1 else 0) +
    (if q.1 = p.1 then m.components p.2 q.2 else 0)
  have hh : ∀ p : Idx × Idx, (c.directions T).time (Y p.1 p.2) =
      ∑ q, C p q * Y q.1 q.2 := by
    rintro ⟨i,j⟩
    rw [← hd, he]
    simp only [C,add_mul,Finset.sum_add_distrib,Fintype.sum_prod_type,ite_mul,zero_mul]
    rw [Finset.sum_comm (f := fun a b => if a = i then m.components j b * Y a b else 0)]
    simp
  exact fun i j => c.sys_zero C (fun p => Y p.1 p.2) hh hs
    (fun x hx p => h₀ x hx p.1 p.2) (i,j)

namespace Solution

variable {z : Option Idx → M → L} (w : c.Solution m.full z s)

def col (i : Idx) := w.val (some i)
def pos := w.val none

def component (l : L →L[ℝ] ℝ) (i : Idx) := w.row l (some i)

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma col_time (i : Idx) (hx : x ∈ c.U) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => w.col i (x,u))
      (∑ j, c.atPoint T ⟨(x,t),hx,ht⟩ (m.components i j) • w.col j (x,t)) t := by
  have hh := w.deriv (some i) x hx t ht
  rw [Fintype.sum_option] at hh
  simp only [ChartFlow.full,map_zero,zero_smul,zero_add] at hh
  exact hh

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma pos_time (hx : x ∈ c.U) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => w.pos (x,u))
      (c.atPoint T ⟨(x,t),hx,ht⟩ m.f • w.col none (x,t)) t := by
  have hh := w.deriv none x hx t ht
  rw [Fintype.sum_option,Fintype.sum_option] at hh
  simp [ChartFlow.full] at hh
  exact hh

omit [T2Space M] in
lemma component_evolves (hd : m.d = c.directions T) (l : L →L[ℝ] ℝ) :
    m.Evolves (w.component l) :=
  m.frame_row (w := w.row l) (fun i => by rw [hd]; exact w.row_time l i)

def spatial (l : L →L[ℝ] ℝ) (i : Fin 3) (j : Idx) :=
  m.error (unitVec i) (w.component l) (Motion.basis j)

def displacement (l : L →L[ℝ] ℝ) (i : Fin 3) :=
  m.d.along (unitVec i) (w.row l none) - w.component l (some i)

lemma spatial_zero (hd : m.d = c.directions T) (hs : s ∈ Ioo 0 T)
    (l : L →L[ℝ] ℝ) (i : Fin 3)
    (h₀ : ∀ x (hx : x ∈ c.U) j, c.atPoint T ⟨(x,s),hx,hs⟩ (w.spatial l i j) = 0) :
    ∀ j, w.spatial l i j = 0 := by
  apply c.sys_zero m.components (w.spatial l i) _ hs h₀
  rw [← hd]
  exact m.error_components _ (w.component_evolves hd l) i

lemma displacement_zero (hd : m.d = c.directions T) (hs : s ∈ Ioo 0 T)
    (l : L →L[ℝ] ℝ) (i : Fin 3) (he : w.spatial l i none = 0)
    (h₀ : ∀ x (hx : x ∈ c.U), c.atPoint T ⟨(x,s),hx,hs⟩ (w.displacement l i) = 0) :
    w.displacement l i = 0 := by
  apply c.initial_zero _ _ hs h₀
  rw [← hd]
  exact m.displacement _ (w.component_evolves hd l) i _
    (m.frame_velocity (w := w.row l) fun j => by rw [hd]; exact w.row_time _ _) he

def gram (B : L →L[ℝ] L →L[ℝ] ℝ) (i j : Idx) : c.Ring T :=
  c.ofFun T (fun q => B (w.col i q) (w.col j q)) fun p hp =>
    (B.contMDiff.contMDiffAt.comp p (w.smooth (some i) p hp)).clm_apply
      (w.smooth (some j) p hp)

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma gram_eval (B : L →L[ℝ] L →L[ℝ] ℝ) (i j : Idx) (p : c.domain T) :
    c.atPoint T p (w.gram B i j) = B (w.col i p.val) (w.col j p.val) := rfl

omit [T2Space M] in
lemma gram_time (B : L →L[ℝ] L →L[ℝ] ℝ) (i j : Idx) :
    (c.directions T).time (w.gram B i j) =
      (∑ k, m.components i k * w.gram B k j) + (∑ k, m.components j k * w.gram B i k) := by
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  have he := c.temporal_eq T (a := w.gram B i j) hx
    (f := fun u => B (w.col i (x,u)) (w.col j (x,u))) (fun _ _ => rfl) ht
  have h := (B.hasFDerivAt.comp_hasDerivAt t (w.col_time i hx ht)).clm_apply
    (w.col_time j hx ht)
  rw [c.time_eval,he.deriv_eq]
  rw [show _root_.deriv (fun u => B (w.col i (x,u)) (w.col j (x,u))) t = _ from h.deriv]
  simp only [comp_apply,map_add,map_sum,map_mul,map_smul,sum_apply,
    FunLike.coe_smul, Pi.smul_apply,smul_eq_mul,gram_eval]

lemma gram_eq (B : L →L[ℝ] L →L[ℝ] ℝ) (hd : m.d = c.directions T) (hs : s ∈ Ioo 0 T)
    (h₀ : ∀ x (hx : x ∈ c.U) i j, B (z (some i) x) (z (some j) x) =
      c.atPoint T ⟨(x,s),hx,hs⟩ (m.gamma (Motion.basis i) (Motion.basis j))) :
    ∀ i j, w.gram B i j = m.gamma (Motion.basis i) (Motion.basis j) := by
  let Y := fun i j => w.gram B i j - m.gamma (Motion.basis i) (Motion.basis j)
  have he : ∀ i j, m.d.time (Y i j) =
      (∑ k, m.components i k * Y k j) + (∑ k, m.components j k * Y i k) := by
    intro i j
    unfold Y
    rw [map_sub, m.gamma_time, hd,w.gram_time]
    simp only [mul_sub,Finset.sum_sub_distrib]
    abel
  intro i j
  apply sub_eq_zero.mp
  apply gram_zero m hd Y he hs _ i j
  intro x hx a b
  unfold Y
  rw [map_sub,gram_eval,col,col,w.start _ _ hx,w.start _ _ hx,h₀ x hx]
  exact sub_self _

end Solution

end Patch

end HarnackFlows.CrossCurvature
