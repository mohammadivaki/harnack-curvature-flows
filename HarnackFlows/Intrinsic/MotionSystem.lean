import HarnackFlows.Intrinsic.MotionODE

/-!
# Transport equations on the cylinder

In a fixed coordinate frame the unknowns are a finite list of ambient
vectors. Every scalar component belongs to the ring of the patch.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

namespace Patch

variable (c : Patch I M) {T s t : ℝ} {x : M}

def system (C : ι → ι → c.Ring T) (x : M) (t : ℝ) (z : ι → F) (i : ι) :=
  ∑ j, c.raw T (C i j) (x,t) • z j

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
theorem system_smooth (C : ι → ι → c.Ring T) :
    Motion.SmoothOn I (c.system (F := F) C) c.U T := by
  intro x hx t ht z
  refine contMDiffAt_pi_module_iff.mpr fun i => ?_
  refine ContMDiffAt.sum (f := fun j (p : M × ℝ × (ι → F)) =>
    c.raw T (C i j) (p.1,p.2.1) • p.2.2 j) fun j _ => ?_
  have hα : ContMDiffAt (I.prod (𝓘(ℝ).prod 𝓘(ℝ,ι → F))) 𝓘(ℝ) ∞
      (fun p : M × ℝ × (ι → F) => c.raw T (C i j) (p.1,p.2.1)) (x,t,z) :=
    (c.raw_smooth T (C i j) (p := (x,t)) ⟨hx,ht⟩).comp _ (f := fun p : M × ℝ × (ι → F) => (p.1,p.2.1))
      (contMDiffAt_fst.prodMk (contMDiffAt_fst.comp _ contMDiffAt_snd))
  apply hα.smul
  · exact contMDiffAt_pi_module_iff.mp
      (show ContMDiffAt (I.prod (𝓘(ℝ).prod 𝓘(ℝ,ι → F))) 𝓘(ℝ,ι → F) ∞
        (fun p : M × ℝ × (ι → F) => p.2.2) (x,t,z) from
          contMDiffAt_snd.comp _ contMDiffAt_snd) j

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
theorem homogeneous (C : ι → ι → c.Ring T) (x : M) (t : ℝ) :
    Motion.Homogeneous (c.system (F := F) C x t) := by
  intro r z
  funext i
  simp only [system, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

structure Solution (C : ι → ι → c.Ring T) (z : ι → M → F) (s : ℝ) where
  val : ι → M × ℝ → F
  smooth : ∀ i p, p ∈ c.domain T → ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,F) ∞ (val i) p
  start : ∀ i x, x ∈ c.U → val i (x,s) = z i x
  deriv : ∀ i x (hx : x ∈ c.U) t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun u => val i (x,u))
      (∑ j, c.atPoint T ⟨(x,t),hx,ht⟩ (C i j) • val j (x,t)) t

def transport (C : ι → ι → c.Ring T) (z : ι → M → F)
    (hz : ∀ i x, x ∈ c.U → ContMDiffAt I 𝓘(ℝ,F) ∞ (z i) x) (hs : s ∈ Ioo 0 T) :
    c.Solution C z s := by
  let Z := fun x j => z j x
  have H (x : M) (hx : x ∈ c.U) (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    Motion.solve_spec (c.system_smooth (F := F) C) c.open_U
      (c.homogeneous C) hx (z := Z) (contMDiffAt_pi_module_iff.mpr (fun j => hz j x hx)) hs ht
  refine ⟨fun i p => Motion.solve (c.system C) Z s p i, ?_, ?_, ?_⟩
  · intro i p hp
    exact contMDiffAt_pi_module_iff.mp (H _ hp.1 _ hp.2).1 i
  · intro i x hx
    exact congrFun (H x hx s hs).2.2 i
  · intro i x hx t ht
    have h := hasDerivAt_pi.mp (H x hx t ht).2.1 i
    simp only [system, c.raw_eq T _ (p := (x,t)) ⟨hx,ht⟩] at h
    exact h

omit [BoundarylessManifold I M] in
theorem sys_zero (C : ι → ι → c.Ring T) (Y : ι → c.Ring T)
    (hd : ∀ i, (c.directions T).time (Y i) = ∑ j, C i j * Y j)
    (hs : s ∈ Ioo 0 T)
    (h₀ : ∀ x (hx : x ∈ c.U) i, c.atPoint T ⟨(x,s),hx,hs⟩ (Y i) = 0) :
    ∀ i, Y i = 0 := by
  intro i
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  let y := fun u j => c.raw T (Y j) (x,u)
  have hy : ∀ u ∈ Ioo 0 T, HasDerivAt y (c.system C x u (y u)) u := by
    intro u hu
    refine hasDerivAt_pi.mpr fun j => ?_
    have ha := ((c.raw_smooth T (Y j) (p := (x,u)) ⟨hx,hu⟩).comp u
      (f := fun v : ℝ => (x,v)) (contMDiffAt_const.prodMk contMDiffAt_id))
    have hb := (mdifferentiableAt_iff_differentiableAt.mp
      (ha.mdifferentiableAt (by simp))).hasDerivAt
    have he := c.time_eval T (Y j) ⟨(x,u),hx,hu⟩
    rw [hd j, map_sum] at he
    convert! hb using 1
    refine Eq.trans ?_ he
    simp only [system,y,map_mul,smul_eq_mul,c.raw_eq T _ (p := (x,u)) ⟨hx,hu⟩]
  have hz : ∀ u ∈ Ioo 0 T, HasDerivAt (fun _ => (0 : ι → ℝ)) (c.system C x u 0) u := by
    intro u _
    have hzero : c.system (F := ℝ) C x u 0 = 0 := by ext; simp [system]
    rw [hzero]
    exact hasDerivAt_const _ _
  have hys : y s = 0 := by
    funext j
    rw [show y s j = _ from c.raw_eq T (Y j) (p := (x,s)) ⟨hx,hs⟩, h₀ x hx j]
    rfl
  have h := congrFun (Motion.unique (c.system_smooth C) c.open_U hx hs ht hy hz hys) i
  rw [show y t i = _ from c.raw_eq T (Y i) (p := (x,t)) ⟨hx,ht⟩] at h
  exact h

namespace Solution

variable {c} {C : ι → ι → c.Ring T} {z : ι → M → F} (w : c.Solution C z s)

def row (l : F →L[ℝ] ℝ) (i : ι) : c.Ring T :=
  c.ofFun T (l ∘ w.val i) fun p hp => l.contMDiff.contMDiffAt.comp p (w.smooth i p hp)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
lemma row_eval (l : F →L[ℝ] ℝ) (i : ι) (p : c.domain T) :
    c.atPoint T p (w.row l i) = l (w.val i p.val) := rfl

omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F] in
lemma row_time (l : F →L[ℝ] ℝ) (i : ι) :
    (c.directions T).time (w.row l i) = ∑ j, C i j * w.row l j := by
  apply c.ring_ext
  rintro ⟨⟨x,t⟩,hx,ht⟩
  have he : (fun r => c.raw T (w.row l i) (x,r)) =ᶠ[𝓝 t]
      (fun r => l (w.val i (x,r))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact c.raw_eq T (w.row l i) (p := (x,r)) ⟨hx,hr⟩
  have hd := l.hasFDerivAt.comp_hasDerivAt t (w.deriv i x hx t ht)
  rw [c.time_eval,he.deriv_eq]
  rw [show _root_.deriv (fun r => l (w.val i (x,r))) t = _ from hd.deriv]
  simp only [map_sum,map_mul,row_eval,map_smul,smul_eq_mul]

end Solution

end Patch

end HarnackFlows.CrossCurvature
