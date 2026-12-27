import HarnackFlows.InverseConvex.AxialRadii
import HarnackFlows.InverseConvex.Ratio

/-!
# The inverse convex flow in the parametrization (1.1)

We restrict the solution to a closed interval of positive times and
evaluate the weight on the fixed unit normal. The speed law holds in
every orthonormal principal frame, including at the two poles.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.InverseConvex.Axial

open Critical.Ellipsoid

local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "sJet" => HarnackFlows.InverseConvex.S

def weight : UnitWeight g :=
  (FlatForm.euclidean V).directionWeight (fun v => ψ (⟪axis,v⟫^2))
    (fun _ _ => ψ_pos (sq_nonneg _)) (by
      intro v _
      refine ⟨fun w => ψ (⟪axis,w⟫^2), ?_, Eventually.of_forall fun _ _ => rfl⟩
      have hu : ContDiffAt ℝ ∞ (fun w : V => ⟪axis,w⟫) v :=
        (innerSL ℝ axis).contDiff.contDiffAt
      unfold ψ
      fun_prop)

def parallelWeight : ParallelWeight g := weight.toParallelWeight

variable (d : Window)

theorem regular : (D d).RegularSpeed := by
  intro v t ht
  rw [speed_scalar d v ht]
  exact neg_ne_zero.mpr (G_pos (d.point v ht) (bounds v).1).ne'

def slab : TimeClamp 0 d.start d.stop (D d).T :=
  Classical.choice (TimeClamp.nonempty d.start_pos d.start_stop.le d.stop_lt)

def flow := (D d).asFlow (fixed d) (regular d) (slab d) d.start_stop

theorem flow_T : (flow d).T = d.stop - d.start := rfl

theorem flow_embedded (t : ℝ) : IsEmbedding (fun v => (flow d).x (v,t)) :=
  image_embedded (d := d) ((slab d).mem _)

theorem flow_f (v : Sphere3) (t : ℝ) :
    (flow d).f v t = -G 0 ((slab d).time (d.start + t),y v) :=
  speed_scalar d v ((slab d).mem _)

theorem time_mem {t : ℝ} (ht : t ∈ Ioo 0 (flow d).T) : d.start + t ∈ Ioo 0 d.b := by
  have ha : t < d.stop - d.start := ht.2
  exact ⟨add_pos d.start_pos ht.1, by linarith [d.stop_lt]⟩

theorem flow_u (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 (flow d).T) :
    (flow d).u v t = deriv (fun s => G 0 (s,y v)) (d.start + t) / G 0 (d.start+t,y v) := by
  have hc : t ∈ Icc 0 (d.stop-d.start) := ⟨ht.1.le,ht.2.le⟩
  have hd : deriv ((flow d).f v) t = deriv ((D d).f v) (d.start+t) :=
    ((D d).toInterior (regular d)).onSlab_deriv (slab d) d.start_stop v hc
  have hf : (flow d).f v t = (D d).f v (d.start+t) :=
    ((D d).toInterior (regular d)).onSlab_f (slab d) d.start_stop v hc
  have hm := time_mem d ht
  have he : (D d).f v =ᶠ[𝓝 (d.start+t)] -(fun s => G 0 (s,y v)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs using speed_scalar d v hs
  rw [NormalStaticFlow.u, hd, hf, he.deriv_eq, deriv.neg, speed_scalar d v hm, neg_div_neg_eq]

theorem flow_ratio (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 (flow d).T) :
    (flow d).u v t = u (d.start+t,y v) := by
  have hp := d.point v (time_mem d ht)
  rw [flow_u d v ht, (G_time hp).deriv]
  exact mul_div_cancel_left₀ _ (G_pos hp (bounds v).1).ne'

theorem flow_weight (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 (flow d).T) :
    (flow d).normalWeight parallelWeight t v =
      weight.value ⟨(flow d).x (v,t), (flow d).ν (v,t)⟩ := by
  apply weight.value_eq
  unfold Transport.UnitVector
  rw [(flow d).hν_unit (v,t) ht]
  exact abs_one

theorem weight_eq (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 (flow d).T) :
    (flow d).normalWeight parallelWeight t v = ψ (y v) := flow_weight d v ht

theorem flow_law :
    (flow d).SpeedLaw speed (-1) (fun _ => 1) (fun _ => 0) parallelWeight := by
  refine ⟨by simp, fun _ h => speed_pos h, fun _ h => speed_mono h,
    fun _ h _ hc => speed_hom h hc, by norm_num, fun _ _ => contDiffAt_const,
    fun _ _ => one_pos, ?_, ?_⟩
  · intro v t ht
    rw [weight_eq d v ht]
    exact ψ_pos (bounds v).1
  intro v t ht e κ ho hw
  let t' := (slab d).time (d.start + t)
  have he (i : Fin 3) : (D d).W (v,t') (e i) = κ i • e i :=
    (((D d).toInterior (regular d)).onSlab_shape (slab d) d.start_stop (v,t) (e i)).symm.trans (hw i)
  have hf : (flow d).f v t = -(ψ (y v) * (speed.Φ κ)⁻¹) :=
    speed_eq_principal e κ (d := d) (t := t') ((slab d).mem _) ho he
  rw [hf, weight_eq d v ht, realSgn_neg_of_neg (by norm_num), Real.rpow_neg_one]
  ring

end HarnackFlows.InverseConvex.Axial

