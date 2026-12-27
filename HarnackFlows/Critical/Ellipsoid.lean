import HarnackFlows.Critical.Parametrization
import HarnackFlows.Geometry.FixedNormal

/-!
# The strictly convex solution in the parametrization (1.1)

The unit normal is fixed in time. The first and second fundamental forms
are positive definite because the radius operator is positive definite.
-/

open Bundle CovariantDerivative Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HarnackFlows.Critical

namespace Ellipsoid

open Profile

local notation "I" => 𝓡 3
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

abbrev g := (FlatForm.euclidean V).metric

/-- The family is smooth for all time. We shall use a bounded interval
on which the eccentricity lies in the range from `Profile.ratio_bounds`. -/
def D : Hypersurface I S g where
  codim := by simp [V]
  T := t₂ + 2
  hT := by linarith [t₂_pos]
  σ := 1
  hσ := one_pow _
  x := X
  hx_sm p _ := X_sm p
  ν := normal
  hν_sm p _ := normal_sm p
  hν_unit p _ := unit p.1
  hν_orth p _ w := by
    exact (congrArg (inner ℝ (p.1 : V)) (X_space p w)).trans (radii_orth p.2 p.1 w)
  spacelike p _ w hw := by
    have h : mvfderiv J X p (w,(0:ℝ)) ≠ 0 := (X_space p w).trans_ne (radii_ne p.2 p.1 hw)
    exact real_inner_self_pos.mpr h
  hh_pos p _ w hw := by
    have hd := congrArg₂ (inner ℝ (E := V)) (normal_space p w) (X_space p w)
    exact lt_of_lt_of_eq (radii_pos p.2 p.1 hw) hd.symm

theorem fixed : D.FixedNormal := fun p _ => normal_time p

theorem speed_scalar (v : S) (t : ℝ) : D.f v t = f t (y v) := velocity v t

theorem regular : D.RegularSpeed := by
  intro v t _
  rw [speed_scalar]
  exact (f_neg t (bounds v)).ne

theorem axis_orth (v : S) (t : ℝ) (w : TangentSpace I v) :
    ⟪axis,(D.dx (v,t) w : V)⟫ = r t (y v) * ratio t (y v) * ⟪axis,incl v w⟫ :=
  (congrArg (inner ℝ axis) (X_space (v,t) w)).trans (radii_axis _ _ _)

theorem derivative (v : S) (t : ℝ) (w : TangentSpace I v) :
    (D.dx (v,t) w : V) = radii t v (incl v w) := X_space (v,t) w

theorem W_apply (v : S) {t : ℝ} (ht : t ∈ Ioo 0 D.T) (w : TangentSpace I v) :
    (D.dx (v,t) (D.W (v,t) w) : V) = incl v w :=
  (D.derivative_eq_W (q := (v,t)) ht w).symm.trans (normal_space (v,t) w)

def start : ℝ := t₁ / 2

def stop : ℝ := t₂ + 1

theorem start_pos : 0 < start := half_pos t₁_pos

theorem start_lt : start < t₁ := half_lt_self t₁_pos

theorem stop_gt : t₂ < stop := lt_add_one _

theorem start_stop : start < stop := start_lt.trans (t₁_lt.trans stop_gt)

def slab : TimeClamp 0 start stop D.T :=
  Classical.choice (TimeClamp.nonempty start_pos start_stop.le
    (show stop < t₂ + 2 by unfold stop; linarith))

def flow := D.asFlow fixed regular slab start_stop

theorem flow_T : flow.T = stop - start := rfl

theorem flow_embedded (t : ℝ) : IsEmbedding (fun v => flow.x (v,t)) :=
  embedding (slab.time (start + t))

theorem flow_f (v : S) (t : ℝ) :
    flow.f v t = f (slab.time (start + t)) (y v) := speed_scalar _ _

theorem flow_u (v : S) (t : ℝ) (ht : t ∈ Ioo 0 flow.T) :
    flow.u v t = u (start+t) (y v) := by
  have hc : t ∈ Icc 0 (stop-start) := ⟨ht.1.le,ht.2.le⟩
  have hd : deriv (flow.f v) t = deriv (D.f v) (start+t) :=
    (D.toInterior regular).onSlab_deriv slab start_stop v hc
  have hf : flow.f v t = D.f v (start+t) :=
    (D.toInterior regular).onSlab_f slab start_stop v hc
  have he : D.f v = fun t => f t (y v) := funext (speed_scalar v)
  rw [NormalStaticFlow.u, hd, hf, he, (f_deriv (start+t) (bounds v)).deriv]
  exact mul_div_cancel_left₀ _ (f_neg (start+t) (bounds v)).ne

theorem flow_min (t : ℝ) (ht : t ∈ Ioo 0 flow.T) :
    (⨅ v : S, flow.u v t) = u (start+t) 0 := by
  have hl (v : S) : u (start+t) 0 ≤ flow.u v t := by
    rw [flow_u v t ht]
    exact u_min _ (bounds v)
  have he : flow.u equator t = u (start+t) 0 := by rw [flow_u _ _ ht, y_equator]
  have hb : BddBelow (range fun v : S => flow.u v t) :=
    ⟨u (start+t) 0, by rintro _ ⟨v,rfl⟩; exact hl v⟩
  let : Nonempty S := ⟨equator⟩
  exact le_antisymm ((ciInf_le hb equator).trans_eq he) (le_ciInf hl)

end Ellipsoid

end HarnackFlows.Critical
