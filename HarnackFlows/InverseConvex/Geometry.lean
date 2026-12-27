import HarnackFlows.InverseConvex.Smooth
import HarnackFlows.Critical.PrincipalRadii

/-!
# Axially symmetric embeddings in normal coordinates

Writing $d$ for the axial component of a unit normal and $y=d^2$,
we recover the immersion from its support function. Its differential
acts on the tangent space by a scalar plus a term of rank at most one.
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

open FiberBundle

abbrev Sphere3 := Critical.Ellipsoid.S

structure Window where
  b : ℝ
  hb : 0 < b
  valid : ∀ t ∈ Ioo 0 b, ∀ y ∈ Icc (0:ℝ) 1,
    (t,y) ∈ good ∧ 0 < equatorial (t,y) ∧ 0 < meridional (t,y)
  start : ℝ
  stop : ℝ
  start_pos : 0 < start
  start_stop : start < stop
  stop_lt : stop < b

def radius (t d : ℝ) : ℝ := equatorial (t,d^2)
def axialCoeff (t d : ℝ) : ℝ := 2*d*sJet 1 (t,d^2)
def slope (x : Pt) : ℝ := 2*sJet 1 x + 4*x.2*sJet 2 x

theorem meridional_eq (x : Pt) :
    meridional x = equatorial x + slope x * (1 - x.2) := by
  unfold meridional equatorial meridianR deviation slope
  ring

theorem d_jet (j : ℕ) {t d : ℝ} (h : (t,d^2) ∈ good) :
    HasDerivAt (fun a => sJet j (t,a^2)) (sJet (j+1) (t,d^2) * (2*d)) d := by
  simpa [Function.comp_def] using
    (S_dy j h.1).comp d (hasDerivAt_pow 2 d)

theorem d_radius {t d : ℝ} (h : (t,d^2) ∈ good) :
    HasDerivAt (radius t) (-d * slope (t,d^2)) d := by
  convert! (d_jet 0 h).sub (((hasDerivAt_pow 2 d).const_mul 2).mul (d_jet 1 h)) using 1
  unfold slope
  norm_num
  ring

theorem d_axialCoeff {t d : ℝ} (h : (t,d^2) ∈ good) :
    HasDerivAt (axialCoeff t) (slope (t,d^2)) d := by
  convert! ((hasDerivAt_id' d).const_mul 2).mul (d_jet 1 h) using 1
  unfold slope
  norm_num
  ring

def height (t d : ℝ) := radius t d * d + axialCoeff t d

theorem d_height {t d : ℝ} (h : (t,d^2) ∈ good) :
    HasDerivAt (height t) (meridional (t,d^2)) d := by
  convert! ((d_radius h).mul (hasDerivAt_id' d)).add (d_axialCoeff h) using 1
  rw [meridional_eq]
  unfold radius
  ring

theorem height_mono {d : Window} {t : ℝ} (ht : t ∈ Ioo 0 d.b) :
    StrictMonoOn (height t) (Icc (-1) 1) := by
  have hc (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) := d.valid t ht (a^2)
    ⟨sq_nonneg _,by nlinarith [ha.1,ha.2]⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun a ha => (d_height (hc a ha).1).continuousAt.continuousWithinAt) ?_
  intro a ha
  have h := hc a (interior_subset ha)
  exact (d_height h.1).deriv.symm ▸ h.2.2

def image (p : Sphere3 × ℝ) : V :=
  radius p.2 (z p.1) • (p.1 : V) + axialCoeff p.2 (z p.1) • axis

theorem support_eq (v : Sphere3) (t : ℝ) : ⟪(v : V), image (v,t)⟫ = sJet 0 (t,y v) := by
  rw [image, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    unit, real_inner_comm (x := axis)]
  unfold radius equatorial parallelR axialCoeff y z
  ring

theorem height_eq (v : Sphere3) (t : ℝ) : ⟪axis, image (v,t)⟫ = height t (z v) := by
  rw [image, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, axis_norm, one_pow, mul_one]
  rfl

theorem image_injective {d : Window} {t : ℝ} (ht : t ∈ Ioo 0 d.b) :
    Injective (fun v => image (v,t)) := by
  intro v w he
  have hz (a : Sphere3) : z a ∈ Icc (-1) 1 := by
    have hh := abs_real_inner_le_norm axis (a : V)
    rw [axis_norm,normal_norm,one_mul] at hh
    exact abs_le.mp hh
  have hh : z v = z w := by
    refine (height_mono ht).injOn (hz v) (hz w) ?_
    rw [← height_eq, ← height_eq]
    exact congrArg (inner ℝ axis) he
  change radius t (z v) • (v : V) + axialCoeff t (z v) • axis =
    radius t (z w) • (w : V) + axialCoeff t (z w) • axis at he
  rw [hh] at he
  have hp : 0 < radius t (z w) := (d.valid t ht (y w) (bounds w)).2.1
  exact Subtype.ext (smul_right_injective V hp.ne' (add_right_cancel he))

theorem y_sm : ContMDiff I 𝓘(ℝ) ∞ y := by
  unfold y
  simp only [pow_two]
  exact z_sm.mul z_sm

theorem image_sm {p : Sphere3 × ℝ} (hp : (p.2,y p.1) ∈ good) :
    ContMDiffAt J 𝓘(ℝ,V) ∞ image p := by
  have h₀ := S_smooth 0 hp
  have h₁ := S_smooth 1 hp
  have hr : ContDiffAt ℝ ∞ equatorial (p.2,y p.1) := by
    unfold equatorial parallelR
    fun_prop
  have hc : ContMDiff J 𝓘(ℝ,Pt) ∞ (fun q : Sphere3 × ℝ => (q.2,y q.1)) :=
    contMDiff_snd.prodMk_space (y_sm.comp contMDiff_fst)
  have he := hr.contMDiffAt.comp p (hc p)
  have hz : ContMDiff J 𝓘(ℝ) ∞ (fun q : Sphere3 × ℝ => 2 * z q.1) :=
    contMDiff_const.mul (z_sm.comp contMDiff_fst)
  have hl := (hz p).mul (h₁.contMDiffAt.comp p (hc p))
  exact (he.smul ((coe_smooth.comp contMDiff_fst) p)).add (hl.smul contMDiffAt_const)

theorem image_embedded {d : Window} {t : ℝ} (ht : t ∈ Ioo 0 d.b) :
    IsEmbedding (fun v => image (v,t)) := by
  have hc : Continuous (fun v => image (v,t)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (image_sm (p := (v,t)) (d.valid t ht (y v) (bounds v)).1).continuousAt.comp (f := fun a => (a,t))
        (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (hc.isClosedEmbedding (image_injective ht)).isEmbedding

def radiusOp (t : ℝ) (v : Sphere3) (u : V) : V :=
  equatorial (t,y v) • u + (slope (t,y v) * ⟪axis,u⟫) • A v

theorem radius_orth (t : ℝ) (v : Sphere3) (w : TangentSpace I v) :
    ⟪(v : V),radiusOp t v (incl v w)⟫ = 0 := by
  simp [radiusOp, inner_add_right, real_inner_smul_right, incl_orth, normal_A]

theorem radius_horizontal (t : ℝ) (v : Sphere3) {u : V} (hu : ⟪axis,u⟫ = 0) :
    radiusOp t v u = equatorial (t,y v) • u := by simp [radiusOp,hu]

theorem radius_axis (t : ℝ) (v : Sphere3) (u : V) :
    ⟪axis,radiusOp t v u⟫ = meridional (t,y v) * ⟪axis,u⟫ := by
  rw [radiusOp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    axis_A, meridional_eq]
  ring

theorem radius_pos {d : Window} {t : ℝ} (ht : t ∈ Ioo 0 d.b)
    (v : Sphere3) {w : TangentSpace I v} (hw : w ≠ 0) :
    0 < ⟪incl v w, radiusOp t v (incl v w)⟫ := by
  have hn := real_inner_self_pos.mpr (incl_ne v hw)
  have he : ⟪incl v w,A v⟫ = ⟪axis,incl v w⟫ := (real_inner_comm _ _).trans (incl_A v w)
  rw [radiusOp, inner_add_right, real_inner_smul_right, real_inner_smul_right, he, mul_assoc]
  have hr := (d.valid t ht (y v) (bounds v)).2
  rcases le_total 0 (slope (t,y v)) with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos hr.1 hn) (mul_nonneg h (mul_self_nonneg _))
  · have hc := real_inner_mul_inner_self_le (A v) (incl v w)
    have ha : ⟪A v,A v⟫ = 1 - y v := by
      conv_lhs => lhs; rw [A]
      rw [inner_sub_left, real_inner_smul_left, normal_A, axis_A, mul_zero, sub_zero]
    rw [incl_A,ha] at hc
    have hm := mul_pos hr.2 hn
    rw [meridional_eq] at hm
    exact hm.trans_le (by
      rw [add_mul,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hc h))

theorem radius_ne {d : Window} {t : ℝ} (ht : t ∈ Ioo 0 d.b)
    (v : Sphere3) {w : TangentSpace I v} (hw : w ≠ 0) :
    radiusOp t v (incl v w) ≠ 0 := by
  intro he
  have hh := radius_pos ht v hw
  rw [he, inner_zero_right] at hh
  exact lt_irrefl _ hh

theorem image_slice {t : ℝ} (v : Sphere3) (h : (t,y v) ∈ good) (w : TangentSpace I v) :
    mvfderiv I (fun b => image (b,t)) v w = radiusOp t v (incl v w) := by
  have hz := (z_sm v).mdifferentiableAt (by simp)
  have hr := d_radius (d := z v) h
  have ha := d_axialCoeff (d := z v) h
  have hc : MDifferentiableAt I 𝓘(ℝ,V) (fun _ : Sphere3 => axis) v := mdifferentiableAt_const
  have hv := (coe_smooth v).mdifferentiableAt (by simp)
  have hdr := hr.differentiableAt.mdifferentiableAt.comp v hz
  have hda := ha.differentiableAt.mdifferentiableAt.comp v hz
  have er : mvfderiv I (radius t ∘ z) v w = ⟪axis,incl v w⟫ * (-z v * slope (t,y v)) := by
    rw [mvfderiv_comp_apply_of_differentiableAt hr.differentiableAt hz,
      hr.hasFDerivAt.fderiv, z_deriv]
    rfl
  have ea : mvfderiv I (axialCoeff t ∘ z) v w = ⟪axis,incl v w⟫ * slope (t,y v) := by
    rw [mvfderiv_comp_apply_of_differentiableAt ha.differentiableAt hz,
      ha.hasFDerivAt.fderiv, z_deriv]
    rfl
  change mvfderiv I ((radius t ∘ z) • ((↑) : Sphere3 → V) +
    (axialCoeff t ∘ z) • (fun _ : Sphere3 => axis)) v w = _
  rw [mvfderiv_add (hdr.smul hv) (hda.smul hc), mvfderiv_smul hdr hv,
    mvfderiv_smul hda hc, mvfderiv_const, smul_zero, zero_add]
  change equatorial (t,y v) • incl v w + mvfderiv I (radius t ∘ z) v w • (v : V) +
    mvfderiv I (axialCoeff t ∘ z) v w • axis = _
  rw [er, ea, radiusOp, A]
  module

def normalField (p : Sphere3 × ℝ) : TangentSpace 𝓘(ℝ,V) (image p) := (p.1 : V)

theorem normalField_sm {p : Sphere3 × ℝ} (hp : (p.2,y p.1) ∈ good) : ContMDiffAt J 𝓘(ℝ,V).tangent ∞
    (fun p => TotalSpace.mk' V (image p) (normalField p)) p := by
  apply (contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ,V)) (E := TangentSpace 𝓘(ℝ,V))).mpr
  refine ⟨image_sm hp, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact (coe_smooth.comp contMDiff_fst) p

theorem image_space (p : Sphere3 × ℝ) (hp : (p.2,y p.1) ∈ good) (w : TangentSpace I p.1) :
    mfderiv J 𝓘(ℝ,V) image p (w,(0:ℝ)) = radiusOp p.2 p.1 (incl p.1 w) := by
  change mvfderiv J image p (w,(0:ℝ)) = _
  refine (((image_sm hp).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
    (v := (w,(0:ℝ))) rfl).trans ?_
  exact image_slice _ hp _

theorem normal_space (p : Sphere3 × ℝ) (hp : (p.2,y p.1) ∈ good) (w : TangentSpace I p.1) :
    (FlatForm.euclidean V).metric.leviCivitaConnection.alongMap J image normalField p (w,(0:ℝ)) =
    incl p.1 w := by
  refine ((FlatForm.euclidean V).along ((normalField_sm hp).mdifferentiableAt (by simp))
    (w,(0:ℝ))).trans ?_
  change mvfderiv J (fun q : Sphere3 × ℝ => (q.1 : V)) p (w,(0:ℝ)) = _
  have h : ContMDiff J 𝓘(ℝ,V) ∞ (fun q : Sphere3 × ℝ => (q.1 : V)) := coe_smooth.comp contMDiff_fst
  exact ((h p).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_snd_eq_zero
    (v := (w,(0:ℝ))) rfl

theorem normal_time (p : Sphere3 × ℝ) (hp : (p.2,y p.1) ∈ good) :
    (FlatForm.euclidean V).metric.leviCivitaConnection.alongMap J image normalField p (dtField I p) = 0 := by
  refine ((FlatForm.euclidean V).along ((normalField_sm hp).mdifferentiableAt (by simp))
    (dtField I p)).trans ?_
  have h : ContMDiff J 𝓘(ℝ,V) ∞ (fun q : Sphere3 × ℝ => (q.1 : V)) := coe_smooth.comp contMDiff_fst
  refine (((h p).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_fst_eq_zero
    (v := dtField I p) rfl).trans ?_
  change mvfderiv 𝓘(ℝ) (fun _ : ℝ => (p.1 : V)) p.2 1 = (0 : V)
  rw [mvfderiv_const]
  rfl

theorem velocity (v : Sphere3) (t : ℝ) (h : (t,y v) ∈ good) :
    -⟪mvfderiv J image (v,t) (dtField I (v,t)),(v : V)⟫ = -G 0 (t,y v) := by
  rw [real_inner_comm]
  let B := innerSL ℝ (v : V)
  have he : (fun d => (B ∘ image) (v,d)) = fun d => sJet 0 (d,y v) := funext (support_eq v)
  have hd := (image_sm (p := (v,t)) h).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt J 𝓘(ℝ) (B ∘ image) (v,t) :=
    B.differentiableAt.mdifferentiableAt.comp _ hd
  change -B (mvfderiv J image (v,t) (dtField I (v,t))) = _
  rw [← B.mvfderiv_comp_apply hd, mvfderiv_prod_dtField I hc, he, (S_dt 0 h.1).deriv]

theorem Window.point (d : Window) (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 d.b) :
    (t,y v) ∈ good := (d.valid t ht (y v) (bounds v)).1

def D (d : Window) : Hypersurface I Sphere3 g where
  codim := by simp [V]
  T := d.b
  hT := d.hb
  σ := 1
  hσ := one_pow _
  x := image
  hx_sm p hp := image_sm (d.point p.1 hp)
  ν := normalField
  hν_sm p hp := normalField_sm (d.point p.1 hp)
  hν_unit p _ := unit p.1
  hν_orth p hp w := by
    exact (congrArg (inner ℝ (p.1 : V)) (image_space p (d.point p.1 hp) w)).trans
      (radius_orth p.2 p.1 w)
  spacelike p hp w hw := by
    have h : mvfderiv J image p (w,(0:ℝ)) ≠ 0 :=
      (image_space p (d.point p.1 hp) w).trans_ne (radius_ne (d := d) hp p.1 hw)
    exact real_inner_self_pos.mpr h
  hh_pos p hp w hw := by
    have hh := d.point p.1 hp
    have hd := congrArg₂ (inner ℝ (E := V)) (normal_space p hh w) (image_space p hh w)
    exact lt_of_lt_of_eq (radius_pos (d := d) hp p.1 hw) hd.symm

theorem fixed (d : Window) : (D d).FixedNormal := fun p hp => normal_time p (d.point p.1 hp)

theorem speed_scalar (d : Window) (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 d.b) :
    (D d).f v t = -G 0 (t,y v) := velocity v t (d.point v ht)

theorem derivative (d : Window) (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 d.b)
    (w : TangentSpace I v) :
    ((D d).dx (v,t) w : V) = radiusOp t v (incl v w) := image_space (v,t) (d.point v ht) w

theorem W_apply (d : Window) (v : Sphere3) {t : ℝ} (ht : t ∈ Ioo 0 d.b)
    (w : TangentSpace I v) :
    ((D d).dx (v,t) ((D d).W (v,t) w) : V) = incl v w :=
  ((D d).derivative_eq_W (q := (v,t)) ht w).symm.trans (normal_space (v,t) (d.point v ht) w)

end HarnackFlows.InverseConvex.Axial

