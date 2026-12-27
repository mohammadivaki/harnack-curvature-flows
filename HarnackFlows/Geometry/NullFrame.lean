import HarnackFlows.Geometry.QuadricMotion

/-!
# Two affine charts on the projective null cone

Fix two null vectors paired to −2. The common perpendicular has positive
definite metric. In its coordinates the change of chart is an inversion.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Null

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {b : FlatForm A}

structure Frame (b : FlatForm A) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  a : A
  d : A
  i : V →L[ℝ] A
  P : A →L[ℝ] V
  aa : b.B a a = 0
  dd : b.B d d = 0
  ad : b.B a d = -2
  ai : ∀ v, b.B a (i v) = 0
  di : ∀ v, b.B d (i v) = 0
  pos : ∀ v, v ≠ 0 → 0 < b.B (i v) (i v)
  split : ∀ x, x = (-b.B x d / 2) • a + i (P x) + (-b.B x a / 2) • d

namespace Frame

theorem exists_frame {a d : A} (i : V →L[ℝ] A)
    (hd : Module.finrank ℝ A = Module.finrank ℝ V + 2)
    (ha : b.B a a = 0) (hd' : b.B d d = 0) (had : b.B a d = -2)
    (hai : ∀ v, b.B a (i v) = 0) (hdi : ∀ v, b.B d (i v) = 0)
    (hp : ∀ v, v ≠ 0 → 0 < b.B (i v) (i v)) :
    ∃ F : Frame b V, F.a = a ∧ F.d = d ∧ F.i = i := by
  let f : (V × ℝ × ℝ) →ₗ[ℝ] A :=
    { toFun := fun v => v.2.1 • a + i v.1 + v.2.2 • d
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
        abel
      map_smul' := by
        intro c x
        change (c * x.2.1) • a + i (c • x.1) + (c * x.2.2) • d =
          c • (x.2.1 • a + i x.1 + x.2.2 • d)
        rw [map_smul,smul_add,smul_add,smul_smul,smul_smul] }
  have ra (v : V × ℝ × ℝ) : -b.B (f v) d / 2 = v.2.1 := by
    change -b.B (v.2.1 • a + i v.1 + v.2.2 • d) d / 2 = _
    rw [b.symm]
    simp only [map_add,map_smul,smul_eq_mul,hd',hdi,b.symm d a,had]
    ring
  have rd (v : V × ℝ × ℝ) : -b.B (f v) a / 2 = v.2.2 := by
    change -b.B (v.2.1 • a + i v.1 + v.2.2 • d) a / 2 = _
    rw [b.symm]
    simp only [map_add,map_smul,smul_eq_mul,ha,hai,had]
    ring
  have hj : Injective f := by
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨v,u,w⟩ h
    have hu := (ra (v,u,w)).symm
    have hw := (rd (v,u,w)).symm
    rw [h] at hu hw
    simp at hu hw
    subst u w
    have hv : i v = 0 := by simpa [f] using h
    have he : v = 0 := by
      by_contra hn
      simpa [hv] using hp v hn
    simp [he]
  have hdim : Module.finrank ℝ (V × ℝ × ℝ) = Module.finrank ℝ A := by
    simp [Module.finrank_prod,hd]
  let e := LinearEquiv.ofBijective f
    ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hj⟩
  let P := (ContinuousLinearMap.fst ℝ V (ℝ × ℝ)).comp e.symm.toContinuousLinearMap
  refine ⟨⟨a,d,i,P,ha,hd',had,hai,hdi,hp,?_⟩,rfl,rfl,rfl⟩
  intro x
  have h : f (e.symm x) = x := e.apply_symm_apply x
  have h₁ := ra (e.symm x)
  have h₂ := rd (e.symm x)
  rw [h] at h₁ h₂
  rw [h₁,h₂]
  exact h.symm

variable (F : Frame b V)

def flip : Frame b V where
  a := F.d
  d := F.a
  i := F.i
  P := F.P
  aa := F.dd
  dd := F.aa
  ad := (b.symm _ _).trans F.ad
  ai := F.di
  di := F.ai
  pos := F.pos
  split x := (F.split x).trans (by abel)

def r (x : A) := -b.B x F.d / 2

def z (x : A) := (F.r x)⁻¹ • F.P x

def q (v : V) := b.B (F.i v) (F.i v) / 4

def inv (v : V) := (F.q v)⁻¹ • v

def lift (v : V) := F.a + F.i v + F.q v • F.d

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]

theorem decomposition (x : A) : x = F.r x • F.a + F.i (F.P x) + F.flip.r x • F.d :=
  F.split x

theorem q_pos {v : V} (hv : v ≠ 0) : 0 < F.q v :=
  div_pos (F.pos v hv) (by norm_num)

theorem q_smul (t : ℝ) (v : V) : F.q (t • v) = t^2 * F.q v := by
  simp only [q,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem q_zero : F.q 0 = 0 := by simp [q]

theorem inv_inv {v : V} (hv : v ≠ 0) : F.inv (F.inv v) = v := by
  have h := (F.q_pos hv).ne'
  rw [inv,inv,F.q_smul,smul_smul,show ((F.q v)⁻¹ ^ 2 * F.q v)⁻¹ * (F.q v)⁻¹ = 1 by
    field_simp,one_smul]

theorem r_base : F.r F.a = 1 := by rw [r,F.ad]; norm_num

theorem r_pole : F.r F.d = 0 := by rw [r,F.dd]; norm_num

theorem lift_pair (v : V) : b.B (F.lift v) F.d = -2 := by
  rw [b.symm]
  simp [lift,b.symm F.d F.a,F.ad,F.di,F.dd]

theorem lift_ne (v : V) : F.lift v ≠ 0 := by
  intro h
  have hu := F.lift_pair v
  norm_num [h] at hu

theorem product {x : A} (hx : b.B x x = 0) :
    F.q (F.P x) = F.r x * F.flip.r x := by
  have he : b.B (F.i (F.P x)) x = b.B (F.i (F.P x)) (F.i (F.P x)) := by
    exact (congrArg (b.B (F.i (F.P x))) (F.decomposition x)).trans (by
      simp only [map_add,map_smul,smul_eq_mul,b.symm (F.i (F.P x)) F.a,F.ai,
        b.symm (F.i (F.P x)) F.d,F.di,mul_zero,zero_add,add_zero])
  have h := congrArg (b.B x) (F.decomposition x)
  rw [hx,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,b.symm x (F.i (F.P x)),he] at h
  unfold q
  change _ = _ * (-b.B x F.a / 2)
  change 0 = -b.B x F.d / 2 * b.B x F.a + _ + (-b.B x F.a / 2) * b.B x F.d at h
  unfold r
  linarith

theorem scale {x : A} (hx : b.B x x = 0) (hr : F.r x ≠ 0) :
    F.q (F.z x) = F.flip.r x / F.r x := by
  rw [z,q_smul,F.product hx]
  field_simp

theorem formula {x : A} (hx : b.B x x = 0) (hr : F.r x ≠ 0) :
    x = F.r x • F.lift (F.z x) := by
  rw [lift,smul_add,smul_add,smul_smul,F.scale hx hr,mul_div_cancel₀ _ hr,
    z,map_smul,smul_inv_smul₀ hr]
  exact F.decomposition x

theorem z_zero {x : A} (hx : b.B x x = 0) (hr : F.r x ≠ 0) :
    F.z x = 0 ↔ F.flip.r x = 0 := by
  have he := F.scale hx hr
  constructor
  · intro h
    rw [h,F.q_zero] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right hr
  · intro h
    rw [h,zero_div] at he
    by_contra hv
    exact (F.q_pos hv).ne' he

theorem z_base : F.z F.a = 0 :=
  (F.z_zero F.aa (by rw [F.r_base]; norm_num)).mpr F.flip.r_pole

theorem overlap {x : A} (hx : b.B x x = 0) (hr : F.r x ≠ 0) (hs : F.flip.r x ≠ 0) :
    F.flip.z x = F.inv (F.z x) := by
  rw [inv,F.scale hx hr,z,z,smul_smul,show (F.flip.r x / F.r x)⁻¹ * (F.r x)⁻¹ =
    (F.flip.r x)⁻¹ by field_simp]
  rfl

theorem cover {x : A} (hx : b.B x x = 0) (hn : x ≠ 0) : F.r x ≠ 0 ∨ F.flip.r x ≠ 0 := by
  by_contra! h
  have hp : F.P x = 0 := by
    by_contra h'
    have hq := F.q_pos h'
    rw [F.product hx,h.1,zero_mul] at hq
    exact (lt_irrefl _) hq
  have he := F.decomposition x
  simp [h.1,h.2,hp] at he
  exact hn he

theorem definite {w : A} (ha : b.B w F.a = 0) (hd : b.B w F.d = 0) :
    0 ≤ b.B w w := by
  have he := F.split w
  simp [ha,hd] at he
  by_cases hv : F.P w = 0
  · simp [hv] at he
    simp [he]
  · exact (F.pos _ hv).le.trans_eq (by rw [← he])

theorem smooth_q : ContDiff ℝ ∞ F.q := by
  unfold q
  exact ((b.B.contDiff.comp F.i.contDiff).clm_apply F.i.contDiff).div_const _

theorem smooth_lift : ContDiff ℝ ∞ F.lift :=
  (contDiff_const.add F.i.contDiff).add (F.smooth_q.smul contDiff_const)

theorem smooth_r : ContDiff ℝ ∞ F.r := by
  unfold r
  exact (b.B.contDiff.clm_apply contDiff_const).neg.div_const _

theorem smooth_z {x : A} (hr : F.r x ≠ 0) : ContDiffAt ℝ ∞ F.z x :=
  (F.smooth_r.contDiffAt.inv hr).smul F.P.contDiff.contDiffAt

end Frame
end HarnackFlows.Null
