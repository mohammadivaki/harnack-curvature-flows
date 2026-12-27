import HarnackFlows.Intrinsic.Commutation

/-!
# Flatness of the connection on the tangent bundle plus a timelike line

A pair $(Y,r)$ represents $dx(Y)+rν$. The spatial derivative is given
by the Gauss and Weingarten formulas. For the material derivative the
normal is fixed. Adding the covariant derivative along $V$ recovers the
time derivative in the original labels.
-/

open Matrix Finset
open scoped Matrix

noncomputable section

namespace HarnackFlows.CrossCurvature

namespace Motion

abbrev Idx := Option (Fin 3)
abbrev Pair (R : Type*) := Vec3 R × R

variable {R : Type*} [CommRing R] [Algebra ℝ R]

def unitVec (i : Fin 3) : Vec3 R := Pi.single i 1

def basis : Idx → Pair R
  | none => (0,1)
  | some i => (unitVec i,0)

def coord (p : Pair R) : Idx → R
  | none => p.2
  | some i => p.1 i

omit [Algebra ℝ R] in
lemma unit_sum (X : Vec3 R) : ∑ i, X i • unitVec i = X := by
  ext i
  simp [unitVec, Pi.single_apply, Finset.sum_apply]

omit [Algebra ℝ R] in
lemma expansion (p : Pair R) : ∑ i, coord p i • basis i = p := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [basis,coord,unit_sum,Prod.fst_sum]
  · simp [basis,coord,Prod.snd_sum]

omit [Algebra ℝ R] in
lemma basis_coord (i j : Idx) : coord (basis (R := R) i) j = if j = i then 1 else 0 := by
  cases i <;> cases j <;> simp [basis,coord,unitVec,Pi.single_apply]

def diff (D : DiffOp R) (p : Pair R) : Pair R := (DiffOp.vec D p.1,D p.2)

lemma diff_basis (D : DiffOp R) (i : Idx) : diff D (basis i) = 0 := by
  cases i <;> ext <;> simp [diff,DiffOp.vec,basis,unitVec,Pi.single_apply,apply_ite]

lemma diff_sum (D : DiffOp R) (p : Pair R) :
    ∑ i, D (coord p i) • basis i = diff D p := by
  rw [← expansion (diff D p)]
  exact Finset.sum_congr rfl fun i _ => by cases i <;> rfl

end Motion

namespace ChartFlow

open Motion

variable {R : Type*} [CommRing R] [Algebra ℝ R] (m : ChartFlow R)
  (X Y : Vec3 R) (p q : Pair R)

def space (X : Vec3 R) (p : Pair R) : Pair R :=
  (m.cov X p.1 + p.2 • (m.A *ᵥ X), m.d.along X p.2 + m.h X p.1)

def material (p : Pair R) : Pair R := (m.δ p.1,m.T p.2)

def temporal (p : Pair R) : Pair R :=
  (DiffOp.vec m.d.time p.1 + m.f • (m.A *ᵥ p.1) + p.2 • (m.A *ᵥ m.V),
   m.d.time p.2 + m.h m.V p.1)

lemma space_add : m.space X (p+q) = m.space X p + m.space X q := by
  apply Prod.ext <;> simp only [space, Prod.fst_add, Prod.snd_add, map_add, cov_add_right, add_smul] <;> abel

lemma space_smul (a : R) : m.space X (a • p) = m.d.along X a • p + a • m.space X p := by
  apply Prod.ext <;> simp only [space, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_smul, leibniz, smul_eq_mul, Derivation.leibniz, mul_smul, smul_add]
  · abel
  · ring

lemma temporal_add : m.temporal (p+q) = m.temporal p + m.temporal q := by
  apply Prod.ext <;> simp only [temporal, Prod.fst_add, Prod.snd_add, DiffOp.vec_add,
    Matrix.mulVec_add, smul_add, add_smul, map_add] <;> abel

lemma temporal_space : m.temporal p = m.material p + m.space m.V p := by
  apply Prod.ext <;> simp only [temporal, material, space, Prod.fst_add, Prod.snd_add,
    δ_standard, T, Directions.material_apply] <;> abel

lemma δ_add : m.δ (X+Y) = m.δ X + m.δ Y := by
  rw [δ_matrix, DiffOp.vec_add, Matrix.mulVec_add, δ_matrix, δ_matrix]
  abel

lemma material_space :
    m.material (m.space X p) = m.space (m.J X) p + m.space X (m.material p) := by
  apply Prod.ext <;> simp only [material,space,Prod.fst_add,Prod.snd_add,δ_add,δ_cov,δ_smul,
    δ_shape,map_add,T_along,h_variation] <;> abel

lemma space_curvature :
    m.space X (m.space Y p) - m.space Y (m.space X p) = m.space (m.d.bracket X Y) p := by
  apply Prod.ext
  · simp only [space,Prod.fst_sub,cov_add_right,leibniz,add_smul]
    rw [← m.codazzi,smul_sub]
    have h := m.gauss X Y p.1
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h)]
    abel
  · simp only [space,Prod.snd_sub,map_add,map_smul,smul_eq_mul,Directions.bracket_apply]
    have he : m.h X (m.A *ᵥ Y) = m.h Y (m.A *ᵥ X) := by
      rw [← m.shape, m.g_symm, m.shape]
    rw [he]
    linear_combination m.codazzi_h X Y p.1

lemma space_sub_left : m.space (X-Y) p = m.space X p - m.space Y p := by
  apply Prod.ext <;> simp only [space,cov_sub,Matrix.mulVec_sub,smul_sub,
    Directions.along_sub,map_sub,LinearMap.sub_apply,Prod.fst_sub,Prod.snd_sub] <;> abel

lemma temporal_commute :
    m.temporal (m.space X p) =
      m.space (DiffOp.vec m.d.time X) p + m.space X (m.temporal p) := by
  rw [temporal_space, temporal_space, material_space, J, Directions.transport_time,
    space_sub_left, space_add, ← m.space_curvature]
  abel

def components (i j : Idx) : R := coord (m.temporal (basis i)) j

lemma temporal_sum :
    m.temporal p = diff m.d.time p + ∑ i, coord p i • m.temporal (basis i) := by
  have he : m.temporal p = diff m.d.time p +
      (m.f • (m.A *ᵥ p.1) + p.2 • (m.A *ᵥ m.V), m.h m.V p.1) := by
    simp [temporal,diff,add_assoc]
  have hc : ∀ i, m.temporal (basis i) =
      (m.f • (m.A *ᵥ (basis i).1) + (basis (R := R) i).2 • (m.A *ᵥ m.V), m.h m.V (basis i).1) := by
    intro i
    have hh := diff_basis m.d.time i
    simp only [temporal,show DiffOp.vec m.d.time (basis i).1 = 0 from congrArg Prod.fst hh,
      show m.d.time (basis (R := R) i).2 = 0 from congrArg Prod.snd hh,zero_add]
  rw [he]
  simp_rw [hc]
  congr 1
  let L : Pair R →ₗ[R] Pair R := {
    toFun := fun q => (m.f • (m.A *ᵥ q.1) + q.2 • (m.A *ᵥ m.V),m.h m.V q.1)
    map_add' := by
      intro q r
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, smul_add, add_smul,map_add]
      exact Prod.ext (add_add_add_comm _ _ _ _) rfl
    map_smul' := by
      intro a q
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,smul_eq_mul,mul_smul,
        map_smul,RingHom.id_apply]
      exact Prod.ext (by rw [Prod.smul_fst,smul_add,smul_comm m.f a]) rfl }
  exact (show L p = ∑ i, coord p i • L (basis i) from
    by simpa only [map_sum,map_smul] using (congrArg L (expansion p)).symm)

omit [Algebra ℝ R] in
def read (w : Idx → R) : Pair R →ₗ[R] R where
  toFun p := ∑ i, coord p i * w i
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> simp [coord, add_mul]
  map_smul' a p := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> simp [coord,mul_assoc]

omit [Algebra ℝ R] in
lemma read_basis (w : Idx → R) (i : Idx) : read w (basis i) = w i := by
  cases i <;> simp [read,basis_coord]

variable (w : Idx → R)

def Evolves : Prop := ∀ i, m.d.time (w i) = ∑ j, m.components i j * w j

lemma read_time (hw : m.Evolves w) :
    m.d.time (read w p) = read w (m.temporal p) := by
  rw [m.temporal_sum, ← diff_sum]
  simp only [map_add,map_sum,map_smul,read_basis,smul_eq_mul]
  change m.d.time (∑ i, coord p i * w i) = _ + ∑ i, coord p i * read w (m.temporal (basis i))
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : m.d.time (w i) = read w (m.temporal (basis i)) := hw i
  rw [Derivation.leibniz,h,smul_eq_mul,smul_eq_mul]
  ring

def error (X : Vec3 R) (w : Idx → R) : Pair R →ₗ[R] R where
  toFun p := m.d.along X (read w p) - read w (m.space X p)
  map_add' p q := by simp only [space_add,map_add]; abel
  map_smul' a p := by
    simp only [space_smul,map_smul,smul_eq_mul,map_add,Derivation.leibniz,RingHom.id_apply]
    ring

lemma error_temporal (hw : m.Evolves w) :
    m.d.time (m.error X w p) = m.error (DiffOp.vec m.d.time X) w p +
      m.error X w (m.temporal p) := by
  simp only [error, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Directions.time_along,
    m.read_time _ _ hw, temporal_commute, map_add]
  abel

lemma error_components (hw : m.Evolves w) (i : Fin 3) :
    m.Evolves (fun j => m.error (unitVec i) w (basis j)) := by
  intro j
  have he : DiffOp.vec m.d.time (unitVec i) = 0 := by
    ext k
    simp [DiffOp.vec,unitVec,Pi.single_apply,apply_ite]
  have hz : m.error 0 w (basis j) = 0 := by
    simp [error,Directions.along_apply,space,cov_zero,read,coord]
  dsimp only
  rw [m.error_temporal _ _ _ hw,he,hz,zero_add]
  have h := congrArg (m.error (unitVec i) w) (expansion (m.temporal (basis j)))
  simpa only [map_sum,map_smul,smul_eq_mul,components] using h.symm

lemma ambient_metric (p q : Pair R) :
    m.d.time (m.g p.1 q.1 - p.2*q.2) =
      (m.g (m.temporal p).1 q.1 - (m.temporal p).2*q.2) +
      (m.g p.1 (m.temporal q).1 - p.2*(m.temporal q).2) := by
  simp only [map_sub, xcf, Derivation.leibniz, smul_eq_mul, temporal, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, f]
  rw [m.g_symm _ (m.A *ᵥ q.1),m.g_symm _ (m.A *ᵥ m.V),shape,shape,shape,shape,m.h_symm q.1]
  ring

def full : Option Idx → Option Idx → R
  | none, none => 0
  | none, some j => if j = none then m.f else 0
  | some _, none => 0
  | some i, some j => m.components i j

lemma frame_row {w : Option Idx → R}
    (hw : ∀ i, m.d.time (w i) = ∑ j, m.full i j * w j) :
    m.Evolves (fun i => w (some i)) := by
  intro i
  rw [hw,Fintype.sum_option]
  simp only [full,zero_mul,zero_add]

lemma frame_velocity {w : Option Idx → R}
    (hw : ∀ i, m.d.time (w i) = ∑ j, m.full i j * w j) :
    m.d.time (w none) = m.f * w (some none) := by
  rw [hw,Fintype.sum_option]
  simp [full]

lemma temporal_tangent (i : Fin 3) :
    m.temporal (basis (some i)) =
      (m.d.along (unitVec i) m.f) • basis none + m.f • m.space (unitVec i) (basis none) := by
  have he : DiffOp.vec m.d.time (unitVec i) = 0 := by
    ext k
    simp [DiffOp.vec,unitVec,Pi.single_apply,apply_ite]
  have hcov : m.cov (unitVec i) 0 = 0 := by
    simpa using m.cov_sub_right (unitVec i) 0 0
  rw [temporal,space]
  simp [basis,he,m.h_symm m.V,grad,f,hcov]

lemma displacement (hw : m.Evolves w) (i : Fin 3) (z : R)
    (hz : m.d.time z = m.f * w none)
    (he : m.error (unitVec i) w (basis none) = 0) :
    m.d.time (m.d.along (unitVec i) z - w (some i)) = 0 := by
  have hi : DiffOp.vec m.d.time (unitVec i) = 0 := by
    ext k
    simp [DiffOp.vec,unitVec,Pi.single_apply,apply_ite]
  have ha := m.read_time (basis (some i)) w hw
  rw [read_basis,temporal_tangent,map_add,map_smul,map_smul,read_basis] at ha
  change m.d.along (unitVec i) (read w (basis none)) - _ = 0 at he
  rw [read_basis,sub_eq_zero] at he
  rw [map_sub,Directions.time_along,hi,hz,ha,Derivation.leibniz,he]
  simp only [smul_eq_mul,Directions.along_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  ring

def gamma (p q : Pair R) := m.g p.1 q.1 - p.2*q.2

lemma gamma_expand :
    m.gamma p q = ∑ i, coord p i * m.gamma (basis i) q := by
  simp only [gamma, Fintype.sum_option,coord,basis,map_zero,LinearMap.zero_apply,zero_sub,
    zero_mul,one_mul,sub_zero]
  have h : m.g p.1 q.1 = ∑ i, p.1 i * m.g (unitVec i) q.1 := by
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      using (congrArg (fun v => m.g v q.1) (unit_sum p.1)).symm
  rw [h]
  ring

lemma gamma_symm : m.gamma p q = m.gamma q p := by
  rw [gamma, gamma, m.g_symm,mul_comm]

lemma gamma_time (i j : Idx) :
    m.d.time (m.gamma (basis i) (basis j)) =
      (∑ k, m.components i k * m.gamma (basis k) (basis j)) +
      (∑ k, m.components j k * m.gamma (basis i) (basis k)) := by
  rw [show m.d.time (m.gamma (basis i) (basis j)) = _ from m.ambient_metric (basis i) (basis j)]
  change m.gamma _ _ + m.gamma _ _ = _
  rw [gamma_expand,m.gamma_symm (basis i),m.gamma_expand (m.temporal (basis j))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [m.gamma_symm (basis k)]
  rfl

end ChartFlow

end HarnackFlows.CrossCurvature
