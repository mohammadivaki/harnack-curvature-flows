import HarnackFlows.Intrinsic.GaussCodazzi
import HarnackFlows.Harnack.Realization

/-!
# Choice of the convex normal

In a principal frame the sectional curvatures are the negatives of
the pairwise products of the principal curvatures. Negativity forces a
common strict sign. Its choice at one point persists on a neighborhood.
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

section Algebra

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
lemma positive_of_eigen (G : LinearMap.BilinForm ℝ F) (hs : ∀ v w, G v w = G w v)
    {A : F →ₗ[ℝ] F} {e : Module.Basis (Fin 3) ℝ F}
    (ho : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    {κ : Fin 3 → ℝ} (he : ∀ i, A (e i) = κ i • e i) (hp : ∀ i, 0 < κ i)
    (v : F) (hv : v ≠ 0) : 0 < G (A v) v := by
  have hex : ∃ i, e.repr v i ≠ 0 := by
    by_contra! h
    apply hv
    rw [← e.sum_repr v]
    simp [h]
  have h (i) : G (e i) v = e.repr v i :=
    (hs _ _).trans (repr_orthonormal G e ho v i).symm
  conv_rhs => lhs; rw [← e.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he, h, smul_eq_mul]
  obtain ⟨i,hi⟩ := hex
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · nlinarith [mul_nonneg (hp j).le (sq_nonneg (e.repr v j))]
  · nlinarith [mul_pos (hp i) (sq_pos_of_ne_zero hi)]

omit [FiniteDimensional ℝ F] in
lemma det_pos_of_eigen {A : F →ₗ[ℝ] F} {e : Module.Basis (Fin 3) ℝ F}
    {κ : Fin 3 → ℝ} (he : ∀ i, A (e i) = κ i • e i) (hp : ∀ i, 0 < κ i) :
    0 < LinearMap.det A := by
  have hm : LinearMap.toMatrix e e A = Matrix.diagonal κ := by
    ext i j
    rw [LinearMap.toMatrix_apply, he, map_smul, Module.Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp
    simp [h]
  rw [← LinearMap.det_toMatrix e, hm, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hp i

end Algebra

/-- Strictly negative sectional curvature, tested on orthonormal frames
in dimension three. -/
def Negative [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ (z : M) (e : Module.Basis (Fin 3) ℝ (TangentSpace I z)),
    IsOrthonormal g e → nondegRm g z (e 1) (e 2) (e 2) (e 1) < 0

namespace Immersion.Normal

variable {b : Metric I M} {t : ℝ} {η : Minkowski L} {d : Immersion b t η}
  (n : d.Normal) {y : M}

def flip : d.Normal where
  ν := fun y => - n.ν y
  smooth y hy := (n.smooth y hy).neg
  unit y hy := by simp [n.unit _ hy]
  ortho y hy v := by simp [n.ortho _ hy v]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] in
lemma A_flip (v : TangentSpace I y) : n.flip.A y v = -n.A y v := by
  change d.pull y (mvfderiv I (fun z => -n.ν z) y v) = -d.pull y (mvfderiv I n.ν y v)
  rw [mvfderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, map_neg]

def Positive (y : M) : Prop := ∀ v : TangentSpace I y, v ≠ 0 → 0 < b.g t y (n.A y v) v

variable [T2Space M]

omit [FiniteDimensional ℝ L] in
lemma principal (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T) (hy : y ∈ d.U) :
    ∃ (e : Module.Basis (Fin 3) ℝ (TangentSpace I y)) (κ : Fin 3 → ℝ),
      IsOrthonormal (b.g t) e ∧ ∀ i, n.A y (e i) = κ i • e i := by
  have hfin : FiniteDimensional ℝ (TangentSpace I y) := inferInstanceAs (FiniteDimensional ℝ E)
  exact @principal_basis (TangentSpace I y) _ _ hfin 3 hd (b.g t y).toBilinForm
    ((b.g t).apply_comm y) (b.pos t ht y) (n.A y) (n.adjoint hy)

lemma products (hd : Module.finrank ℝ E = 3)
    (hy : y ∈ d.U) (hf : Negative (b.g t))
    {e : Module.Basis (Fin 3) ℝ (TangentSpace I y)} {κ : Fin 3 → ℝ}
    (ho : IsOrthonormal (b.g t) e) (he : ∀ i, n.A y (e i) = κ i • e i)
    (p : Equiv.Perm (Fin 3)) : 0 < κ (p 1) * κ (p 2) := by
  have hh : IsOrthonormal (b.g t) (e.reindex p.symm) := by
    intro i j
    simp [Module.Basis.reindex_apply, show ∀ a c, b.g t y (e a) (e c) =
      if a = c then 1 else 0 from ho]
  have hk := hf y _ hh
  simp only [Module.Basis.reindex_apply, Equiv.symm_symm] at hk
  unfold nondegRm at hk
  rw [n.gauss hd hy] at hk
  have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
  unfold IsOrthonormal at ho
  simp [map_smul, he, ho, h12] at hk
  nlinarith

/-- The shape operator is definite, up to reversing the normal. -/
theorem definite (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hy : y ∈ d.U) (hf : Negative (b.g t)) :
    n.Positive y ∨ n.flip.Positive y := by
  obtain ⟨e,κ,ho,he⟩ := n.principal hd ht hy
  have h10 : 0 < κ 1 * κ 0 := n.products hd hy hf ho he (Equiv.swap 0 2)
  have h02 : 0 < κ 0 * κ 2 := n.products hd hy hf ho he (Equiv.swap 0 1)
  rcases (mul_pos_iff.mp h10) with ⟨h1,h0⟩|⟨h1,h0⟩
  · have h2 := pos_of_mul_pos_right h02 h0.le
    left
    exact positive_of_eigen (b.g t y).toBilinForm ((b.g t).apply_comm y)
      (e := e) ho he (by intro i; fin_cases i <;> assumption)
  · have h2 := neg_of_mul_pos_right h02 h0.le
    right
    have hh (i : Fin 3) : n.flip.A y (e i) = (-κ i) • e i := by
      rw [n.A_flip, he, neg_smul]
    exact positive_of_eigen (b.g t y).toBilinForm ((b.g t).apply_comm y)
      (e := e) ho (κ := fun i => -κ i) hh
      (by intro i; apply neg_pos.mpr; fin_cases i <;> assumption)

omit [FiniteDimensional ℝ L] in
lemma det_pos (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hy : y ∈ d.U) (hp : n.Positive y) : 0 < LinearMap.det (n.A y) := by
  obtain ⟨e,κ,ho,he⟩ := n.principal hd ht hy
  apply det_pos_of_eigen he
  intro i
  have h := hp (e i) (e.ne_zero i)
  simpa only [he, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ho i i, ite_true,
    mul_one] using h

theorem positive_near (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hy : y ∈ d.U) (hf : Negative (b.g t)) (hp : n.Positive y) :
    ∀ᶠ z in 𝓝 y, z ∈ d.U ∧ n.Positive z := by
  obtain ⟨e,_,_,_⟩ := n.principal hd ht hy
  obtain ⟨X,hX,hv⟩ := exists_contMDiff_section_eq I E ∞ (e 0)
  have hm := hX.mdifferentiable (by simp) y
  have hc : ContinuousAt (fun z => b.g t z (n.A z (X z)) (X z)) y :=
    (nondeg_mdifferentiableAt_alongMap (b.g t) (f := id) mdifferentiableAt_id
      (V := fun z => n.A z (X z)) (W := X) (n.A_md hy hm) hm).continuousAt
  have h0 := hc.eventually (lt_mem_nhds (hp (X y) (by rw [hv]; exact e.ne_zero 0)))
  filter_upwards [d.open_U.eventually_mem hy,h0] with z hz h
  refine ⟨hz, (n.definite hd ht hz hf).resolve_right (fun hneg => ?_)⟩
  change 0 < b.g t z (n.A z (X z)) (X z) at h
  have hx : X z ≠ 0 := by
    intro he
    simp [he] at h
  have hh := hneg (X z) hx
  rw [n.A_flip, map_neg, FunLike.coe_neg, Pi.neg_apply] at hh
  linarith

end Immersion.Normal

namespace Immersion

variable [T2Space M] {b : Metric I M} {t : ℝ} {η : Minkowski L}
  (d : Immersion b t η) {y : M}

/-- The sign chosen at the center works throughout a smaller patch. -/
theorem convex_normal (hd : Module.finrank ℝ E = 3) (ht : t ∈ Ioo 0 b.T)
    (hy : y ∈ d.U) (hf : Negative (b.g t)) :
    ∃ n : d.Normal, ∀ᶠ z in 𝓝 y, z ∈ d.U ∧ n.Positive z := by
  let n := d.normal ht
  rcases n.definite hd ht hy hf with hp|hp
  · exact ⟨n,n.positive_near hd ht hy hf hp⟩
  · exact ⟨n.flip,n.flip.positive_near hd ht hy hf hp⟩

end Immersion

end HarnackFlows.CrossCurvature
