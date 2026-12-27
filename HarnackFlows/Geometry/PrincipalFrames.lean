import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Principal frames

A self-adjoint operator positive for a positive definite form has a
principal frame for that form. The norm on the model space is arbitrary.
-/

open scoped InnerProductSpace

noncomputable section

namespace HarnackFlows

/-- Wrapper type carrying a temporary `InnerProductSpace ℝ` structure induced by `g_t(y)` without
colliding with the ambient norm on `E`. -/
private structure MetricTangent (V : Type*) where
  val : V

private instance {V : Type*} [AddCommGroup V] : AddCommGroup (MetricTangent V) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg MetricTangent.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg MetricTangent.mk (zero_add a.val)
  add_zero a := congrArg MetricTangent.mk (add_zero a.val)
  nsmul_zero a := congrArg MetricTangent.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg MetricTangent.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg MetricTangent.mk (zero_zsmul a.val)
  zsmul_succ' n a := by
    change MetricTangent.mk (((n : ℤ) + 1) • a.val) = MetricTangent.mk ((n : ℤ) • a.val + a.val)
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    change MetricTangent.mk (Int.negSucc n • a.val) = MetricTangent.mk (-(((n.succ : ℕ) : ℤ) • a.val))
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := congrArg MetricTangent.mk (neg_add_cancel a.val)
  add_comm a b := congrArg MetricTangent.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg MetricTangent.mk (sub_eq_add_neg a.val b.val)

private instance {V : Type*} [AddCommGroup V] [Module ℝ V] : Module ℝ (MetricTangent V) where
  smul r a := ⟨r • a.val⟩
  one_smul a := congrArg MetricTangent.mk (one_smul ℝ a.val)
  mul_smul r s a := congrArg MetricTangent.mk (mul_smul r s a.val)
  smul_zero r := congrArg MetricTangent.mk (smul_zero r)
  smul_add r a b := congrArg MetricTangent.mk (smul_add r a.val b.val)
  add_smul r s a := congrArg MetricTangent.mk (add_smul r s a.val)
  zero_smul a := congrArg MetricTangent.mk (zero_smul ℝ a.val)

/-- The spectral theorem in the inner product determined by the induced metric. -/
theorem principal_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : Module.finrank ℝ V = n)
    (g : V →L[ℝ] V →L[ℝ] ℝ) (W : V →ₗ[ℝ] V)
    (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (hw : ∀ u v, g (W u) v = g u (W v))
    (hpos : ∀ u, u ≠ 0 → 0 < g (W u) u) :
    ∃ (e : Module.Basis (Fin n) ℝ V) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧ (∀ i j, g (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, W (e i) = κ i • e i) := by
  let eqv : MetricTangent V ≃ₗ[ℝ] V :=
    { toFun := MetricTangent.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := MetricTangent.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }
  have hfin : Module.finrank ℝ (MetricTangent V) = n := by
    rw [eqv.finrank_eq]; exact hn
  have : FiniteDimensional ℝ (MetricTangent V) := Module.Finite.equiv eqv.symm
  let core : InnerProductSpace.Core ℝ (MetricTangent V) :=
    { inner := fun u v => g u.val v.val
      conj_inner_symm := fun u v => by
        simpa using hs v.val u.val
      re_inner_nonneg := fun u => by
        by_cases hu : u.val = 0
        · simp [hu]
        · exact le_of_lt (hp u.val hu)
      add_left := fun u v w => by
        change g (u.val + v.val) w.val = _
        rw [map_add, FunLike.coe_add, Pi.add_apply]
      smul_left := fun u v r => by
        change g (r • u.val) v.val = _
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, conj_trivial]
      definite := fun u hu => by
        cases u with | mk x =>
        congr 1
        by_contra hx
        have hpos := hp x hx
        change g x x = 0 at hu
        linarith }
  let : NormedAddCommGroup (MetricTangent V) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (MetricTangent V) := InnerProductSpace.ofCore core.toCore
  let W_lin : MetricTangent V →ₗ[ℝ] MetricTangent V :=
    { toFun := fun u => ⟨W u.val⟩
      map_add' := fun u v => congrArg MetricTangent.mk (map_add W u.val v.val)
      map_smul' := fun r u => congrArg MetricTangent.mk (map_smul W r u.val) }
  have hW_symm : W_lin.IsSymmetric := fun u v => hw u.val v.val
  let ob : OrthonormalBasis (Fin n) ℝ (MetricTangent V) := hW_symm.eigenvectorBasis hfin
  let κ : Fin n → ℝ := hW_symm.eigenvalues hfin
  let e : Module.Basis (Fin n) ℝ V := ob.toBasis.map eqv
  have he_apply : ∀ i, e i = (ob i).val := fun _ => rfl
  have horth : ∀ i j, g (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    have h := (orthonormal_iff_ite (v := ob)).mp ob.orthonormal i j
    exact h
  have heig : ∀ i, W (e i) = κ i • e i := by
    intro i
    have h := hW_symm.apply_eigenvectorBasis hfin i
    exact congrArg MetricTangent.val h
  have hpos : ∀ i, 0 < κ i := by
    intro i
    have hne : e i ≠ 0 := e.ne_zero i
    have hh : 0 < g (W (e i)) (e i) := hpos (e i) hne
    rw [heig i, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, horth i i, ite_eq_left rfl, mul_one] at hh
    exact hh
  exact ⟨e, κ, hpos, horth, heig⟩

end HarnackFlows
