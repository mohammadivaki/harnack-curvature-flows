import HarnackFlows.Geometry.GaussRegularity
import HarnackFlows.PDE.ParabolicMP

/-!
# The supremum description of the polar in §4

At a point of contact the height function has derivative zero. The normal
covector determines the point on the dual quadric up to sign. Strict
support at any other point fixes this sign.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

namespace ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [T2Space M] [IsManifold I 2 M] in
theorem other_point (hd : 2 ≤ Module.finrank ℝ E) (x : M) : ∃ y : M, y ≠ x := by
  have hr : 1 < Module.rank ℝ E :=
    by exact_mod_cast Module.lt_rank_of_lt_finrank (show 1 < Module.finrank ℝ E from hd)
  obtain ⟨_,_,_,hc⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton hr x
    (univ_mem : (univ : Set M) ∈ 𝓝 x)
  obtain ⟨y,_,hy⟩ := hc.nonempty
  exact ⟨y,hy⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M] [FiniteDimensional ℝ A] in
theorem normal_nonzero {u : A} (hu : b.B u u = D.τ) : b.B u ≠ 0 := by
  intro he
  have hz : D.τ = 0 := by simp [← hu, he]
  exact (by simpa [hz] using D.hτ : False)

omit [T2Space M] in
theorem normal_sign {z : M} {u : A} (hu : b.B u u = D.τ) (h0 : b.B u (D.X z) = 0)
    (hm : IsLocalMax (b.B u ∘ D.X) z) : u = D.Z z ∨ u = -D.Z z := by
  have hc := mvfderiv_eq_zero_of_isLocalMax I
    ((D.height_smooth (b.B u)).mdifferentiable (by simp) z) hm
  obtain ⟨c,_,he⟩ := D.critical_normal _ (D.normal_nonzero hu) h0 hc
  have heq : u = c • D.Z z := by
    refine sub_eq_zero.mp (b.nondeg _ fun v => ?_)
    rw [map_sub, map_smul, he, sub_self]
    rfl
  have ht : D.τ ≠ 0 := fun hh => by simpa [hh] using D.hτ
  have hc2 : c^2 = 1 := by
    simp only [heq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, D.unit] at hu
    apply mul_right_cancel₀ ht
    rw [sq, mul_assoc, hu, one_mul]
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · exact Or.inl (heq.trans (one_smul ℝ _))
  · exact Or.inr (heq.trans (neg_one_smul ℝ _))

variable [CompactSpace M] [ConnectedSpace M]

theorem support_le (hd : 2 ≤ Module.finrank ℝ E) (y z : M) : b.B (D.X y) (D.Z z) ≤ 0 := by
  by_cases h : y = z
  · rw [h, b.symm, D.orthogonal]
  exact (D.strict_support hd h).le

theorem polar_set (hd : 2 ≤ Module.finrank ℝ E) :
    range D.Z = {u : A | b.B u u = D.τ ∧ (⨆ y : M, b.B (D.X y) u) = 0} := by
  ext u
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨D.unit z, IsGreatest.csSup_eq ⟨⟨z, (b.symm _ _).trans (D.orthogonal z)⟩, ?_⟩⟩
    rintro a ⟨y,rfl⟩
    exact D.support_le hd y z
  · rintro ⟨hu,he⟩
    let f := b.B u ∘ D.X
    have hc : Continuous f := (D.height_smooth _).continuous
    have hsymm : (fun y => b.B (D.X y) u) = f := funext fun _ => b.symm _ _
    change iSup (fun y => b.B (D.X y) u) = 0 at he
    rw [hsymm] at he
    obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    have hg : IsGreatest (range f) (f z) := by
      refine ⟨mem_range_self _, ?_⟩
      rintro a ⟨y, rfl⟩
      exact hm (mem_univ y)
    have hzero : f z = 0 := hg.csSup_eq.symm.trans he
    rcases D.normal_sign hu hzero (hm.isLocalMax univ_mem) with h | h
    · exact ⟨z,h.symm⟩
    obtain ⟨y, hy⟩ := other_point hd z
    have hh : b.B u (D.X y) ≤ 0 := (hm (mem_univ y)).trans hzero.le
    rw [b.symm, h, map_neg] at hh
    exact False.elim (not_le_of_gt (neg_pos.mpr (D.strict_support hd hy)) hh)

omit [IsManifold I 2 M] in
theorem embedding_of_position {k : ℕ∞ω} [ENat.LEInfty k] [IsManifold I (k+1) M]
    (hd : 2 ≤ Module.finrank ℝ E) (hk : 1 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X) :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ,A) k D.Z ∧ IsClosedEmbedding D.Z := by
  have : IsManifold I 2 M := .of_le (n := k+1)
    (one_add_one_eq_two.symm.le.trans (add_le_add_left hk _))
  have : IsManifold I k M := .of_le (n := k+1) le_self_add
  exact D.gauss_embedding hd hk (D.normal_regularity hk hx)

end ConvexSlice
end HarnackFlows

