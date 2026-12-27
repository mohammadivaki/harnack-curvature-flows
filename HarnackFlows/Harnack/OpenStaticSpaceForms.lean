import HarnackFlows.Harnack.LorentzComplete
import HarnackFlows.Harnack.StaticPrincipalSpeed

/-!
# Theorems 5.5 and 5.7 on the interval of existence

We use the principal curvatures of the original immersion. The speed is the
normal component with the sign of (1.1). On a compact time interval, we apply
§5 after translating its left endpoint to zero. Then we let this endpoint
decrease to zero.
-/

open Bundle Filter Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Operator

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ}

namespace Hypersurface

variable {D : Hypersurface I M gN} {F : PrincipalSpeed n} {p : ℝ} {A : UnitWeight gN}

omit [I.Boundaryless] [T2Space N] in
theorem second_le_first_of_principal {q : M × ℝ} (ht : q.2 ∈ Ioo 0 D.T)
    (hκ : ∀ v : TangentSpace I q.1, v ≠ 0 → ∀ k : ℝ, D.W q v = k • v → k ≤ 1)
    (v : TangentSpace I q.1) : D.second q v v ≤ D.first q v v := by
  obtain ⟨e,κ,_,ho,hw⟩ := D.frame (q := q) rfl ht
  have hv (i) : D.first q (e i) v = e.repr v i := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul,ho,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← D.first_W ht]
  have hsum (w : TangentSpace I q.1) : D.first q w v = ∑ i, e.repr w i * e.repr v i := by
    conv_lhs => rw [← e.sum_repr w]
    simp only [map_sum,FunLike.coe_sum,Finset.sum_apply,map_smul,FunLike.coe_smul,
      Pi.smul_apply,smul_eq_mul,hv]
  rw [hsum,hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrepr : e.repr (D.W q v) i = e.repr v i * κ i := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum,map_smul,hw,sum_apply,smul_apply,Module.Basis.repr_self,
      Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  rw [hrepr,mul_right_comm]
  exact mul_le_of_le_one_right (mul_self_nonneg _) (hκ _ (e.ne_zero i) _ (hw i))

private theorem StaticPrincipalFlow.estimate (h : D.StaticPrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hc : HasConstSectCurv gN 1) (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hs : (CompactSpace M ∧ (D.σ = 1 ∨ (D.σ = -1 ∧ ∀ y, ∀ t ∈ Ioo 0 D.T,
      ∀ v : TangentSpace I y, v ≠ 0 → ∀ k : ℝ, D.W (y,t) v = k • v → k ≤ 1))) ∨
      (∀ y, ∀ t ∈ Ioo 0 D.T, D.W (y,t) = LinearMap.id))
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ t * (deriv (D.f y) t / D.f y t) + p / (p + 1) := by
  let x := D.toInterior h.regular
  have hx : x.NormalStatic := h.motion
  refine nonneg_of_shifted_nonneg ht.1 fun a ha hat => ?_
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hab := hat.trans htb
  change b < x.T at hb
  obtain ⟨τ⟩ := TimeClamp.nonempty ha hab.le hb
  let L := x.staticSlab hx τ hab
  have ht' : t-a ∈ Ioo 0 L.T := ⟨sub_pos.mpr hat,sub_lt_sub_right htb a⟩
  have hL : L.SpeedLaw F.op p (fun _ => 1) (fun _ => 0) A.toParallelWeight :=
    h.law.staticSlab hx τ hab
  have hu : L.u y (t-a) = deriv (D.f y) t / D.f y t := by
    rw [show L.u y (t-a) = x.u y (a+(t-a)) from x.staticSlab_u hx τ hab y ht',
      add_sub_cancel]
    rfl
  rw [← hu]
  rcases hs with ⟨hM,hs⟩ | he
  · let Q := hL.flow ht' contMDiff_const (.inr ⟨rfl,hc⟩)
    have hF' := hF.congr F.op_eq.symm
    rcases hs with hσ | ⟨hσ,hκ⟩
    · exact Q.theorem_5_5_riem_spaceform hc isCompact_univ
        (fun z _ _ => ⟨z,mem_univ _,rfl⟩) hσ hp hp₁ rfl hF' y _ ht'
    · refine Q.theorem_5_7_lorentz_spaceform hc isCompact_univ
        (fun z _ _ => ⟨z,mem_univ _,rfl⟩) hσ hp hp₁ rfl hF' ?_ y _ ht'
      intro z r hr w
      change (x.onSlab τ hab).h (z,r) w w ≤ (x.onSlab τ hab).gMetric r hr z w w
      rw [x.onSlab_h τ hab (z,r) w w]
      exact second_le_first_of_principal (D := D) (q := (z,τ.time (a+r)))
        (τ.mem _) (hκ z _ (τ.mem _)) w
  · refine L.theorem_5_7_of_W_id D.codim hL ?_ hp y _ ht'
    intro z r hr v
    rw [L.surface_W D.codim (q := (z,r)) hr]
    change (x.onSlab τ hab).shape (z,r) v = v
    rw [x.onSlab_shape τ hab (z,r) v]
    exact DFunLike.congr_fun (he z _ (τ.mem (a+r))) v

variable [PreconnectedSpace M]

/-- Theorem 5.5. Completeness of one slice suffices. -/
theorem theorem_5_5
    (h : D.StaticPrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hn : 2 ≤ n) (hc : HasConstSectCurv gN 1) (hσ : D.σ = 1)
    {s : ℝ} (hs : s ∈ Ioo 0 D.T) (hM : D.CompleteAt s hs)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ t * (deriv (D.f y) t / D.f y t) + p / (p + 1) :=
  h.estimate hc hp hp₁ hF (.inl
    ⟨D.compactSpace_of_completeAt (h.dimension.symm ▸ hn) hc hσ hs hM, .inl hσ⟩) y t ht

/-- Theorem 5.7 on the interval of existence. -/
theorem theorem_5_7 [IN.Boundaryless]
    (h : D.StaticPrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hd : 2 ≤ n) (hc : HasConstSectCurv gN 1) (hs : D.σ = -1) (hM : D.Complete)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hκ : ∀ y, ∀ t ∈ Ioo 0 D.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, D.W (y,t) v = k • v → k ≤ 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ t * (deriv (D.f y) t / D.f y t) + p / (p + 1) := by
  refine h.estimate hc hp hp₁ hF ?_ y t ht
  by_cases hm : CompactSpace M
  · exact .inl ⟨hm,.inr ⟨hs,hκ⟩⟩
  · exact .inr fun z r hr => D.identity_of_noncompact (h.dimension.symm ▸ hd)
      hc hr hs (hM r hr) hm (fun w => hκ w r hr) z

end Hypersurface
end HarnackFlows
