import HarnackFlows.Geometry.NullMotion
import HarnackFlows.Geometry.NullRigidity

/-!
# Theorems 1.9 and 5.9 for complete hyperbolic motions

In the compact case we use the dual flow of §4. On a noncompact
connected complete hypersurface the null cone argument forces every
principal curvature to equal one. The expansion rate is then constant.
-/

open Bundle Filter Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.QuadricMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : QuadricMotion I M b)
  {n : ℕ} {F : PrincipalSpeed n} {p : ℝ}

/-- The principal speed at a point where the Weingarten operator is the identity. -/
theorem speed_of_identity (hsp : D.HasPrincipalSpeed F p) (hn : Module.finrank ℝ E = n)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T)
    (hid : ∀ v : TangentSpace I y, D.dZ (y,t) v = D.dX (y,t) v) :
    D.f y t = F.Φ (fun _ => 1) ^ p := by
  obtain ⟨e,_⟩ := D.ambient_frame (q := (y,t)) hn ht
  exact hsp (y,t) ht e (fun _ => 1) (fun _ => one_pos) fun i =>
    (hid (e i)).trans (one_smul ℝ _).symm

/-- Both estimates follow from the constant speed of a family of horospheres. -/
theorem estimates_of_identity (hsp : D.HasPrincipalSpeed F p) (hn : Module.finrank ℝ E = n)
    (hp : p < 0) (hflat : ∀ t, t ∈ Ioo 0 D.T → ∀ x (v : TangentSpace I x),
      D.dZ (x,t) v = D.dX (x,t) v)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    (0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t) ∧
      deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  have he (s : ℝ) (hs : s ∈ Ioo 0 D.T) : D.f y s = F.Φ (fun _ => 1) ^ p :=
    D.speed_of_identity hsp hn y s hs (hflat s hs y)
  have hd : HasDerivAt (D.f y) 0 t :=
    (hasDerivAt_const t (F.Φ (fun _ => 1) ^ p)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono he)
  have hf : 0 < D.f y t := by
    rw [he t ht]
    exact Real.rpow_pos_of_pos (F.pos _ (fun _ => one_pos)) p
  have ha : 0 < p / (p - 1) := div_pos_of_neg_of_neg hp (by linarith)
  constructor
  · rw [hd.deriv,zero_add,← div_div]
    exact (mul_pos (div_pos ha ht.1) hf).le
  · have hpow := Real.hasDerivAt_rpow_const (x := t) (p := p / (p - 1)) (Or.inl ht.1.ne')
    refine le_trans (hd.neg.mul hpow).deriv.le ?_
    rw [neg_zero,zero_mul,zero_add,Pi.neg_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf.le)
      (mul_pos ha (Real.rpow_pos_of_pos ht.1 _)).le

variable [I.Boundaryless] [PreconnectedSpace M]

/-- On every complete noncompact horoconvex slice the Weingarten operator is the identity. -/
theorem identity_of_noncompact (hd : 2 ≤ Module.finrank ℝ E)
    (hτ : D.τ = 1) (hs : D.σ = -1) (hh : D.Horoconvex) (hnc : ¬ CompactSpace M)
    {t : ℝ} (ht : t ∈ Ioo 0 D.T) (hc : D.CompleteAt t ht) (x : M) (v : TangentSpace I x) :
    D.dZ (x,t) v = D.dX (x,t) v := by
  let S := D.nullSlice hs hτ hh ht
  exact D.dZ_eq_dX_of_null hs hτ hh ht (S.vanish hd hc hnc) x v

theorem hyperbolic_estimates_complete (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hd : 2 ≤ n)
    (hp₁ : -1 ≤ p) (hp : p < 0) (hτ : D.τ = 1) (hs : D.σ = -1) (hh : D.Horoconvex)
    (hc : D.Complete) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    (0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t) ∧
      deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 := by
  by_cases h : CompactSpace M
  · exact D.expanding_estimates_principal he hsp hF hn hp₁ hp hτ (Or.inr ⟨hs,hh⟩) y t ht
  · exact D.estimates_of_identity hsp hn hp
      (fun s hst => D.identity_of_noncompact (hn.symm ▸ hd) hτ hs hh h hst (hc s hst)) y t ht

/-- Theorem 1.9(ii) for a complete connected solution in hyperbolic space. -/
theorem theorem_1_9_hyperbolic_complete (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hd : 2 ≤ n)
    (hp₁ : -1 ≤ p) (hp : p < 0) (hτ : D.τ = 1) (hs : D.σ = -1) (hh : D.Horoconvex)
    (hc : D.Complete) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t :=
  (D.hyperbolic_estimates_complete he hsp hF hn hd hp₁ hp hτ hs hh hc y t ht).1

/-- Theorem 5.9 for a complete connected horoconvex solution of (4.3). -/
theorem theorem_5_9_complete (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hd : 2 ≤ n)
    (hp₁ : -1 ≤ p) (hp : p < 0) (hτ : D.τ = 1) (hs : D.σ = -1) (hh : D.Horoconvex)
    (hc : D.Complete) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    deriv (fun s => -D.f y s * s ^ (p / (p - 1))) t ≤ 0 :=
  (D.hyperbolic_estimates_complete he hsp hF hn hd hp₁ hp hτ hs hh hc y t ht).2

/-- Theorem 1.9 for a complete connected solution in either ambient space. -/
theorem theorem_1_9_complete (he : D.Evolves) (hsp : D.HasPrincipalSpeed F p)
    (hF : ConvexOn ℝ (posCone n) F.dual) (hn : Module.finrank ℝ E = n) (hd : 2 ≤ n)
    (hp₁ : -1 ≤ p) (hp : p < 0) (hτ : D.τ = 1) (hs : D.σ = 1 ∨ (D.σ = -1 ∧ D.Horoconvex))
    (hc : D.Complete) (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t + (p / ((p - 1) * t)) * D.f y t := by
  rcases hs with hs | ⟨hs,hh⟩
  · exact D.theorem_1_9_sphere_complete he hsp hF hn hd hp₁ hp hτ hs hc y t ht
  · exact D.theorem_1_9_hyperbolic_complete he hsp hF hn hd hp₁ hp hτ hs hh hc y t ht

end HarnackFlows.QuadricMotion
