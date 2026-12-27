import HarnackFlows.Geometry.ParallelInvariance

/-!
# The unit bundle in Assumption 2.13(iv)

Use the homogeneous extension of degree zero on the non-null vectors.
The metric can be indefinite, so we normalize by the square root of the
absolute value of the squared length. The assigned value on the null cone
is irrelevant for the flow.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- A scalar function on the ambient tangent bundle. Only its values on the
unit bundle enter the speed. The derivative identities are theorems below. -/
structure ParallelWeight (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  value : TangentBundle I M → ℝ
  smooth : ∀ u, g u.1 u.2 u.2 ≠ 0 → ContMDiffAt I.tangent 𝓘(ℝ) ∞ value u
  invariant : Transport.Invariant g value

namespace ParallelWeight
variable (A : ParallelWeight g)

def grad (u : TangentBundle I M) : TangentSpace I u.1 := Transport.verticalG g A.value u

omit [T2Space M] in
theorem grad_smooth (u : TangentBundle I M) (hu : g u.1 u.2 u.2 ≠ 0) :
    ContMDiffAt I.tangent I.tangent ∞ (fun w => TotalSpace.mk' E w.1 (A.grad w)) u :=
  Transport.verticalG_smooth g (A.smooth u hu)

theorem differential (γ : ℝ → M) (S : ∀ r, TangentSpace I (γ r)) (t : ℝ)
    (hs : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r => TotalSpace.mk' E (γ r) (S r)) t)
    (hu : g (γ t) (S t) (S t) ≠ 0) :
    HasDerivAt (fun r => A.value ⟨γ r, S r⟩)
      (g (γ t) (g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S t 1) (A.grad ⟨γ t, S t⟩)) t :=
  A.invariant.differential hs (A.smooth ⟨γ t,S t⟩ hu)

theorem grad_parallel (γ : ℝ → M) (S : ∀ r, TangentSpace I (γ r)) (t : ℝ)
    (hs : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r => TotalSpace.mk' E (γ r) (S r)) t)
    (hu : g (γ t) (S t) (S t) ≠ 0)
    (hp : ∀ᶠ r in 𝓝 t, g.leviCivitaConnection.alongMap 𝓘(ℝ) γ S r 1 = 0) :
    g.leviCivitaConnection.alongMap 𝓘(ℝ) γ (fun r => A.grad ⟨γ r, S r⟩) t 1 = 0 :=
  A.invariant.grad_parallel hs (A.smooth ⟨γ t,S t⟩ hu) hp

end ParallelWeight

namespace Transport

/-- Both spacelike and timelike unit vectors are allowed. -/
def UnitVector (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : TangentBundle I M) : Prop := |g u.1 u.2 u.2| = 1

/-- Radial projection onto the unit bundle away from the null cone. -/
def radial (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : TangentBundle I M) : TangentBundle I M :=
  ⟨u.1,(√|g u.1 u.2 u.2|)⁻¹ • u.2⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem radial_unit {u : TangentBundle I M} (hu : g u.1 u.2 u.2 ≠ 0) :
    UnitVector g (radial g u) := by
  let c := (√|g u.1 u.2 u.2|)⁻¹
  change |g u.1 (c • u.2) (c • u.2)| = 1
  simp only [c, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (abs_nonneg _), inv_mul_cancel₀ (abs_ne_zero.mpr hu)]

omit [T2Space M] [FiniteDimensional ℝ E] in
lemma radial_eq {u : TangentBundle I M} (hu : UnitVector g u) : radial g u = u := by
  unfold UnitVector at hu
  simp [radial, hu]

omit [T2Space M] [FiniteDimensional ℝ E] in
lemma length_smooth (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : TangentBundle I M) :
    ContMDiffAt I.tangent 𝓘(ℝ) ∞ (fun w : TangentBundle I M => g w.1 w.2 w.2) u :=
  nondeg_contMDiffAt_alongMap g (contMDiffAt_proj (TangentSpace I))
    (V := fun q => q.2) (W := fun q => q.2) contMDiffAt_id contMDiffAt_id

omit [T2Space M] [FiniteDimensional ℝ E] in
lemma radial_smooth {u : TangentBundle I M} (hu : g u.1 u.2 u.2 ≠ 0) :
    ContMDiffAt I.tangent I.tangent ∞ (radial g) u := by
  have ha : ContDiffAt ℝ ∞ (fun r : ℝ => |r|) (g u.1 u.2 u.2) := contDiffAt_id.abs hu
  have hf : ContDiffAt ℝ ∞ (fun r : ℝ => (√|r|)⁻¹) (g u.1 u.2 u.2) :=
    (ha.sqrt (abs_ne_zero.mpr hu)).inv (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hu))
  have hs := (contMDiffAt_iff_contDiffAt.mpr hf).comp u (length_smooth g u)
  exact hs.smul_totalSpace contMDiffAt_id

omit [T2Space M] in
/-- Parallel translation preserves squared lengths. -/
lemma length_constant {γ : ℝ → M} {S : ∀ r, TangentSpace I (γ r)} {U : Set ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hp : ∀ r ∈ U, ParallelAt g γ S r)
    {r t : ℝ} (hr : r ∈ U) (ht : t ∈ U) :
    g (γ r) (S r) (S r) = g (γ t) (S t) (S t) := by
  apply ho.is_const_of_deriv_eq_zero hc (f := fun s => g (γ s) (S s) (S s)) _ _ hr ht
  · intro s hs
    have h := hp s hs
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (nondeg_mdifferentiableAt_alongMap g h.base h.1 h.1)).differentiableWithinAt
  · intro s hs
    have h := hp s hs
    have hd := nondeg_mvfderiv_alongMap g h.base h.1 h.1 1
    erw [mvfderiv_apply_one_eq_deriv _ s] at hd
    simpa only [h.2, map_zero, FunLike.coe_zero, Pi.zero_apply, zero_add] using hd

omit [T2Space M] in
lemma ParallelAt.smul {γ : ℝ → M} {S : ∀ r, TangentSpace I (γ r)} {t : ℝ}
    (h : ParallelAt g γ S t) (c : ℝ) : ParallelAt g γ (c • S) t := by
  refine ⟨(mdifferentiableAt_const (c := c)).smul_totalSpace h.1, ?_⟩
  rw [alongMap_const_smul, FunLike.coe_smul, Pi.smul_apply, h.2, smul_zero]

end Transport

open Transport

/-- Assumption 2.13(iv). Smoothness on the unit bundle is expressed by local
smooth extensions. No compatibility is imposed away from that bundle. -/
structure UnitWeight (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  value : TangentBundle I M → ℝ
  pos : ∀ u, UnitVector g u → 0 < value u
  smooth : ∀ u, UnitVector g u → ∃ χ : TangentBundle I M → ℝ,
    ContMDiffAt I.tangent 𝓘(ℝ) ∞ χ u ∧ ∀ᶠ w in 𝓝 u, UnitVector g w → value w = χ w
  invariant : ∀ (γ : ℝ → M) (S : ∀ r, TangentSpace I (γ r)) (U : Set ℝ), IsOpen U →
    IsPreconnected U → (∀ r ∈ U, ParallelAt g γ S r) →
    (∀ r ∈ U, UnitVector g ⟨γ r, S r⟩) →
    ∀ r ∈ U, ∀ s ∈ U, value ⟨γ r,S r⟩ = value ⟨γ s,S s⟩

namespace UnitWeight
variable (A : UnitWeight g)

/-- The value zero on the null cone makes the extension parallel there too. -/
def extend (u : TangentBundle I M) : ℝ :=
  if g u.1 u.2 u.2 = 0 then 0 else A.value (radial g u)

omit [T2Space M] in
lemma extend_smooth (u : TangentBundle I M) (hu : g u.1 u.2 u.2 ≠ 0) :
    ContMDiffAt I.tangent 𝓘(ℝ) ∞ A.extend u := by
  obtain ⟨χ,hχ,he⟩ := A.smooth _ (radial_unit hu)
  have hr := radial_smooth hu
  refine (hχ.comp u hr).congr_of_eventuallyEq ?_
  filter_upwards [hr.continuousAt.eventually he, (length_smooth g u).continuousAt.eventually_ne hu]
    with w hw hn
  exact (ite_eq_right hn).trans (hw (radial_unit hn))

omit [T2Space M] in
lemma extend_invariant : Invariant g A.extend := by
  intro γ S U ho hc hp r hr s hs
  let L := fun z => g (γ z) (S z) (S z)
  have hL : ∀ z ∈ U, L z = L r := fun _ hz => length_constant ho hc hp hz hr
  by_cases hn : L r = 0
  · change (if L r = 0 then 0 else _) = (if L s = 0 then 0 else _)
    rw [hL s hs, ite_eq_left hn, ite_eq_left hn]
  let c := (√|L r|)⁻¹
  have he : ∀ z ∈ U, radial g ⟨γ z,S z⟩ = ⟨γ z,(c • S) z⟩ := by
    intro z hz
    change TotalSpace.mk' E (γ z) ((√|L z|)⁻¹ • S z) = _
    rw [hL z hz]
    rfl
  have hun : ∀ z ∈ U, UnitVector g ⟨γ z,(c • S) z⟩ := by
    intro z hz
    rw [← he z hz]
    exact radial_unit (show L z ≠ 0 by rwa [hL z hz])
  change (if L r = 0 then 0 else A.value (radial g ⟨γ r,S r⟩)) =
    (if L s = 0 then 0 else A.value (radial g ⟨γ s,S s⟩))
  rw [hL s hs, ite_eq_right hn, ite_eq_right hn, he r hr, he s hs]
  exact A.invariant γ _ U ho hc (fun z hz => (hp z hz).smul c) hun r hr s hs

/-- Pass from the weight on unit vectors to the smooth non-null extension
used to differentiate the speed. -/
def toParallelWeight : ParallelWeight g where
  value := A.extend
  smooth := A.extend_smooth
  invariant := A.extend_invariant

omit [T2Space M] in
theorem value_eq {u : TangentBundle I M} (hu : UnitVector g u) :
    A.toParallelWeight.value u = A.value u := by
  have hn : g u.1 u.2 u.2 ≠ 0 := by
    intro h
    unfold UnitVector at hu
    simp [h] at hu
  change A.extend u = A.value u
  rw [extend, ite_eq_right hn, radial_eq hu]

omit [T2Space M] in
theorem positive {u : TangentBundle I M} (hu : UnitVector g u) :
    0 < A.toParallelWeight.value u := by
  rw [A.value_eq hu]
  exact A.pos _ hu

end UnitWeight

end HarnackFlows
