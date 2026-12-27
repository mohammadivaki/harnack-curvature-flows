import HarnackFlows.Geometry.NullRigidity
import HarnackFlows.Geometry.LorentzCover
import HarnackFlows.Geometry.LorentzGlobal
import HarnackFlows.Geometry.LorentzLocal
import HarnackFlows.Geometry.LorentzRealization
import HarnackFlows.Harnack.ConstantCurvatureSpeed

/-!
# The Lorentzian estimate on a complete connected slice

In the compact case we use the argument of §5. In the noncompact case
we lift a single slice to its universal cover. The parallel frame on the
augmented bundle realizes this slice in the de Sitter quadric. The two
null fields then show that every principal curvature is one.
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
  [I.Boundaryless] [PreconnectedSpace M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless] {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  {n : ℕ}


namespace Hypersurface

variable (D : Hypersurface I M gN) {t : ℝ}

/-- The rigidity alternative for a complete slice of a Lorentzian space form. -/
theorem identity_of_noncompact (hd : 2 ≤ Module.finrank ℝ E) (hcurv : HasConstSectCurv gN 1)
    (ht : t ∈ Ioo 0 D.T) (hs : D.σ = -1) (hc : D.CompleteAt t ht) (hn : ¬ CompactSpace M)
    (hκ : ∀ x (v : TangentSpace I x), v ≠ 0 → ∀ k : ℝ, D.W (x,t) v = k • v → k ≤ 1)
    (x : M) : D.W (x,t) = LinearMap.id := by
  refine D.W_eq_id_of_simplyConnected ht hs hc hn hκ ?_ x
  intro Y _ _ _ _ _ P ht' hs' hc' hn' hκ' y
  let _ := I.locallyPathConnectedSpace_of_chartedSpace Y
  obtain ⟨b,⟨G⟩⟩ := Lorentz.global_frame (P.slice_smooth ht').continuous
    (fun p => (Lorentz.local_frame hcurv p).some)
  let R := P.deSitterLift_of_global ht' hs' G
  let S := R.nullSlice ht' hκ'
  exact R.W_eq_id_of_null ht' hκ' (S.vanish hd hc' hn') y

variable {D} {F : PrincipalSpeed n} {p : ℝ} {A : UnitWeight gN}

/-- Theorem 1.7(ii) with completeness of the induced metric. -/
theorem theorem_1_7_lorentz_complete
    (h : D.PrincipalFlow F p (fun _ => 1) (fun _ => 0) A)
    (hd : 2 ≤ n) (hc : HasConstSectCurv gN 1) (hs : D.σ = -1) (hM : D.Complete)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hκ : ∀ y, ∀ t ∈ Ioo 0 D.T, ∀ v : TangentSpace I y, v ≠ 0 →
      ∀ k : ℝ, D.W (y,t) v = k • v → k ≤ 1)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    0 ≤ deriv (D.f y) t - D.gradientTerm y t + p / ((p + 1) * t) * D.f y t := by
  by_cases hn : CompactSpace M
  · exact theorem_1_7_principal h hc hp hp₁ hF (Or.inr ⟨hs,hκ⟩) y t ht
  apply theorem_1_7_of_W_id h _ hp y t ht
  intro z r hr v
  rw [D.identity_of_noncompact (h.dimension.symm ▸ hd) hc hr hs (hM r hr) hn
    (fun a => hκ a r hr) z,LinearMap.id_apply]

end Hypersurface

namespace NormalStaticFlow

variable (x : NormalStaticFlow I M gN) (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)
  {F : OperatorCurvatureFn n (posCone n)} {p : ℝ} {A : ParallelWeight gN}

/-- Theorem 5.7 for complete connected spacelike hypersurfaces. -/
theorem theorem_5_7_complete (h : x.SpeedLaw F p (fun _ => 1) (fun _ => 0) A)
    (hn : 2 ≤ n) (hc : HasConstSectCurv gN 1) (hσ : x.σ = -1) (hM : (x.surface hd).Complete)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hκ : ∀ y, ∀ t, ∀ ht : t ∈ Ioo 0 x.T, ∀ v : TangentSpace I y,
      x.h (y,t) v v ≤ x.gMetric t ht y v v)
    (y : M) (t : ℝ) (ht : t ∈ Ioo 0 x.T) : 0 ≤ t * x.u y t + p / (p + 1) := by
  by_cases hm : CompactSpace M
  · let L := h.flow ht contMDiff_const (.inr ⟨rfl,hc⟩)
    exact L.theorem_5_7_lorentz_spaceform hc isCompact_univ
      (fun z _ _ => ⟨z,mem_univ _,rfl⟩) hσ hp hp₁ rfl hF hκ y t ht
  apply x.theorem_5_7_of_W_id hd h _ hp y t ht
  intro z r hr v
  let D := x.surface hd
  have hb (a : M) (w : TangentSpace I a) (hw : w ≠ 0) (k : ℝ)
      (he : D.W (a,r) w = k • w) : k ≤ 1 := by
    have hu := hκ a r hr w
    rw [x.hgMetric_eq] at hu
    change D.second (a,r) w w ≤ D.first (a,r) w w at hu
    rw [← D.first_W (q := (a,r)) hr,he,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul] at hu
    exact (mul_le_iff_le_one_left (show 0 < D.first (a,r) w w from D.spacelike (a,r) hr w hw)).mp hu
  exact DFunLike.congr_fun (D.identity_of_noncompact (h.dimension.symm ▸ hn) hc hr hσ
    (hM r hr) hm hb z) v

end NormalStaticFlow

end HarnackFlows
