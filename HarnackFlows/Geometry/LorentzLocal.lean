import HarnackFlows.Geometry.LorentzFrame
import HarnackFlows.Geometry.LorentzParallel

/-!
# Construction of local frames

Extend a basis by parallel sections of the flat augmented connection.
On a connected neighborhood the pairings of all these sections are
constant. Nondegeneracy thus gives an isomorphism at each point.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.Lorentz

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}

variable [IN.Boundaryless]

theorem local_frame (hc : HasConstSectCurv g 1) (p : N) : Nonempty (Local g p) := by
  let B := Module.finBasis ℝ (EN × ℝ)
  let m := Module.finrank ℝ (EN × ℝ)
  have he (i : Fin m) : ∃ s : N → EN × ℝ, s p = B i ∧
      CMDiff ∞ (T% (vec (IN := IN) s)) ∧ ContMDiff IN 𝓘(ℝ) ∞ (num s) ∧
      ∀ᶠ z in 𝓝 p, ∀ w : TangentSpace IN z,
        g.leviCivitaConnection (vec s) z w = -(num s z) • w ∧
        mvfderiv IN (num s) z w = g z w (vec s z) := by
    obtain ⟨Y,f,hY,hf,hy,hh,hd⟩ := hc.parallel p (B i).1 (B i).2
    exact ⟨fun z => (Y z,f z),Prod.ext hy hh,hY,hf,hd⟩
  choose s hs hsm hnum hder using he
  have := IN.locallyPathConnectedSpace_of_chartedSpace N
  obtain ⟨U,hu,ho,hp,hcU⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace N) p _ (eventually_all.mpr hder)
  have hσ (i : Fin m) : Parallel g U (s i) :=
    ⟨hsm i,hnum i,fun z hz w => (hu hz i w).1,fun z hz w => (hu hz i w).2⟩
  let P : (EN × ℝ) →ₗ[ℝ] (N → EN × ℝ) := B.constr ℝ s
  have hi (i : Fin m) : P (B i) = s i := B.constr_basis ℝ s i
  have hex (v : EN × ℝ) : Parallel g U (P v) ∧ P v p = v := by
    have H : v ∈ Submodule.span ℝ (range B) := by rw [B.span_eq]; trivial
    induction H using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      rw [hi]
      exact ⟨hσ i,hs i⟩
    | zero =>
      have hm : 0 < m := by simp [m,Module.finrank_prod]
      have h := (hσ ⟨0,hm⟩).smul 0
      rw [zero_smul] at h
      rw [map_zero]
      exact ⟨h,rfl⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact ⟨hx.1.add hy.1,congrArg₂ (· + ·) hx.2 hy.2⟩
    | smul a u _ h =>
      rw [map_smul]
      exact ⟨h.1.smul a,congrArg (a • ·) h.2⟩
  let T (z : N) : (EN × ℝ) →ₗ[ℝ] (EN × ℝ) := (LinearMap.proj z).comp P
  have hmetric (z : N) (hz : z ∈ U) (v w : EN × ℝ) :
      (fibre g z).B (T z v) (T z w) = (fibre g p).B v w := by
    have h := (hex v).1.pair (hex w).1 ho hcU.isPreconnected (Subset.refl _) (Subset.refl _) hz hp
    rw [(hex v).2,(hex w).2] at h
    exact h
  have hb (z : N) (hz : z ∈ U) : Bijective (T z) := by
    have hj : Injective (T z) := by
      refine (injective_iff_map_eq_zero _).mpr ?_
      intro v hv
      apply (fibre g p).nondeg
      intro w
      rw [← hmetric z hz,hv]
      simp
    exact ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hj⟩
  classical
  refine ⟨⟨U,ho,hp,fun z => if h : z ∈ U then LinearEquiv.ofBijective (T z) (hb z h)
    else LinearEquiv.refl _ _,?_⟩⟩
  intro u
  refine ⟨P u,(hex u).1,fun z hz => ?_⟩
  rw [dite_eq_left hz]
  rfl

end HarnackFlows.Lorentz
