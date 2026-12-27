import HarnackFlows.Geometry.InducedConnection
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The dual hypersurfaces in Theorems 4.1–4.3

The ambient scalar product has either signature. The signs in the
Gauss formula are the squared lengths of the two normal directions.
The Gauss map interchanges these directions and inverts the Weingarten
map. The integer k in the regularity statements stands for m − 1.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace HarnackFlows.ConvexSlice

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} (D : ConvexSlice E M b)

local notation "I" => 𝓘(ℝ,E)

/-- The dual immersion has position Z and normal X. -/
def dual (hz : ContMDiff I 𝓘(ℝ,A) 2 D.Z) : ConvexSlice E M b where
  dim := D.dim
  σ := D.τ
  τ := D.σ
  hσ := D.hτ
  hτ := D.hσ
  X := D.Z
  Z := D.X
  hX := hz
  hZ := D.hX.of_le (by norm_num)
  position := D.unit
  unit := D.position
  orthogonal x := (b.symm _ _).trans (D.orthogonal x)
  normal := D.dZ_normal
  convex x v hv := by rw [b.symm]; exact D.convex x v hv

variable (hz : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) 2 D.Z)

omit [FiniteDimensional ℝ A] in
theorem dual_h (x : M) (v w : TangentSpace I x) :
    (D.dual hz).h x v w = D.h x v w :=
  (b.symm (D.dx x v) (D.dz x w)).trans (D.h_symm x w v)

section
omit [IsManifold I 2 M] [T2Space M]

theorem dual_spacelike (hs : D.Spacelike) : (D.dual hz).Spacelike :=
  D.polar_spacelike hs

/-- The Weingarten operator in the common parameter space. -/
def shape (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (D.projection x).comp (D.dz x)

theorem weingarten (x : M) (v : TangentSpace I x) :
    D.dx x (D.shape x v) = D.dz x v := by
  rw [shape, ContinuousLinearMap.comp_apply, D.dx_projection, D.tangential_apply,
    D.dZ_normal, b.symm (D.Z x), D.dZ_orthogonal]
  simp

theorem g_shape (x : M) (v w : TangentSpace I x) : D.g x (D.shape x v) w = D.h x v w := by
  rw [g, D.weingarten]
  rfl

theorem shape_injective (x : M) : Injective (D.shape x) := by
  intro u v he
  exact D.dZ_injective x (by rw [← D.weingarten x u, ← D.weingarten x v, he])

theorem dual_shape (x : M) :
    LeftInverse ((D.dual hz).shape x) (D.shape x) ∧
    RightInverse ((D.dual hz).shape x) (D.shape x) := by
  constructor
  · intro v
    apply (D.dual hz).dX_injective x
    rw [(D.dual hz).weingarten]
    exact D.weingarten x v
  · intro v
    apply D.dX_injective x
    rw [D.weingarten]
    exact (D.dual hz).weingarten x v

theorem principal_pos (hs : D.Spacelike) {x : M} {v : TangentSpace I x} {κ : ℝ}
    (hv : v ≠ 0) (he : D.shape x v = κ • v) : 0 < κ := by
  have hp : 0 < D.g x (D.shape x v) v := by rw [D.g_shape]; exact D.convex x v hv
  rw [he, g, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hp
  exact pos_of_mul_pos_left hp (hs x v hv).le

/-- Each principal direction remains principal, with reciprocal curvature. -/
theorem dual_principal {x : M} {v : TangentSpace I x} {κ : ℝ}
    (hv : v ≠ 0) (he : D.shape x v = κ • v) :
    (D.dual hz).shape x v = κ⁻¹ • v := by
  have hn : κ ≠ 0 := by
    intro h
    rw [h, zero_smul] at he
    exact hv (D.shape_injective x (he.trans (map_zero _).symm))
  apply D.shape_injective x
  rw [(D.dual_shape hz x).2 v, map_smul, he, inv_smul_smul₀ hn]

end


private theorem eigenframe {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hn : Module.finrank ℝ V = n) (G : V → V → ℝ) (W : V →ₗ[ℝ] V)
    (hs : ∀ u v, G u v = G v u) (ha : ∀ u v w, G (u+v) w = G u w + G v w)
    (hm : ∀ r : ℝ, ∀ u v, G (r • u) v = r * G u v) (hp : ∀ u, u ≠ 0 → 0 < G u u)
    (hw : ∀ u v, G (W u) v = G u (W v)) :
    ∃ (e : Module.Basis (Fin n) ℝ V) (κ : Fin n → ℝ),
      (∀ i j, G (e i) (e j) = if i = j then 1 else 0) ∧ (∀ i, W (e i) = κ i • e i) := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := G
      conj_inner_symm := fun u v => by simpa using hs v u
      add_left := ha
      smul_left := fun u v r => by simpa using hm r u v
      re_inner_nonneg := fun u => by
        change 0 ≤ G u u
        by_cases h : u = 0
        · subst u
          simpa using le_of_eq (hm 0 0 0).symm
        exact (hp u h).le
      definite := fun u hu => by_contra fun h => (hp u h).ne' hu }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hw' : W.IsSymmetric := hw
  let e := hw'.eigenvectorBasis hn
  exact ⟨e.toBasis, hw'.eigenvalues hn,
    fun i j => (orthonormal_iff_ite (v := e)).mp e.orthonormal i j,
    hw'.apply_eigenvectorBasis hn⟩

/-- A common frame of principal directions for the two immersions. -/
theorem principal_frame (hs : D.Spacelike) (x : M) :
    ∃ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
      (κ : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 < κ i) ∧
      (∀ i j, D.g x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, D.shape x (e i) = κ i • e i) ∧
      (∀ i, (D.dual hz).shape x (e i) = (κ i)⁻¹ • e i) := by
  let hfd : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have he : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hsym (u v : TangentSpace I x) : D.g x u v = D.g x v u := b.symm _ _
  have hw (u v : TangentSpace I x) : D.g x (D.shape x u) v = D.g x u (D.shape x v) := by
    rw [D.g_shape, hsym, D.g_shape, D.h_symm]
  obtain ⟨e,κ,ho,hκ⟩ := eigenframe he (D.g x) (D.shape x).toLinearMap hsym
    (by intros; simp [g]) (by intros; simp [g]) (hs x) hw
  exact ⟨e,κ,fun i => D.principal_pos hs (e.ne_zero i) (hκ i),ho,hκ,
    fun i => D.dual_principal hz (e.ne_zero i) (hκ i)⟩

theorem dual_gauss {U : ∀ x : M, TangentSpace I x} {x : M}
    (hU : MDiffAt (T% U) x) (v : TangentSpace I x) :
    mvfderiv I ((D.dual hz).push U) x v =
      D.dz x ((D.dual hz).connection U x v) -
        (D.τ * (D.dual hz).g x v (U x)) • D.Z x -
        (D.σ * D.h x v (U x)) • D.X x := by
  rw [← D.dual_h hz]
  exact (D.dual hz).gauss hU v


/-- The common conclusions of §4, with σ the sign of the position and
τ the sign of the normal. The two connections are induced from the flat
connection and are torsion free and metric compatible. -/
structure Duality (k : ℕ∞ω) (σ τ : ℝ) : Prop where
  position : ∀ x, b.B (D.X x) (D.X x) = σ
  unit : ∀ x, b.B (D.Z x) (D.Z x) = τ
  regular : ContMDiff I 𝓘(ℝ,A) 2 D.Z
  embedding : Manifold.IsSmoothEmbedding I 𝓘(ℝ,A) k D.Z
  closed : IsClosedEmbedding D.Z
  connected : IsConnected (range D.Z)
  spacelike : (D.dual regular).Spacelike
  support : ∀ x y, y ≠ x → b.B (D.X y) (D.Z x) < 0
  polar : range D.Z = {u : A | b.B u u = τ ∧ (⨆ y : M, b.B (D.X y) u) = 0}
  fundamental : ∀ x v w, (D.dual regular).h x v w = D.h x v w
  strict : ∀ x v, v ≠ 0 → 0 < (D.dual regular).h x v v
  gauss : ∀ (U : ∀ x : M, TangentSpace I x) (x : M), MDiffAt (T% U) x →
    ∀ v, mvfderiv I ((D.dual regular).push U) x v =
      D.dz x ((D.dual regular).connection U x v) -
        (τ * (D.dual regular).g x v (U x)) • D.Z x -
        (σ * D.h x v (U x)) • D.X x
  principal : ∀ x, ∃ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
      (κ : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 < κ i) ∧
      (∀ i j, D.g x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, D.shape x (e i) = κ i • e i) ∧
      (∀ i, (D.dual regular).shape x (e i) = (κ i)⁻¹ • e i)

variable [CompactSpace M] [ConnectedSpace M] {k : ℕ∞ω} [ENat.LEInfty k]
  [IsManifold 𝓘(ℝ,E) (k+1) M]

theorem duality (hd : 2 ≤ Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X) (hs : D.Spacelike) :
    D.Duality k D.σ D.τ := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  have hz2 := (D.normal_regularity hk1 hx).of_le hk
  obtain ⟨he,hc⟩ := D.embedding_of_position hd hk1 hx
  refine ⟨D.position,D.unit,hz2,he,hc,isConnected_range he.contMDiff.continuous,
    D.dual_spacelike hz2 hs,fun _ _ hn => D.strict_support hd hn,D.polar_set hd,
    D.dual_h hz2, (D.dual hz2).convex, ?_, D.principal_frame hz2 hs⟩
  exact fun _ _ hU v => D.dual_gauss hz2 hU v

/-- Theorem 4.1. In the sphere both squared normal lengths are one. -/
theorem theorem_4_1 (hd : 2 ≤ Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X)
    (hp : ∀ v : A, v ≠ 0 → 0 < b.B v v)
    (hσ : D.σ = 1) (hτ : D.τ = 1) : D.Duality k 1 1 := by
  have hs : D.Spacelike := fun x v hv =>
    hp _ (fun he => hv (D.dX_injective x (he.trans (map_zero _).symm)))
  simpa only [hσ,hτ] using D.duality hd hk hx hs

/-- Theorem 4.2. The polar of a hyperbolic hypersurface is spacelike
and achronal in de Sitter space. Its normal is the original position,
with the time orientation of the chosen hyperboloid sheet. -/
theorem theorem_4_2 (hd : 2 ≤ Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X) (hs : D.Spacelike)
    (hσ : D.σ = -1) (hτ : D.τ = 1) :
    D.Duality k (-1) 1 ∧ b.Achronal (range D.Z) := by
  exact ⟨by simpa only [hσ,hτ] using D.duality hd hk hx hs, D.achronal hd hs hτ⟩

/-- Theorem 4.3. The future normal of a spacelike de Sitter hypersurface
is an embedding into the future sheet of the hyperboloid. -/
theorem theorem_4_3 (hd : 2 ≤ Module.finrank ℝ E) (hk : 2 ≤ k)
    (hx : ContMDiff I 𝓘(ℝ,A) (k+1) D.X) (hs : D.Spacelike)
    (hσ : D.σ = 1) (hτ : D.τ = -1) (time : A →L[ℝ] ℝ)
    (hf : ∀ x, 0 < time (D.Z x)) :
    D.Duality k 1 (-1) ∧ range D.Z ⊆ {u | b.B u u = -1 ∧ 0 < time u} := by
  refine ⟨by simpa only [hσ,hτ] using D.duality hd hk hx hs, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨(D.unit x).trans hτ,hf x⟩

end HarnackFlows.ConvexSlice
