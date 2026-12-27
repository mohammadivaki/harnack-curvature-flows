import HarnackFlows.Curvature.InvariantOperator
import TauCeti.Analysis.Matrix.PosDef

/-!
# Proposition 2.4 for any smooth symmetric function

Symmetrize both input matrices. On the open set where the metric
is positive definite and the generalized eigenvalues lie in $Γ$,
the two-form function is jointly smooth. This conclusion and its
derivative formula do not need an extension to complex spectra.
-/

open Filter Function Set Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackFlows.Invariant

open OperatorCurvatureFn

variable {n : ℕ} {g h : Mat n} {Γ : Set (Tuple n)} {f : Tuple n → ℝ}

theorem symm_hermitian (h : Mat n) : (matSym h).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, matSym, transpose_smul,
    transpose_add,transpose_transpose,add_comm]

theorem metric_open : IsOpen {g : Mat n | (matSym g).PosDef} := by
  let S : Mat n → selfAdjoint (Mat n) :=
    fun m => ⟨matSym m,Matrix.isHermitian_iff_isSelfAdjoint.mp (symm_hermitian m)⟩
  have hc : Continuous S := matSym_smooth.continuous.subtype_mk _
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hc

theorem hermitian_eigenbasis (hs : h.IsHermitian) :
    ∃ U : Mat n, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ h = U * diagonal hs.eigenvalues * Uᴴ := by
  refine ⟨hs.eigenvectorUnitary,hs.eigenvectorUnitary.property.1,hs.eigenvectorUnitary.property.2,?_⟩
  exact hs.spectral_theorem

theorem metric_basis (hg : g.PosDef) : ∃ U : Mat n, Uᴴ * g * U = 1 := by
  obtain ⟨U,hu,_,he⟩ := hermitian_eigenbasis hg.1
  let T := diagonal fun i => (Real.sqrt (hg.1.eigenvalues i))⁻¹
  have ht : Tᴴ = T := by rw [show T = _ from rfl,diagonal_conjTranspose,star_trivial]
  have hh : T * diagonal hg.1.eigenvalues * T = 1 := by
    unfold T
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg diagonal
    funext i
    change (Real.sqrt (hg.1.eigenvalues i))⁻¹ * hg.1.eigenvalues i *
      (Real.sqrt (hg.1.eigenvalues i))⁻¹ = 1
    have hi := hg.eigenvalues_pos i
    field_simp
    exact (Real.sq_sqrt hi.le).symm
  refine ⟨U * T,?_⟩
  rw [conjTranspose_mul,ht,he]
  have hu' (W : Mat n) : Uᴴ * (U * W) = W := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  simp only [Matrix.mul_assoc,hu']
  rwa [← Matrix.mul_assoc]

theorem generalized_eigenbasis (hg : g.PosDef) (hh : h.IsHermitian) :
    ∃ (x : Tuple n) (U V : Mat n), V * U = 1 ∧ U * V = 1 ∧
      Uᵀ * g * U = 1 ∧ g⁻¹ * h = U * diagonal x * V := by
  obtain ⟨A,hA⟩ := metric_basis hg
  have hAi : A * (Aᴴ * g) = 1 := mul_eq_one_comm.mp hA
  have hg' : g⁻¹ = A * Aᴴ := Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc,hAi])
  obtain ⟨U,hu,hu',he⟩ := hermitian_eigenbasis (Matrix.isHermitian_conjTranspose_mul_mul A hh)
  have hA' (X : Mat n) : Aᴴ * (g * (A * X)) = X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hA,Matrix.one_mul]
  have hu'' (X : Mat n) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc,hu',Matrix.one_mul]
  refine ⟨(Matrix.isHermitian_conjTranspose_mul_mul A hh).eigenvalues,A*U,Uᴴ*(Aᴴ*g),?_,?_,?_,?_⟩
  · simp only [Matrix.mul_assoc,hA',hu]
  · rw [Matrix.mul_assoc,hu'',hAi]
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial,conjTranspose_mul]
    simp only [Matrix.mul_assoc,hA',hu]
  · rw [hg']
    have hv : A * ((Aᴴ * h * A) * (Aᴴ * g)) = A * Aᴴ * h := by
      rw [Matrix.mul_assoc (Aᴴ * h),hAi,Matrix.mul_one,Matrix.mul_assoc]
    conv_lhs => rw [← hv,he]
    simp only [Matrix.mul_assoc]

def admissible (Γ : Set (Tuple n)) : Set (Tuple n) := (P n '' Γᶜ)ᶜ

theorem admissible_open (ho : IsOpen Γ) : IsOpen (admissible Γ) :=
  (powerSum_proper.isClosedMap _ ho.isClosed_compl).isOpen_compl

theorem admissible_iff (hΓ : Stable Γ) (x : Tuple n) : P n x ∈ admissible Γ ↔ x ∈ Γ := by
  constructor
  · intro h
    exact by_contra fun hn => h ⟨x,hn,rfl⟩
  · rintro hx ⟨y,hy,he⟩
    obtain ⟨σ,rfl⟩ := (powerSum_eq_iff y x).mp he
    exact hy (hΓ x hx σ)

def shape (b : Mat n × Mat n) := (matSym b.1)⁻¹ * matSym b.2

def pairDomain (Γ : Set (Tuple n)) :=
  {b : Mat n × Mat n | (matSym b.1).PosDef ∧ powerSumMatMap n (shape b) ∈ admissible Γ}

def pairVal (f : Tuple n → ℝ) := val f ∘ shape

theorem shape_smooth {z : Mat n × Mat n} (hg : (matSym z.1).PosDef) :
    ContDiffAt ℝ ∞ shape z := by
  have hi : ContDiffAt ℝ ∞ (fun M : Mat n => M⁻¹) (matSym z.1) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    simpa only [IsUnit.unit_spec] using (contDiffAt_ringInverse (n := ∞) ℝ hg.isUnit.unit)
  exact (hi.comp z (matSym_smooth.contDiffAt.comp z contDiffAt_fst)).mul
    (matSym_smooth.contDiffAt.comp z contDiffAt_snd)

theorem pairDomain_open (ho : IsOpen Γ) : IsOpen (pairDomain Γ) := by
  refine isOpen_iff_mem_nhds.mpr fun b hb => ?_
  have h₁ := metric_open.mem_nhds (show (matSym b.1).PosDef from hb.1)
  have h₂ := (admissible_open ho).mem_nhds hb.2
  have h₃ : {p : Mat n × Mat n | (matSym p.1).PosDef} ∈ 𝓝 b := continuousAt_fst h₁
  have h₄ : {p | powerSumMatMap n (shape p) ∈ admissible Γ} ∈ 𝓝 b :=
    (shape_smooth hb.1).continuousAt ((contDiff_powerSumMatMap n).continuous.continuousAt h₂)
  exact inter_mem h₃ h₄

theorem pair_basis (b : Mat n × Mat n) (hb : b ∈ pairDomain Γ) :
    ∃ (x : Tuple n) (U V : Mat n), x ∈ Γ ∧ V * U = 1 ∧ U * V = 1 ∧
      Uᵀ * matSym b.1 * U = 1 ∧ shape b = U * diagonal x * V := by
  obtain ⟨x,U,V,hVU,hUV,hg,h⟩ := generalized_eigenbasis hb.1 (symm_hermitian b.2)
  change shape b = _ at h
  refine ⟨x,U,V,?_,hVU,hUV,hg,h⟩
  have hm := hb.2
  rw [h,powerSumMatMap_conj _ _ _ _ hVU hUV,powerSumMatMap_diagonal] at hm
  exact by_contra fun hn => hm ⟨x,hn,rfl⟩

theorem shape_mapsTo : MapsTo shape (pairDomain Γ) (domain Γ) := by
  intro b hb
  obtain ⟨x,U,V,hx,hVU,hUV,_,he⟩ := pair_basis b hb
  rw [he]
  exact mem_domain hx hVU hUV

theorem prop_2_4_smooth (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ContDiffOn ℝ ∞ (pairVal f) (pairDomain Γ) :=
  (val_smooth ho hΓ hs hf).comp
    (fun _ hb => (shape_smooth hb.1).contDiffWithinAt) shape_mapsTo

theorem pairVal_operator (F : OperatorCurvatureFn n Γ) (hb : (g,h) ∈ pairDomain Γ) :
    pairVal F.Φ (g,h) = F.bilinVal (matSym g) h := by
  obtain ⟨x,U,V,hx,hVU,hUV,_,he⟩ := pair_basis (g,h) hb
  change val F.Φ (shape (g,h)) = F.val (shape (g,h))
  rw [he]
  exact val_eq_operator F hx hVU hUV

variable {x : Tuple n} {U V : Mat n}

theorem derivative_pair_agrees (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    (hb : (g,h) ∈ pairDomain Γ) (hx : x ∈ Γ)
    (hVU : V * U = 1) (hUV : U * V = 1) (he : shape (g,h) = U * diagonal x * V) :
    ∃ F : OperatorCurvatureFn n Γ, fderiv ℝ F.Φ x = fderiv ℝ f x ∧
      shape (g,h) ∈ F.Ω ∧
      fderiv ℝ (fun z => pairVal f (g,z)) h = fderiv ℝ (F.bilinVal (matSym g)) h := by
  obtain ⟨F,_,_,hd,hw⟩ := first_jet ho hΓ hs hf hx
  obtain ⟨hm,_,hd'⟩ := hw (shape (g,h)) (by
    rw [he,powerSumMatMap_conj _ _ _ _ hVU hUV,powerSumMatMap_diagonal])
  refine ⟨F,hd,hm,?_⟩
  let L : Mat n → Mat n := fun z => shape (g,z)
  have hl : DifferentiableAt ℝ L h :=
    ((contDiff_const (c := (matSym g)⁻¹)).mul matSym_smooth).differentiable (by simp) h
  have hn : ∀ᶠ z in 𝓝 h, L z ∈ domain Γ := by
    have hc : ContinuousAt (fun z : Mat n => (g,z)) h := by fun_prop
    filter_upwards [hc ((pairDomain_open ho).mem_nhds hb)] with z hz
    exact shape_mapsTo hz
  have hd₁ := hd'.comp_hasFDerivAt (f := L) h hl.hasFDerivAt hn
  have hd₂ := ((F.contDiffAt_val hm).differentiableAt (by simp)).hasFDerivAt.comp (f := L) h
    hl.hasFDerivAt
  exact hd₁.fderiv.trans hd₂.fderiv.symm

theorem prop_2_4_derivative (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    (hb : (g,h) ∈ pairDomain Γ) (hx : x ∈ Γ)
    (hVU : V * U = 1) (hUV : U * V = 1) (he : shape (g,h) = U * diagonal x * V)
    (a : Mat n) :
    fderiv ℝ (fun z => pairVal f (g,z)) h a =
      (U * diagonal (fun i => partialAt f i x) * V * ((matSym g)⁻¹ * matSym a)).trace := by
  obtain ⟨F,hd,hm,he'⟩ := derivative_pair_agrees ho hΓ hs hf hb hx hVU hUV he
  rw [he',F.fderiv_bilinVal_apply (g := matSym g) (h := h) hm]
  unfold shape at he
  rw [he,F.gradOp_conj _ _ _ hVU hUV,F.gradOp_diagonal hx,hd]
  rfl

theorem prop_2_7_derivative (ho : IsOpen Γ) (hΓ : Stable Γ)
    (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ)
    (hb : (g,h) ∈ pairDomain Γ) (hm : ∀ x ∈ Γ, ∀ i, 0 < partialAt f i x)
    {v : Tuple n} (hv : v ≠ 0) :
    0 < fderiv ℝ (fun z => pairVal f (g,z)) h (vecMulVec v v) := by
  obtain ⟨x,U,V,hx,hVU,hUV,hg,he⟩ := pair_basis (g,h) hb
  obtain ⟨F,hd,_,he'⟩ := derivative_pair_agrees ho hΓ hs hf hb hx hVU hUV he
  rw [he']
  exact F.prop_2_7_derivative hx hVU hUV hg he (by rw [hd]; exact hm x hx) hv

end HarnackFlows.Invariant

