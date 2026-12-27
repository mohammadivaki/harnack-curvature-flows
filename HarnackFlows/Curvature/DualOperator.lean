import HarnackFlows.Curvature.OperatorFunctions
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The dual operator curvature function

The Gauss map replaces each principal curvature by its reciprocal. Newton's identities
express the elementary symmetric functions in terms of the first n power sums.
Taking complements in the elementary symmetric functions gives the corresponding
functions of the reciprocals. The reverse Newton recurrence then yields all power
sums required by the original operator, even if it uses more than n of them.
-/

open Filter Finset Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.OperatorCurvatureFn

variable {n : ℕ}

/-- An analytic expression in the first n power sums, required only near their values
on the positive cone. -/
private def PowerSumExpr (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ G : (Fin n → ℝ) → ℝ, ∀ x ∈ posCone n,
    G (powerSumMap n x) = g x ∧ ContDiffAt ℝ ω G (powerSumMap n x)

namespace PowerSumExpr

variable {g h : (Fin n → ℝ) → ℝ}

private theorem congr (hg : PowerSumExpr g) (heq : ∀ x ∈ posCone n, g x = h x) :
    PowerSumExpr h := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨G, fun x hx => ⟨(hG x hx).1.trans (heq x hx), (hG x hx).2⟩⟩

private theorem const (c : ℝ) : PowerSumExpr (n := n) (fun _ => c) :=
  ⟨fun _ => c, fun _ _ => ⟨rfl, contDiffAt_const⟩⟩

private theorem mul (hg : PowerSumExpr g) (hh : PowerSumExpr h) :
    PowerSumExpr (fun x => g x * h x) := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, hH⟩ := hh
  exact ⟨fun z => G z * H z, fun x hx =>
    ⟨congrArg₂ (· * ·) (hG x hx).1 (hH x hx).1, (hG x hx).2.mul (hH x hx).2⟩⟩

private theorem sub (hg : PowerSumExpr g) (hh : PowerSumExpr h) :
    PowerSumExpr (fun x => g x - h x) := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, hH⟩ := hh
  exact ⟨fun z => G z - H z, fun x hx =>
    ⟨congrArg₂ (· - ·) (hG x hx).1 (hH x hx).1, (hG x hx).2.sub (hH x hx).2⟩⟩

private theorem div (hg : PowerSumExpr g) (hh : PowerSumExpr h)
    (hne : ∀ x ∈ posCone n, h x ≠ 0) : PowerSumExpr (fun x => g x / h x) := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, hH⟩ := hh
  refine ⟨fun z => G z / H z, fun x hx =>
    ⟨congrArg₂ (· / ·) (hG x hx).1 (hH x hx).1, (hG x hx).2.fun_div (hH x hx).2 ?_⟩⟩
  rw [(hH x hx).1]
  exact hne x hx

private theorem sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, PowerSumExpr (f i)) : PowerSumExpr (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (n := n) 0)
  | @insert i s hi ih =>
    obtain ⟨G, hG⟩ := hf i (mem_insert_self _ _)
    obtain ⟨H, hH⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    refine ⟨fun z => G z + H z, fun x hx => ⟨?_, (hG x hx).2.add (hH x hx).2⟩⟩
    dsimp only
    rw [sum_insert hi, (hG x hx).1, (hH x hx).1]

private theorem coord {k : ℕ} (hk : 0 < k) (hle : k ≤ n) :
    PowerSumExpr (powerSumVec (n := n) k) := by
  let i : Fin n := ⟨k - 1, by omega⟩
  refine ⟨fun z => z i, fun x _ =>
    ⟨?_, (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffAt⟩⟩
  change powerSumVec (k - 1 + 1) x = _
  rw [Nat.sub_add_cancel hk]

end PowerSumExpr

private def elementary (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : Finset (Fin n)), ∏ i ∈ s, x i

private theorem eval_elementary (k : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k) = elementary k x := by
  simp [MvPolynomial.esymm, elementary]

private theorem eval_powerSum (k : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (MvPolynomial.psum (Fin n) ℝ k) = powerSumVec k x := by
  simp [MvPolynomial.psum, powerSumVec]

private theorem newton_elementary (k : ℕ) (x : Fin n → ℝ) :
    (k : ℝ) * elementary k x = (-1 : ℝ) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1 : ℝ) ^ a.1 * elementary a.1 x * powerSumVec a.2 x := by
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    eval_elementary, eval_powerSum] using
      congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)

private theorem newton_powerSum (k : ℕ) (hk : 0 < k) (x : Fin n → ℝ) :
    powerSumVec k x = (-1 : ℝ) ^ (k + 1) * k * elementary k x -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : ℝ) ^ a.1 * elementary a.1 x * powerSumVec a.2 x := by
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, map_sub,
    eval_elementary, eval_powerSum] using
      congrArg (MvPolynomial.eval x) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℝ k hk)

private theorem elementary_zero_of_lt {k : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    elementary k x = 0 := by
  rw [elementary, powersetCard_eq_empty.mpr (by simpa using hk), sum_empty]

private theorem elementary_top (x : Fin n → ℝ) : elementary n x = ∏ i, x i := by
  have h : powersetCard n (univ : Finset (Fin n)) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  rw [elementary, h, sum_singleton]

private theorem elementary_inv {k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : x ∈ posCone n) :
    elementary k (fun i => (x i)⁻¹) = elementary (n - k) x / elementary n x := by
  rw [elementary_top, elementary, elementary, Finset.sum_div]
  refine sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_ (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _) ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hs).2]⟩
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hs).2, Nat.sub_sub_self hk]⟩
  · intro s _
    have hs : ∏ i ∈ s, x i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (hx i).ne')
    have hu : ∏ i, x i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (hx i).ne')
    rw [prod_inv_distrib, eq_div_iff hu, ← prod_mul_prod_compl s x, inv_mul_cancel_left₀ hs]

private theorem elementary_expr (k : ℕ) :
    PowerSumExpr (elementary (n := n) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkn : n < k
    · exact (PowerSumExpr.const 0).congr fun x _ => (elementary_zero_of_lt hkn x).symm
    by_cases hk : k = 0
    · subst k
      refine (PowerSumExpr.const 1).congr fun x _ => ?_
      rw [← eval_elementary, MvPolynomial.esymm_zero, map_one]
    have hsum : PowerSumExpr (n := n) (fun x =>
        ∑ a ∈ antidiagonal k with a.1 < k,
          (-1 : ℝ) ^ a.1 * elementary a.1 x * powerSumVec a.2 x) := by
      refine PowerSumExpr.sum _ (fun (a : ℕ × ℕ) x =>
        (-1 : ℝ) ^ a.1 * elementary a.1 x * powerSumVec a.2 x) ?_
      intro a ha
      obtain ⟨ha', halt⟩ := mem_filter.mp ha
      have hsum := mem_antidiagonal.mp ha'
      exact ((PowerSumExpr.const _).mul (ih a.1 halt)).mul
        (PowerSumExpr.coord (k := a.2) (by omega) (by omega))
    have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    refine (((PowerSumExpr.const ((-1 : ℝ) ^ (k + 1))).mul hsum).div
      (PowerSumExpr.const (k : ℝ)) (fun _ _ => hne)).congr ?_
    intro x _
    rw [← newton_elementary, mul_div_cancel_left₀ _ hne]

private theorem elementary_inv_expr (k : ℕ) :
    PowerSumExpr (n := n) (fun x => elementary k (fun i => (x i)⁻¹)) := by
  by_cases hk : k ≤ n
  · have hne : ∀ x ∈ posCone n, elementary n x ≠ 0 := by
      intro x hx
      rw [elementary_top]
      exact prod_ne_zero_iff.mpr fun i _ => (hx i).ne'
    exact ((elementary_expr (n - k)).div (elementary_expr n) hne).congr
      fun x hx => (elementary_inv hk x hx).symm
  · exact (PowerSumExpr.const 0).congr
      fun x _ => (elementary_zero_of_lt (lt_of_not_ge hk) _).symm

private theorem powerSum_inv_expr (k : ℕ) :
    PowerSumExpr (n := n) (fun x => powerSumVec k (fun i => (x i)⁻¹)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      exact (PowerSumExpr.const (n : ℝ)).congr fun x _ => by simp [powerSumVec]
    have hsum : PowerSumExpr (n := n) (fun x =>
        ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1 : ℝ) ^ a.1 * elementary a.1 (fun i => (x i)⁻¹) *
            powerSumVec a.2 (fun i => (x i)⁻¹)) := by
      refine PowerSumExpr.sum _ (fun (a : ℕ × ℕ) x =>
        (-1 : ℝ) ^ a.1 * elementary a.1 (fun i => (x i)⁻¹) *
          powerSumVec a.2 (fun i => (x i)⁻¹)) ?_
      intro a ha
      obtain ⟨ha', ha''⟩ := mem_filter.mp ha
      have ha₁ := (Set.mem_Ioo.mp ha'').1
      have hsum := mem_antidiagonal.mp ha'
      exact ((PowerSumExpr.const _).mul (elementary_inv_expr a.1)).mul (ih a.2 (by omega))
    exact (((PowerSumExpr.const ((-1 : ℝ) ^ (k + 1) * k)).mul
      (elementary_inv_expr k)).sub hsum).congr
      fun x _ => (newton_powerSum k (Nat.pos_of_ne_zero hk) _).symm

/-- The reciprocal power sums are analytic in the first n power sums near the
image of the positive cone. -/
theorem exists_reciprocal_powerSumMap (n m : ℕ) :
    ∃ P : (Fin n → ℝ) → (Fin m → ℝ), ∀ x ∈ posCone n,
      P (powerSumMap n x) = powerSumMap m (fun i => (x i)⁻¹) ∧
      ContDiffAt ℝ ω P (powerSumMap n x) := by
  have hex : ∀ j : Fin m, PowerSumExpr (n := n)
      (fun x => powerSumVec (j.val + 1) (fun i => (x i)⁻¹)) :=
    fun j => powerSum_inv_expr _
  unfold PowerSumExpr at hex
  choose p hp using hex
  exact ⟨fun z j => p j z, fun x hx =>
    ⟨funext (fun j => (hp j x hx).1), contDiffAt_pi.mpr (fun j => (hp j x hx).2)⟩⟩

/-- The dual function `1 / Φ(1/κ)` is again induced by an operator curvature
function. No smooth extension across the boundary of the positive cone is required. -/
theorem exists_dual (F : OperatorCurvatureFn n (posCone n))
    (hpos : ∀ κ ∈ posCone n, 0 < F.Φ κ) :
    ∃ G : OperatorCurvatureFn n (posCone n), ∀ κ ∈ posCone n, G.Φ κ = F.dualΦ κ := by
  obtain ⟨P, hP⟩ := exists_reciprocal_powerSumMap n F.m
  let ρ := fun z => (F.ρ (P z))⁻¹
  let Ω := interior {z | ContDiffAt ℝ ∞ ρ z}
  have hmem : ∀ x ∈ posCone n, powerSumMap n x ∈ Ω := by
    intro x hx
    have hi : (fun i => (x i)⁻¹) ∈ posCone n := fun i => inv_pos.mpr (hx i)
    obtain ⟨heq, hs⟩ := hP x hx
    have hΩ : P (powerSumMap n x) ∈ F.Ω_ρ := by
      rw [heq]
      exact F.mem_Ω_ρ _ hi
    have hn : (F.ρ ∘ P) (powerSumMap n x) ≠ 0 := by
      rw [Function.comp_apply, heq]
      exact (hpos _ hi).ne'
    have hρ : ContinuousAt (F.ρ ∘ P) (powerSumMap n x) :=
      (F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds hΩ)).continuousAt.comp hs.continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ z in 𝓝 (powerSumMap n x), ContDiffAt ℝ ∞ ρ z
    filter_upwards [hs.eventually (by simp), hs.continuousAt (F.isOpen_Ω_ρ.mem_nhds hΩ),
      hρ.eventually_ne hn] with z hz hΩz hnz
    have hd := F.ρ_smooth.contDiffAt (F.isOpen_Ω_ρ.mem_nhds (show P z ∈ F.Ω_ρ from hΩz))
    exact (hd.comp z (hz.of_le (by simp))).inv hnz
  let G : OperatorCurvatureFn n (posCone n) :=
    { m := n
      ρ := ρ
      Ω_ρ := Ω
      isOpen_Ω_ρ := isOpen_interior
      ρ_smooth := fun z hz => (show ContDiffAt ℝ ∞ ρ z from interior_subset hz).contDiffWithinAt
      mem_Ω_ρ := hmem }
  refine ⟨G, fun x hx => ?_⟩
  change (F.ρ (P (powerSumMap n x)))⁻¹ = _
  rw [(hP x hx).1]
  rfl

/-- The elementary symmetric function of the reciprocals, by taking complements. -/
theorem eval_esymm_inv {k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : x ∈ posCone n) :
    MvPolynomial.eval (fun i => (x i)⁻¹) (MvPolynomial.esymm (Fin n) ℝ k) =
      MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ (n - k)) /
        MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ n) := by
  simp only [eval_elementary]
  exact elementary_inv hk x hx

end HarnackFlows.OperatorCurvatureFn
