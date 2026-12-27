import HarnackFlows.Curvature.InvariantDivision

/-!
# Smooth Newton interpolation at moving nodes

Smooth coordinate data have a polynomial interpolant
with smooth coefficients if two data values agree whenever the corresponding
coordinates agree. Newton's first divided difference again has this
compatibility property, even at multiple coincidences.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}


open Finset

abbrev Data (n : ℕ) := Fin n → Tuple n → ℝ
abbrev Coeffs (n : ℕ) := ℕ → Tuple n → ℝ

variable {Γ : Set (Tuple n)} {R : Data n} {J : Finset (Fin n)}

structure Compatible (Γ : Set (Tuple n)) (J : Finset (Fin n)) (R : Data n) : Prop where
  smooth : ∀ i ∈ J, ContDiffOn ℝ ∞ (R i) Γ
  equal : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ Γ, x i = x j → R i x = R j x

def reduce (R : Data n) (i : Fin n) : Data n :=
  fun j => divide (R j - R i) j i

theorem Compatible.reduce_eq {i : Fin n} (h : Compatible Γ (insert i J) R)
    {j : Fin n} (hj : j ∈ J) {x : Tuple n} (hx : x ∈ Γ) :
    R j x - R i x = (x j - x i) * reduce R i j x :=
  divide_eq (f := R j - R i) (fun y hy he =>
    sub_eq_zero.mpr (h.equal j (mem_insert_of_mem hj) i (mem_insert_self _ _) y hy he)) hx

theorem Compatible.reduced (ho : IsOpen Γ) {i : Fin n} (hi : i ∉ J)
    (h : Compatible Γ (insert i J) R) : Compatible Γ J (reduce R i) := by
  have hd (j) (hj : j ∈ J) : ContDiffOn ℝ ∞ (reduce R i j) Γ :=
    divide_smooth ho ((h.smooth j (mem_insert_of_mem hj)).sub (h.smooth i (mem_insert_self _ _)))
      fun y hy he => sub_eq_zero.mpr (h.equal j (mem_insert_of_mem hj) i (mem_insert_self _ _) y hy he)
  refine ⟨hd,fun j hj k hk => ?_⟩
  intro x hx he
  refine cancel_divisor ho (hd _ hj).continuousOn (hd _ hk).continuousOn
    (ne_of_mem_of_not_mem hj hi) (ne_of_mem_of_not_mem hk hi) ?_ hx he
  intro y hy he'
  rw [← h.reduce_eq hj hy, he', ← h.reduce_eq hk hy,
    h.equal j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) y hy he']

def assemble (a : Coeffs n) (u : Tuple n → ℝ) (i : Fin n) : Coeffs n :=
  fun j x => (if j = 0 then u x else a (j-1) x) - x i * a j x

theorem assemble_eq (a : Coeffs n) (u : Tuple n → ℝ) (i : Fin n) (x : Tuple n)
    (s : ℝ) (k : ℕ) (hz : a k x = 0) :
    (∑ j ∈ range (k+1), assemble a u i j x * s^j) =
      u x + (s - x i) * ∑ j ∈ range k, a j x * s^j := by
  unfold assemble
  simp only [sub_mul, sum_sub_distrib, mul_assoc]
  rw [sum_range_succ' (fun j => (if j = 0 then u x else a (j-1) x) * s^j),
    sum_range_succ (fun j => x i * (a j x * s^j))]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, mul_one, hz,
    zero_mul, mul_zero, add_zero, ← mul_sum]
  have hs : (∑ j ∈ range k, a j x * s^(j+1)) = s * ∑ j ∈ range k, a j x * s^j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [hs]
  ring

theorem interpolate (ho : IsOpen Γ) (h : Compatible Γ J R) :
    ∃ a : Coeffs n, (∀ j, ContDiffOn ℝ ∞ (a j) Γ) ∧
      (∀ j, J.card ≤ j → ∀ x, a j x = 0) ∧
      ∀ i ∈ J, ∀ x ∈ Γ, R i x = ∑ j ∈ range J.card, a j x * (x i)^j := by
  induction J using Finset.induction_on generalizing R with
  | empty => exact ⟨fun _ _ => 0,fun _ => contDiffOn_const,by simp,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨a,hs,hz,he⟩ := ih (h.reduced ho hi)
    refine ⟨assemble a (R i) i,?_,?_,?_⟩
    · intro j
      have hd : ContDiffOn ℝ ∞ (fun x : Tuple n => x i * a j x) Γ :=
        (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn.mul (hs j)
      unfold assemble
      split
      · exact (h.smooth i (mem_insert_self _ _)).sub hd
      · exact (hs _).sub hd
    · intro j hj x
      rw [card_insert_of_notMem hi] at hj
      simp [assemble,show j ≠ 0 by omega,hz j (by omega) x,hz (j-1) (by omega) x]
    · intro k hk x hx
      rw [card_insert_of_notMem hi,assemble_eq _ _ _ _ _ _ (hz _ le_rfl _)]
      rcases mem_insert.mp hk with rfl|hk
      · ring
      rw [← he k hk x hx,← h.reduce_eq hk hx]
      ring

def Stable (Γ : Set (Tuple n)) : Prop :=
  ∀ x ∈ Γ, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Γ

variable {f : Tuple n → ℝ}

theorem derivative_factor (ho : IsOpen Γ) (hs : SymmetricOn Γ f) (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ a : Data n, (∀ i, ContDiffOn ℝ ∞ (a i) Γ) ∧
      ∀ x ∈ Γ, ∀ v, fderiv ℝ f x v = ∑ i, a i x * fderiv ℝ (powerSumMap n) x v i := by
  have hc : Compatible Γ univ (partialAt f) :=
    ⟨fun i _ => partial_smooth ho hf i,fun _ _ _ _ _ hx he => partial_coincide ho hf hs hx he⟩
  obtain ⟨a,hs,_,he⟩ := interpolate ho hc
  refine ⟨fun i x => a i.val x / ((i.val+1:ℕ):ℝ),fun i => (hs _).div_const _,?_⟩
  intro x hx v
  have hp (j : Fin n) : partialAt f j x = ∑ i : Fin n, a i.val x * (x j)^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => a k x * (x j)^k)]
    simpa using he j (mem_univ _) x hx
  rw [OperatorCurvatureFn.fderiv_pi_eq_sum]
  change (∑ j, v j * partialAt f j x) = _
  simp_rw [hp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_apply, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem derivative_perm (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) {x : Tuple n} (hx : x ∈ Γ)
    (v : Tuple n) (σ : Equiv.Perm (Fin n)) :
    fderiv ℝ f (x ∘ σ) (v ∘ σ) = fderiv ℝ f x v := by
  have hd {y : Tuple n} (hy : y ∈ Γ) (w : Tuple n) :
      HasDerivAt (fun t : ℝ => f (y + t • w)) (fderiv ℝ f y w) 0 := by
    have d : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y)
    exact (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.continuousAt (x := 0) |>.tendsto
  refine (hd (hΓ x hx σ) (v ∘ σ)).unique ((hd hx v).congr_of_eventuallyEq ?_)
  filter_upwards [ht (ho.mem_nhds hx)] with t h
  exact hs _ h σ

def average (g : Tuple n → ℝ) (x : Tuple n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), g (x ∘ σ)) / Fintype.card (Equiv.Perm (Fin n))

theorem average_symmetric (Γ : Set (Tuple n)) (g : Tuple n → ℝ) :
    SymmetricOn Γ (average g) := by
  intro x _ σ
  unfold average
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) => g (x ∘ τ))

theorem gradient (ho : IsOpen Γ) (hΓ : Stable Γ) (hs : SymmetricOn Γ f)
    (hf : ContDiffOn ℝ ∞ f Γ) :
    ∃ a : Data n, (∀ i, ContDiffOn ℝ ∞ (a i) Γ ∧ SymmetricOn Γ (a i)) ∧
      ∀ x ∈ Γ, ∀ v, fderiv ℝ f x v = ∑ i, a i x * fderiv ℝ (powerSumMap n) x v i := by
  obtain ⟨a,ha,he⟩ := derivative_factor ho hs hf
  refine ⟨fun i => average (a i),fun i => ⟨?_,average_symmetric _ _⟩,?_⟩
  · refine (ContDiffOn.sum (fun σ _ => ?_)).div_const _
    exact (ha i).comp (contDiff_pi.mpr fun j => contDiff_apply ℝ _ (σ j)).contDiffOn
      (fun x hx => hΓ x hx σ)
  intro x hx v
  have hp (σ : Equiv.Perm (Fin n)) :
      fderiv ℝ (powerSumMap n) (x ∘ σ) (v ∘ σ) = fderiv ℝ (powerSumMap n) x v := by
    ext i
    rw [derivative_apply,derivative_apply]
    congr 1
    exact Equiv.sum_comp σ (fun j => (x j)^i.val * v j)
  have he' (σ : Equiv.Perm (Fin n)) :
      (∑ i, a i (x ∘ σ) * fderiv ℝ (powerSumMap n) x v i) = fderiv ℝ f x v := by
    rw [← hp σ,← he _ (hΓ x hx σ),derivative_perm ho hΓ hs hf hx]
  simp only [average,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  simp only [he',sum_const,card_univ,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (by positivity)).symm

end HarnackFlows.Invariant

