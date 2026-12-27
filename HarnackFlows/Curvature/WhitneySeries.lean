import HarnackFlows.Curvature.WhitneySeriesBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth extension by a series of corrections

On the compact set the partitions of unity at consecutive scales turn
the double sum into the difference of two approximations. Away from the
set, the double sum still has summable derivatives of each fixed order.
-/

open Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Whitney

variable {n N : ℕ} {K : Set (X n)} {C : ℕ → ℝ} {f : X n → ℝ}

structure Series (m : Models K f) (N : ℕ) (C : ℕ → ℝ) where
  w : ∀ i, Weights K (radius i) N C
  j : ℕ → ℕ
  tends : Tendsto j atTop atTop
  compatible : ∀ᶠ i in atTop, CompatibleAt K (m.T (j i)) (m.T (j i)) (j i) (radius i) ∧
    CompatibleAt K (m.T (j i)) (m.T (j (i+1))) (j i) (radius i)

namespace Series

variable {m : Models K f} (s : Series m N C)

/-- The weighted average at scale $i$. -/
def approx (i : ℕ) (x : X n) :=
  ∑ a ∈ (s.w i).centers, (s.w i).w a x * m.T (s.j i) a x

def term (i : ℕ) (a b x : X n) :=
  (s.w i).w a x * (s.w (i+1)).w b x *
    (m.T (s.j i) a x - m.T (s.j (i+1)) b x)

/-- A correction at scale $i$ has a factor from each partition. -/
def correction (i : ℕ) (x : X n) :=
  ∑ a ∈ (s.w i).centers, ∑ b ∈ (s.w (i+1)).centers, s.term i a b x

theorem smooth_approx (i : ℕ) : ContDiff ℝ ∞ (s.approx i) :=
  ContDiff.sum fun a ha =>
    ((s.w i).smooth a ha).mul (m.smooth _ _ ((s.w i).inside ha))

theorem smooth_term (i : ℕ) {a b : X n}
    (ha : a ∈ (s.w i).centers) (hb : b ∈ (s.w (i+1)).centers) :
    ContDiff ℝ ∞ (s.term i a b) :=
  (((s.w i).smooth a ha).mul ((s.w (i+1)).smooth b hb)).mul
    ((m.smooth _ _ ((s.w i).inside ha)).sub (m.smooth _ _ ((s.w (i+1)).inside hb)))

theorem smooth_correction (i : ℕ) : ContDiff ℝ ∞ (s.correction i) :=
  ContDiff.sum fun _ ha => ContDiff.sum fun _ hb => s.smooth_term i ha hb

def majorant (N : ℕ) (C : ℕ → ℝ) (k i : ℕ) := (N * (N * localBound C k)) * radius i ^ 2

theorem bound_correction (k : ℕ) :
    ∀ᶠ i in atTop, ∀ x, ‖iteratedFDeriv ℝ k (s.correction i) x‖ ≤ majorant N C k i := by
  filter_upwards [s.compatible, s.tends.eventually (eventually_ge_atTop k)] with i hi hk
  intro x
  have hn : 0 ≤ localBound C k := abs_nonneg _
  rw [majorant,mul_assoc,mul_assoc]
  refine (s.w i).sum_bound
    (fun a y => ∑ b ∈ (s.w (i+1)).centers, s.term i a b y) x k (by positivity)
    (fun _ ha => ContDiff.sum fun _ hb => s.smooth_term i ha hb) ?_ ?_
  · intro a _ hz
    filter_upwards [hz] with y hy
    simp [term,hy]
  intro a ha hax
  refine (s.w (i+1)).sum_bound (s.term i a) x k (by positivity)
    (fun _ hb => s.smooth_term i ha hb) ?_ ?_
  · intro b _ hz
    filter_upwards [hz] with y hy
    simp [term,hy]
  intro b hb hbx
  have h₁ := (s.w i).inside ha
  have h₂ := (s.w (i+1)).inside hb
  have hbx' : dist x b ≤ 4 * radius i := hbx.trans <|
    mul_le_mul_of_nonneg_left (radius_anti i) (by norm_num)
  refine local_bound i (s.w i) (s.w (i+1)) ha hb x k
    ((m.smooth _ _ h₁).sub (m.smooth _ _ h₂)) ?_
  intro l hl
  refine (hi.2 a h₁ b h₂ x hax hbx' l (hl.trans hk)).trans ?_
  exact pow_le_pow_of_le_one (radius_pos i).le (radius_le_one i) (Nat.add_le_add_right hk 2)

theorem summable_square : Summable (fun i => radius i ^ 2) := by
  have he : (fun i => radius i ^ 2) = fun i : ℕ => ((1 / 2 : ℝ)^2)^i := by
    funext i
    unfold radius
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [he]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem summable_majorant (N : ℕ) (C : ℕ → ℝ) (k : ℕ) :
    Summable (majorant N C k) :=
  summable_square.mul_left _

theorem smooth_series : ContDiff ℝ ∞ (fun x => ∑' i, s.correction i x) := by
  refine contDiff_tsum_of_eventually (N := ⊤) s.smooth_correction
    (fun k _ => summable_majorant N C k) ?_
  intro k _
  rw [Nat.cofinite_eq_atTop]
  exact s.bound_correction k

theorem summable_correction (x : X n) : Summable (fun i => s.correction i x) := by
  refine Summable.of_norm_bounded_eventually (summable_majorant N C 0) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [s.bound_correction 0] with i hi
  simpa only [norm_iteratedFDeriv_zero] using hi x

/-- The factor on the unused partition sums to one. -/
theorem telescope {x : X n} (hx : x ∈ K) (i : ℕ) :
    s.correction i x = s.approx i x - s.approx (i+1) x := by
  have he (a : X n) :
      (∑ b ∈ (s.w (i+1)).centers, s.term i a b x) =
      (s.w i).w a x * m.T (s.j i) a x - (s.w i).w a x * s.approx (i+1) x := by
    calc
      _ = ∑ b ∈ (s.w (i+1)).centers,
          ((s.w i).w a x * m.T (s.j i) a x * (s.w (i+1)).w b x -
          (s.w i).w a x * ((s.w (i+1)).w b x * m.T (s.j (i+1)) b x)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold term
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          (s.w (i+1)).partition x hx,mul_one]
        rfl
  unfold correction
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (s.w i).partition x hx, one_mul]
  rfl

theorem error {x : X n} (hx : x ∈ K) :
    ∀ᶠ i in atTop, ‖s.approx i x - f x‖ ≤ radius i ^ 2 := by
  filter_upwards [s.compatible] with i hi
  have he : s.approx i x - f x =
      ∑ a ∈ (s.w i).centers, (s.w i).w a x * (m.T (s.j i) a x - f x) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      (s.w i).partition x hx,one_mul,approx]
  rw [he]
  obtain ⟨t,_,_,hdist,hzero⟩ := (s.w i).localize x
  calc
    _ ≤ ∑ a ∈ (s.w i).centers, ‖(s.w i).w a x * (m.T (s.j i) a x - f x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ (s.w i).centers, (s.w i).w a x * radius i ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases hat : a ∈ t
      · have hb := hi.1 a ((s.w i).inside ha) x hx x (hdist a hat)
          (by rw [dist_self]; have := radius_pos i; positivity) 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero,m.exact_center _ _ hx] at hb
        have hpos := (s.w i).nonneg a ha x
        rw [norm_mul,Real.norm_of_nonneg hpos]
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) hpos
        exact pow_le_pow_of_le_one (radius_pos i).le (radius_le_one i) (by omega)
      · simp [(hzero a ha hat).self_of_nhds]
    _ = _ := by rw [← Finset.sum_mul,(s.w i).partition x hx,one_mul]

theorem approx_tendsto {x : X n} (hx : x ∈ K) :
    Tendsto (fun i => s.approx i x) atTop (𝓝 (f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (s.error hx)
    summable_square.tendsto_atTop_zero

theorem series_eq {x : X n} (hx : x ∈ K) :
    (∑' i, s.correction i x) = s.approx 0 x - f x := by
  have ht := (s.summable_correction x).hasSum.tendsto_sum_nat
  simp_rw [s.telescope hx, Finset.sum_range_sub' (fun i => s.approx i x)] at ht ⊢
  exact tendsto_nhds_unique ht (tendsto_const_nhds.sub (s.approx_tendsto hx))

end Series

/-- Smooth extension from coherent models and localized weights. -/
theorem extend (m : Models K f) (hw : ∃ (N : ℕ) (C : ℕ → ℝ),
    ∀ r : ℝ, 0 < r → Nonempty (Weights K r N C)) :
    ∃ g : X n → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  obtain ⟨N,C,h⟩ := hw
  obtain ⟨j,hj,hc⟩ := m.orders
  let s : Series m N C := ⟨fun i => Classical.choice (h _ (radius_pos i)),j,hj,hc⟩
  refine ⟨fun x => s.approx 0 x - ∑' i, s.correction i x,
    (s.smooth_approx 0).sub s.smooth_series,?_⟩
  intro x hx
  simp only [s.series_eq hx,sub_sub_cancel]

end HarnackFlows.Invariant.Whitney

