import HarnackFlows.Curvature.WhitneyData

/-!
# Separated nets on a compact set

A cover by balls of half the separation radius bounds the cardinality
of every packing. Translating and scaling this argument gives a local
bound independent of the radius of the net.
-/

open Filter Set Function Topology Metric
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant.Whitney

variable {n : ℕ}

namespace Net

/-- Any finite separated family in a compact set has bounded size. -/
theorem packing {K : Set (X n)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ (s : Finset (X n)) (f : X n → X n),
      (∀ a ∈ s, f a ∈ K) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r < dist (f a) (f b)) → s.card ≤ N := by
  obtain ⟨U,hu,hc⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (r/2) (half_pos hr)
  let : Fintype U := hu.fintype
  refine ⟨Fintype.card U,?_⟩
  intro s f h hs
  have cov (i : s) : ∃ v : U, dist (f i) v < r/2 := by
    obtain ⟨v,hv,hd⟩ := mem_iUnion₂.mp (hc (h i i.property))
    exact ⟨⟨v,hv⟩,hd⟩
  choose g hg using cov
  have hi : Injective g := by
    intro i j he
    by_contra hn
    have hu := hg i
    rw [he] at hu
    have hh := dist_triangle_right (f i) (f j) (g j : X n)
    have hlt := hs i i.property j j.property (fun e => hn (Subtype.ext e))
    linarith [hg j]
  simpa using Fintype.card_le_of_injective g hi

def Separated (s : Finset (X n)) (r : ℝ) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r < dist a b

theorem exists_net (K : Set (X n)) (hc : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (X n), (↑s : Set (X n)) ⊆ K ∧ Separated s r ∧
      ∀ x ∈ K, ∃ a ∈ s, dist x a ≤ r := by
  classical
  obtain ⟨N,hN⟩ := packing hc hr
  let P (m : ℕ) := ∃ s : Finset (X n), s.card = m ∧ (↑s : Set (X n)) ⊆ K ∧ Separated s r
  have h₀ : P 0 := ⟨∅,by simp [Separated]⟩
  obtain ⟨s,hs,hK,hsep⟩ := Nat.findGreatest_spec (Nat.zero_le N) h₀
  refine ⟨s,hK,hsep,?_⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun hmem => (h x hmem).not_ge (by simpa using hr.le)
  have he : Separated (insert x s) r := by
    intro a ha b hb hn
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact (hn rfl).elim
    · exact h b hb'
    · rw [dist_comm]; exact h a ha'
    · exact hsep a ha' b hb' hn
  have hi : (↑(insert x s) : Set (X n)) ⊆ K := by
    rw [Finset.coe_insert]
    exact insert_subset hx hK
  have hle := Nat.le_findGreatest (hN (insert x s) id (fun _ ha => hi ha) he)
    (show P (insert x s).card from ⟨insert x s,rfl,hi,he⟩)
  rw [Finset.card_insert_of_notMem hxs,hs] at hle
  exact Nat.not_succ_le_self _ hle

theorem overlap (n : ℕ) :
    ∃ N : ℕ, ∀ {r : ℝ}, 0 < r → ∀ {s : Finset (X n)}, Separated s r →
      ∀ x : X n, (s.filter fun a => dist x a ≤ 4*r).card ≤ N := by
  obtain ⟨N,hN⟩ := packing (isCompact_closedBall (0:X n) 4) zero_lt_one
  refine ⟨N,?_⟩
  intro r hr s hs x
  apply hN _ (fun a => r⁻¹ • (a - x))
  · intro a ha
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, ← dist_eq_norm,dist_comm,mul_comm]
    exact (Finset.mem_filter.mp ha).2
  · intro a ha b hb hn
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le),lt_inv_mul_iff₀ hr,mul_one,← dist_eq_norm]
    exact hs a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hn

end Net

end HarnackFlows.Invariant.Whitney
