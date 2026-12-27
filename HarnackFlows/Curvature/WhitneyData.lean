import HarnackFlows.Curvature.InvariantImage

/-!
# Smooth extension from local polynomial approximants

At scale r we use nonnegative smooth weights centered on a compact set K.
At each point only a bounded number of weights are active. The sum is one
on K. The order of the polynomial used at a center increases slowly as
the scale tends to zero.
-/

open Filter Set Function Topology
open scoped ContDiff

noncomputable section

namespace HarnackFlows.Invariant

variable {n : ℕ}

namespace Whitney

abbrev X (n : ℕ) := Fin n → ℝ

def radius (i : ℕ) : ℝ := (1 / 2 : ℝ)^i

/-- Each weight is smooth on the whole ambient space. -/
structure Weights (K : Set (X n)) (r : ℝ) (N : ℕ) (C : ℕ → ℝ) where
  centers : Finset (X n)
  inside : (↑centers : Set (X n)) ⊆ K
  w : X n → X n → ℝ
  smooth : ∀ a ∈ centers, ContDiff ℝ ∞ (w a)
  nonneg : ∀ a ∈ centers, ∀ x, 0 ≤ w a x
  partition : ∀ x ∈ K, ∑ a ∈ centers, w a x = 1
  bound : ∀ (k : ℕ), ∀ a ∈ centers, ∀ x, ‖iteratedFDeriv ℝ k (w a) x‖ * r^k ≤ C k
  localize : ∀ x, ∃ s : Finset (X n), s ⊆ centers ∧ s.card ≤ N ∧
    (∀ a ∈ s, dist x a ≤ 4*r) ∧ (∀ a ∈ centers, a ∉ s → w a =ᶠ[𝓝 x] fun _ => 0)

def CompatibleAt (K : Set (X n)) (T U : X n → X n → ℝ) (k : ℕ) (r : ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ x, dist x a ≤ 4*r → dist x b ≤ 4*r →
    ∀ l : ℕ, l ≤ k → ‖iteratedFDeriv ℝ l (fun y => T a y - U b y) x‖ ≤ r^(k+2)

/-- The approximants can be taken to any order. -/
structure Models (K : Set (X n)) (f : X n → ℝ) where
  T : ℕ → X n → X n → ℝ
  smooth : ∀ j, ∀ a ∈ K, ContDiff ℝ ∞ (T j a)
  exact_center : ∀ j, ∀ a ∈ K, T j a a = f a
  coherent : ∀ j : ℕ, ∀ᶠ i in atTop, CompatibleAt K (T j) (T j) j (radius i) ∧
    CompatibleAt K (T j) (T (j+1)) j (radius i)

end Whitney
end HarnackFlows.Invariant
