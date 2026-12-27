/-
Copyright 2026 Javi Lopez. Released under Apache 2.0.
Developed with OpenAI Codex (Astra).
-/
module
public import Solution

/-!
# Independent type checks for the catalogue and its converse
-/

@[expose] public section
namespace Erdos332
open Set Staircase
set_option autoImplicit false

example (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A
example (A : Set ℕ) : HasBoundedGaps (D_A A) → erdos_332.answer A := necessity A

example (A : Set ℕ) :
    (∃ C : ℕ, ∃ x y : ℕ → ℕ,
      (∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1)) ∧
      (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
            y i + x (i+1) ≤ x i + y (i+1) + C) ∧
      (∀ N, ∃ i ≥ N, y i ≤ x i + C) ∧
      (∀ B, ∃ i, x i + B < y i)) ↔
    (∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a:ℤ)-b = d } ∧
      z ≤ d ∧ d < z + (M:ℤ)) :=
  exists_congr (sharp_answer A)

end Erdos332

#print axioms Erdos332.erdos_332
#print axioms Erdos332.necessity
#print axioms Erdos332.sharp_answer
#print axioms Erdos332.mem_iff
#print axioms Erdos332.Staircase.bound_of_extend
#print axioms Erdos332.Staircase.excursions_of_bound
#print axioms Erdos332.Staircase.of_rising_pairs
#print axioms Erdos332.Staircase.excursions_iff
#print axioms Erdos332.Staircase.erdos_332_excursions
