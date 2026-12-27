/-
Definitions and signature from FormalConjectures/ErdosProblems/332.lean at
dcfa7ca3db5d975578c930a07ceb4fe03eaa857f. Apache License 2.0.
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Javi Lopez. Developed with OpenAI Codex (Astra).
-/
module
public import Mathlib.Data.Int.Interval

/-!
# An exact condition on alternate gaps for Erdős problem 332

Choose one increasing sequence in A, group successive terms in pairs,
and read the width of each pair. The widths must change by bounded steps,
return to a bounded range arbitrarily late and be unbounded. No condition
is placed on the intervening gaps beyond strict ordering.

The first theorem fills the catalogue's answer slot. The second gives
the sharp bound for every set, with the half-open interval convention
and the sign of differences spelled out. Whether this condition answers
the original question satisfactorily remains a mathematical judgment.
-/

@[expose] public section
namespace Erdos332
open Set
set_option autoImplicit false

/--
The set of numbers $D(A)$ which occur infinitely often as $a_1 - a_2$ with $a_1, a_2 \in A$.
-/
noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

/--
A set $S \subseteq \mathbb{Z}$ has bounded gaps if it is syndetic, meaning there is a uniform
bound $M$ such that every interval of length $M$ contains an element of $S$.
-/
def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

namespace Staircase

/-- Follow every second gap in a subsequence. It is allowed to make
arbitrarily large excursions, must return near zero, and changes by at
most C between observations. The omitted gaps are completely free. -/
def Excursions (A : Set ℕ) (C : ℕ) : Prop :=
  ∃ x y : ℕ → ℕ,
    (∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1)) ∧
    (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
          y i + x (i+1) ≤ x i + y (i+1) + C) ∧
    (∀ N, ∃ i ≥ N, y i ≤ x i + C) ∧
    (∀ B, ∃ i, x i + B < y i)

end Staircase
open Staircase

/-- An intrinsic condition on a single subsequence. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ C : ℕ, Excursions A C

/-- The sufficient condition in the form asked for by Formal Conjectures. -/
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  sorry

/-- The same constant in both directions. -/
theorem sharp_answer (A : Set ℕ) (C : ℕ) :
    (∃ x y : ℕ → ℕ,
      (∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1)) ∧
      (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
            y i + x (i+1) ≤ x i + y (i+1) + C) ∧
      (∀ N, ∃ i ≥ N, y i ≤ x i + C) ∧
      (∀ B, ∃ i, x i + B < y i)) ↔
    (C > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a:ℤ)-b = d } ∧
      z ≤ d ∧ d < z + (C:ℤ)) := by
  sorry

end Erdos332
