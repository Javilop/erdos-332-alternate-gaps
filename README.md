# Alternate gaps and recurring differences

Javi Lopez · 27 December 2026

The project name *Er Magnific* acknowledges Magnific’s support for computation.

Mathematics, Lean proofs and documentation developed with OpenAI Codex (Astra).

[Erdős problem 332](https://erdosproblemaday.com/problem/332) asks which conditions on a set A of natural numbers suffice for its recurring differences D(A) to have bounded gaps. A signed difference recurs if infinitely many ordered pairs from A realize it. The [catalogue](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/332.lean#L30-L58) leaves the choice of a meaningful condition to mathematical judgment.

## A proposed answer for every A

Choose **one increasing sequence** in A and put its terms in successive pairs

> x₀ < y₀ < x₁ < y₁ < x₂ < y₂ < …

Read just the widths wᵢ = yᵢ − xᵢ. For a fixed positive integer C the test is

* |wᵢ₊₁ − wᵢ| ≤ C at every step,
* wᵢ ≤ C arbitrarily late,
* wᵢ is unbounded.

The gaps from yᵢ to xᵢ₊₁ are free. The test can be met **if and only if** every integer interval [z, z+C) contains a recurring difference. In particular it recovers the optimal C, even if the original sequence has arbitrarily large jumps. The test refers to the order and gaps of the chosen terms and never asks whether any width recurs. It is an existence criterion, with no promise of a terminating algorithm on arbitrary sets.

**From widths to differences.** After a late return, follow the widths until they first exceed a fixed nonnegative height b. Either the return is already above b or the next crossing overshoots it by at most C. One of the C possible widths must therefore occur infinitely often in disjoint pairs. Reflect for negative intervals and use zero for intervals that contain it.

**From differences to widths.** Start just above zero and repeatedly take a larger recurring difference at distance at most C. Walk up and down this ladder in successively longer excursions. Whenever an edge of the sequence is needed, realize its prescribed width by a pair beyond the previous endpoint. A fixed recurring difference allows this after any finite delay.

[Written proof, Theorem 1](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/61b8e6b11b33fe6074773542a3b051d572d4c456/ALTERNATE.pdf) · [Earlier Lean implementation](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/61b8e6b11b33fe6074773542a3b051d572d4c456/Answer332.lean) · [Background and applications](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/61b8e6b11b33fe6074773542a3b051d572d4c456/README.md)

## Two targets in one comparison

| Lean name | Scope |
|---|---|
| `Erdos332.erdos_332` | Exact catalogue implication after filling the answer slot |
| `Erdos332.sharp_answer` | Equivalence for each A and C, fully expanded on both sides |

For C = 0 both sides of the second theorem fail. For a finite set no C works. The standalone converse `Erdos332.necessity` follows from the same proof.

[Challenge.lean](Challenge.lean) states both results independently of the proof. Its only placeholders are the two expected statements. [Solution.lean](Solution.lean) proves both from Mathlib. [Audit332.lean](Audit332.lean) imports only Solution, checks the expanded statements and reports the axioms of nine declarations. The catalogue snapshot is [here](reference/332.lean.txt). See [formalization.yaml](formalization.yaml) for sources, scope and automation.

This comparison is separate from the [gap threshold](https://github.com/Javilop/erdos-332-gap-threshold/tree/8008454027bb95e3115d3cf30064e66bf0885f4a), which controls rises of consecutive gaps in the entire enumeration. The current proof requires no such hypothesis. The causal colouring results and applications in the longer manuscript are outside this comparison.

## Reproduce with Lean 4.36.0

From the checkout, with the toolchain in [lean-toolchain](lean-toolchain) and Python 3 available, run

```sh
python3 -B verify.py --sources
lake exe cache get Mathlib.Data.Int.Interval Mathlib.Data.Set.Finite.Lattice \
  Mathlib.Order.Bounds.Lattice Mathlib.Order.Interval.Finset.Nat Mathlib.Data.Set.Card \
  Mathlib.Tactic.Choose Mathlib.Data.Nat.Sqrt
lake build Challenge Solution Audit332
lake env python3 -B verify.py
lake env leanchecker --fresh -v Audit332
```

The two placeholder warnings from Challenge are expected. The proof and audit use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The [Palomar configuration](comparator.json) selects both theorems. Local comparison of the exported declarations passed and rejected six altered challenges. The independent public verification runs are separate from mathematical acceptance.

[Apache 2.0](LICENSE) · [Attribution](NOTICE)
