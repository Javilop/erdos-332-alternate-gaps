/-
Definitions and signature from FormalConjectures/ErdosProblems/332.lean at
dcfa7ca3db5d975578c930a07ceb4fe03eaa857f. Apache License 2.0.
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Javi Lopez. Developed with OpenAI Codex (Astra).
-/
module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Choose
public import Mathlib.Data.Nat.Sqrt

/-!
# Proof of the alternate-gap criterion

The first crossing of a height after each late return forces a recurrent
width within the next C places. In reverse, take an increasing ladder
of positive recurring differences and use triangular excursions along
its indices. Each new pair can be chosen beyond all previous pairs.
-/

@[expose] public section
namespace Erdos332
open Set
open scoped Classical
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

def witnesses (A : Set ℕ) (d : ℤ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d}

theorem mem_iff (A : Set ℕ) (d : ℤ) :
    d ∈ D_A A ↔ ∀ N : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧ (a : ℤ) - b = d := by
  change (witnesses A d).Infinite ↔ _
  constructor
  · intro h N
    obtain ⟨⟨a,b⟩,hp,hout⟩ := h.exists_notMem_finite
      ((finite_Iic (N + d.natAbs)).prod (finite_Iic (N + d.natAbs)))
    change ¬ (a ≤ N + d.natAbs ∧ b ≤ N + d.natAbs) at hout
    change a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d at hp
    exact ⟨a,b,hp.1,hp.2.1,by omega,by omega,hp.2.2⟩
  · intro h hfin
    obtain ⟨B,hB⟩ := (hfin.image Prod.fst).bddAbove
    obtain ⟨a,b,ha,hb,hN,_,hd⟩ := h (B+1)
    have : a ≤ B := hB ⟨(a,b),⟨ha,hb,hd⟩,rfl⟩
    omega

/-- Only individual membership queries, no recurrence predicate, occur in the matrix. -/
def window (A : Set ℕ) (M N : ℕ) (z : ℤ) : Prop :=
  ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
    z ≤ (a : ℤ) - b ∧ (a : ℤ) - b < z + M

namespace Staircase

/-- The target uses exactly the signed, half-open convention of HasBoundedGaps. -/
def Bound (A : Set ℕ) (C : ℕ) : Prop :=
  0 < C ∧ ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + (C : ℤ)

variable {A : Set ℕ} {C : ℕ}

/-- An accidental width w can be followed by a legal pair after any finite delay. -/
theorem extend (h : Bound A C) (w l : ℕ) :
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ l ≤ x ∧ x + w < y ∧ y ≤ x + w + C := by
  obtain ⟨d,hd,h₁,h₂⟩ := h.2 ((w:ℤ)+1)
  obtain ⟨y,x,hy,hx,_,hl,he⟩ := (mem_iff A d).mp hd l
  exact ⟨x,y,hx,hy,hl,by omega,by omega⟩

/-- Signed reflection and a finite pigeonhole argument, with no loss in C. -/
theorem bound_of_extend (h : ∀ w l : ℕ,
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ l ≤ x ∧ x + w < y ∧ y ≤ x + w + C) :
    Bound A C := by
  have hp : 0 < C := by
    obtain ⟨_,_,_,_,_,h₁,h₂⟩ := h 0 0
    omega
  have hit (z : ℤ) (l : ℕ) : window A C l z := by
    by_cases hz : 0 < z
    · obtain ⟨x,y,hx,hy,hl,h₁,h₂⟩ := h (z-1).toNat l
      exact ⟨y,x,hy,hx,by omega,hl,by omega,by omega⟩
    by_cases hu : z + C ≤ 0
    · obtain ⟨x,y,hx,hy,hl,h₁,h₂⟩ := h (-z-C).toNat l
      exact ⟨x,y,hx,hy,hl,by omega,by omega,by omega⟩
    obtain ⟨x,_,hx,_,hl,_,_⟩ := h 0 l
    exact ⟨x,x,hx,hx,hl,hl,by omega,by omega⟩
  refine ⟨hp, fun z => ?_⟩
  by_contra hn
  have small : ∀ d ∈ Ico z (z+(C : ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨b,hb⟩ := (((finite_Ico z (z+(C : ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,hl,_,hi,hj⟩ := hit z (b+1)
  have : x ≤ b := hb ⟨(x,y),mem_biUnion ⟨hi,hj⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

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

def tent (n : ℕ) : ℕ :=
  min (n - n.sqrt*n.sqrt) ((n.sqrt+1)*(n.sqrt+1)-n)

lemma tent_step (n : ℕ) : tent n ≤ tent (n+1)+1 ∧ tent (n+1) ≤ tent n+1 := by
  by_cases e : (n+1).sqrt = n.sqrt
  · unfold tent
    rw [e]
    omega
  · have l : n.sqrt ≤ (n+1).sqrt :=
      Nat.le_sqrt.mpr (le_trans (Nat.sqrt_le n) (Nat.le_succ n))
    have L := Nat.mul_self_le_mul_self (show n.sqrt+1 ≤ (n+1).sqrt by omega)
    have h := Nat.sqrt_le (n+1)
    have u : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
    unfold tent
    omega

lemma tent_zero (n : ℕ) : tent (n*n) = 0 := by simp [tent,Nat.sqrt_eq]

lemma tent_peak (n : ℕ) : tent (n*n+n) = n := by
  have E : (n*n+n).sqrt = n := by
    refine le_antisymm ?_ (Nat.le_sqrt.mpr (Nat.le_add_right _ _))
    by_contra! h
    have H := Nat.mul_self_le_mul_self (show n+1 ≤ (n*n+n).sqrt by omega)
    have hh := Nat.sqrt_le (n*n+n)
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at H
    omega
  unfold tent
  rw [E]
  have H : (n+1)*(n+1) = n*n+n+n+1 := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  omega

variable {A : Set ℕ} {C : ℕ}

theorem excursions_of_bound (h : Bound A C) : Excursions A C := by
  have step (w : ℕ) : ∃ v : ℕ, (v:ℤ) ∈ D_A A ∧ w < v ∧ v ≤ w+C := by
    obtain ⟨z,hz,h₁,h₂⟩ := h.2 (w+1)
    exact ⟨z.toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact hz,by omega,by omega⟩
  choose f hf using step
  let v (i : ℕ) := f^[i+1] 0
  have v0 : v 0 ≤ C := by simpa [v] using (hf 0).2.2
  have next (i : ℕ) : v i < v (i+1) ∧ v (i+1) ≤ v i + C := by
    unfold v
    rw [Function.iterate_succ_apply' f (i+1)]
    exact (hf _).2
  have mono := strictMono_nat_of_lt_succ (fun i => (next i).1)
  have vw (i : ℕ) : (v i:ℤ) ∈ D_A A ∧ 0 < v i := by
    unfold v
    rw [Function.iterate_succ_apply']
    exact ⟨(hf _).1,lt_of_le_of_lt (Nat.zero_le _) (hf _).2.1⟩
  have choose_pair (i L : ℕ) : ∃ x y : ℕ,
      x ∈ A ∧ y ∈ A ∧ L ≤ x ∧ x < y ∧ y = x + v (tent i) := by
    obtain ⟨hd,hp⟩ := vw (tent i)
    obtain ⟨y,x,hy,hx,_,hl,e⟩ := (mem_iff _ _).mp hd L
    exact ⟨x,y,hx,hy,hl,by omega,by omega⟩
  choose x y hxy using choose_pair
  let base : ℕ → ℕ := Nat.rec 0 fun i l => y i l + 1
  refine ⟨fun i => x i (base i),fun i => y i (base i),?_,?_,?_,?_⟩
  · intro i
    have h1 := hxy i (base i)
    have h2 := hxy (i+1) (base (i+1))
    exact ⟨h1.1,h1.2.1,h1.2.2.2.1,h2.2.2.1⟩
  · intro i
    dsimp only
    have e1 := (hxy i (base i)).2.2.2.2
    have e2 := (hxy (i+1) (base (i+1))).2.2.2.2
    obtain ⟨l,u⟩ := tent_step i
    have p := (mono.monotone l).trans (next _).2
    have q := (mono.monotone u).trans (next _).2
    omega
  · intro N
    refine ⟨N*N,Nat.le_mul_self N,?_⟩
    dsimp only
    rw [(hxy _ _).2.2.2.2,tent_zero]
    omega
  · intro B
    refine ⟨(B+1)*(B+1)+(B+1),?_⟩
    dsimp only
    rw [(hxy _ _).2.2.2.2,tent_peak]
    have hv : B+1 ≤ v (B+1) := mono.id_le (B+1)
    exact Nat.add_lt_add_left hv _

/-- Only the upper increment is needed in this direction. -/
theorem of_rising_pairs (x y : ℕ → ℕ)
    (pairs : ∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1))
    (step : ∀ i, y (i+1) + x i ≤ x (i+1) + y i + C)
    (ret : ∀ N, ∃ i ≥ N, y i ≤ x i + C)
    (high : ∀ B, ∃ i, x i + B < y i) : Bound A C := by
  apply bound_of_extend
  intro w L
  have grow : StrictMono x :=
    strictMono_nat_of_lt_succ fun i => (pairs i).2.2.1.trans (pairs i).2.2.2
  obtain ⟨i,hi,low⟩ := ret L
  suffices ∃ j ≥ i, x j + w < y j ∧ y j ≤ x j + w + C by
    obtain ⟨j,hj,h1,h2⟩ := this
    exact ⟨x j,y j,(pairs j).1,(pairs j).2.1,(hi.trans hj).trans (grow.id_le j),h1,h2⟩
  by_contra ht
  have bad (j : ℕ) (hj : i ≤ j) : y j ≤ x j + w := by
    induction j, hj using Nat.le_induction with
    | base =>
      by_contra! h
      exact ht ⟨i,le_rfl,h,by omega⟩
    | succ j hj ih =>
      by_contra! h
      exact ht ⟨j+1,by omega,h,by have := step j; omega⟩
  obtain ⟨M,hM⟩ := ((finite_Iic i).image y).bddAbove
  obtain ⟨j,hj⟩ := high (M+w)
  rcases le_total j i with le|le
  · have H : y j ≤ M := hM ⟨j,le,rfl⟩
    omega
  · have := bad j le
    omega

theorem excursions_iff (A : Set ℕ) (C : ℕ) : Excursions A C ↔ Bound A C := by
  refine ⟨?_,excursions_of_bound⟩
  rintro ⟨x,y,h,s,r,u⟩
  exact of_rising_pairs x y h (fun i => (s i).1) r u

theorem erdos_332_excursions (A : Set ℕ) :
    (∃ C, Excursions A C) ↔ HasBoundedGaps (D_A A) :=
  exists_congr (excursions_iff A)

end Staircase
open Staircase

/-- An ordered subsequence. Only alternate gaps are measured.
They have bounded changes per step, return to a bounded range, and
are unbounded. The gaps skipped between successive pairs are free. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ C : ℕ, Excursions A C

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  (erdos_332_excursions A).mp

theorem necessity (A : Set ℕ) : HasBoundedGaps (D_A A) → erdos_332.answer A :=
  (erdos_332_excursions A).mpr

/-- The same constant in both directions. All arithmetic on the left is
in the input sequence, with no reference to a recurrent distance. -/
theorem sharp_answer (A : Set ℕ) (C : ℕ) :
    (∃ x y : ℕ → ℕ,
      (∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1)) ∧
      (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
            y i + x (i+1) ≤ x i + y (i+1) + C) ∧
      (∀ N, ∃ i ≥ N, y i ≤ x i + C) ∧
      (∀ B, ∃ i, x i + B < y i)) ↔
    (C > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a:ℤ)-b = d } ∧
      z ≤ d ∧ d < z + (C:ℤ)) :=
  excursions_iff A C

end Erdos332
