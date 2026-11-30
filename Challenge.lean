/-
Copyright (c) 2026 77ig. All rights reserved.
Released under the MIT license.
-/
module

public import Init

/-!
# Disproof of the Foregger–Sinkhorn Tie-Point Conjecture in Dimension Eight

The Foregger–Sinkhorn tie-point conjecture (1986; Minc Conjecture 41, 1987; Cheon–Wanless 2005)
asserts that if a nearly decomposable doubly stochastic matrix `A` minimizes the permanent on a
face `Ω_n(Z)` of the Birkhoff polytope and a prescribed zero `(r, c) ∈ Z` satisfies
`per A(r | c) > per A`, then `(r, c)` is a tie point for `A` (i.e., replacing any original
support edge `e` by `(r, c)` produces a partly decomposable support).

Following Yair Lavi (`arXiv:2608.13025`, August 2026), we formalize Theorem 1 over every
Dedekind-complete linearly ordered field `R` (the categorical axiomatization of `ℝ`), exhibiting
an explicit 8 × 8 counterexample with unique global permanent minimizer `A_β` and non-tie-point
prescribed zero `(0, 4)` (1-indexed `(1, 5)`).
-/

namespace ForeggerSinkhornTiePoint

/-- Standard axiomatization of a Dedekind-complete linearly ordered field (categorical for `ℝ`). -/
public structure RealField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  dedekind : ∀ S : R → Prop,
    (∃ x, S x) →
    (∃ b, ∀ x, S x → le x b) →
    ∃ s, (∀ x, S x → le x s) ∧ (∀ b, (∀ x, S x → le x b) → le s b)

/-- Strict inequality in a `RealField`. -/
@[expose] public def rfLt {R : Type} (F : RealField R) (a b : R) : Prop :=
  F.le a b ∧ a ≠ b

/-- Finite sum `∑_{i=0}^{n-1} f i` in `F`. -/
@[expose] public def sumFin {R : Type} (F : RealField R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => F.zero
  | n + 1, f => F.add (sumFin F n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Order-preserving embedding `Fin n → Fin (n + 1)` omitting index `k`. -/
@[expose] public def skipIdx {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < k.val then
    ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Submatrix `M(r | c)` obtained by deleting row `r` and column `c`. -/
@[expose] public def minor {R : Type} {n : Nat}
    (M : Fin (n + 1) → Fin (n + 1) → R) (r c : Fin (n + 1)) : Fin n → Fin n → R :=
  fun i j => M (skipIdx r i) (skipIdx c j)

/-- Permanent of an `n × n` matrix over `F`, defined by Laplace expansion along row 0. -/
@[expose] public def permanent {R : Type} (F : RealField R) : (n : Nat) → (Fin n → Fin n → R) → R
  | 0, _ => F.one
  | n + 1, M =>
    sumFin F (n + 1) (fun j =>
      F.mul (M ⟨0, Nat.zero_lt_succ n⟩ j) (permanent F n (minor M ⟨0, Nat.zero_lt_succ n⟩ j)))

/-- Number of indices in `Fin n` where a boolean predicate holds. -/
@[expose] public def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    countTrue n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0

/-- Doubly stochastic matrix: all entries nonnegative, all row and column sums equal `1`. -/
@[expose] public def IsDoublyStochastic {R : Type} (F : RealField R) (n : Nat)
    (M : Fin n → Fin n → R) : Prop :=
  (∀ i j, F.le F.zero (M i j)) ∧
  (∀ i, sumFin F n (fun j => M i j) = F.one) ∧
  (∀ j, sumFin F n (fun i => M i j) = F.one)

/-- Membership in the closed face `Ω_n(Z)`: every prescribed zero position `(i, j)` has `M i j = 0`. -/
@[expose] public def SupportContained {R : Type} (F : RealField R) (n : Nat)
    (M : Fin n → Fin n → R) (Z : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, Z i j = true → M i j = F.zero

/-- A matrix `M` has exact support `S`: strictly positive on `S`, zero off `S`. -/
@[expose] public def HasSupport {R : Type} (F : RealField R) (n : Nat)
    (M : Fin n → Fin n → R) (S : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, (S i j = true → rfLt F F.zero (M i j)) ∧ (S i j = false → M i j = F.zero)

/-- A boolean support `S` is partly decomposable if it contains an `s × (n - s)` zero submatrix
    with `1 ≤ s < n`. -/
@[expose] public def IsPartlyDecomposable (n : Nat) (S : Fin n → Fin n → Bool) : Prop :=
  ∃ (rows cols : Fin n → Bool),
    1 ≤ countTrue n rows ∧
    countTrue n rows < n ∧
    countTrue n cols = n - countTrue n rows ∧
    ∀ i j, rows i = true → cols j = true → S i j = false

/-- A support `S` is fully indecomposable if it is not partly decomposable. -/
@[expose] public def IsFullyIndecomposable (n : Nat) (S : Fin n → Fin n → Bool) : Prop :=
  ¬ IsPartlyDecomposable n S

/-- Support obtained by deleting position `(r, c)` from `S`. -/
@[expose] public def delEdge (n : Nat) (S : Fin n → Fin n → Bool) (r c : Fin n) :
    Fin n → Fin n → Bool :=
  fun i j => if i = r ∧ j = c then false else S i j

/-- Support obtained by adding position `(r, c)` to `S`. -/
@[expose] public def addEdge (n : Nat) (S : Fin n → Fin n → Bool) (r c : Fin n) :
    Fin n → Fin n → Bool :=
  fun i j => if i = r ∧ j = c then true else S i j

/-- A support `S` is nearly decomposable if it is fully indecomposable and deleting any
    support entry makes it partly decomposable. -/
@[expose] public def IsNearlyDecomposable (n : Nat) (S : Fin n → Fin n → Bool) : Prop :=
  IsFullyIndecomposable n S ∧
  ∀ r c, S r c = true → IsPartlyDecomposable n (delEdge n S r c)

/-- Hartfiel's tie-point condition: a zero position `(r, c)` of `S` is a tie point if
    `(S ∪ {(r, c)}) \ {e}` is partly decomposable for every original support position `e ∈ S`. -/
@[expose] public def IsTiePoint (n : Nat) (S : Fin n → Fin n → Bool) (r c : Fin n) : Prop :=
  S r c = false ∧
  ∀ e1 e2, S e1 e2 = true → IsPartlyDecomposable n (delEdge n (addEdge n S r c) e1 e2)

/-- Disproof of the Foregger–Sinkhorn tie-point conjecture (Theorem 1 of `arXiv:2608.13025`):
    Over every Dedekind-complete linearly ordered field `R`, there exist a prescribed zero
    set `Z` (complement of a nearly decomposable 8 × 8 support `S`), a doubly stochastic
    matrix `A` with exact support `S` that uniquely minimizes the permanent on `Ω_8(Z)`, and
    a zero position `(r, c) ∈ Z` with `per A(r | c) > per A` that is NOT a tie point for `S`. -/
public theorem foregger_sinkhorn_tie_point_disproof :
    ∀ (R : Type) (F : RealField R),
      ∃ (Z : Fin 8 → Fin 8 → Bool) (S : Fin 8 → Fin 8 → Bool)
        (A : Fin 8 → Fin 8 → R) (r c : Fin 8),
        (∀ i j, Z i j = !(S i j)) ∧
        IsNearlyDecomposable 8 S ∧
        IsDoublyStochastic F 8 A ∧
        HasSupport F 8 A S ∧
        (∀ M : Fin 8 → Fin 8 → R,
          IsDoublyStochastic F 8 M → SupportContained F 8 M Z →
          F.le (permanent F 8 A) (permanent F 8 M) ∧
          (permanent F 8 M = permanent F 8 A → ∀ i j, M i j = A i j)) ∧
        Z r c = true ∧
        rfLt F (permanent F 8 A) (permanent F 7 (minor A r c)) ∧
        ¬ IsTiePoint 8 S r c := by
  sorry

end ForeggerSinkhornTiePoint
