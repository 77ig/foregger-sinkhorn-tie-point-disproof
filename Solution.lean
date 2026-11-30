/-
Copyright (c) 2026 77ig. All rights reserved.
Released under the MIT license.
-/
module

public import Init

/-!
# Disproof of the Foregger–Sinkhorn Tie-Point Conjecture in Dimension Eight (Solution)

Complete self-contained algebraic proof in pure `Init` Lean 4.35.0 following Yair Lavi
(`arXiv:2608.13025`, August 2026). All polynomial inequalities are certified via exact
integer sum-of-squares and 2D Bernstein identities checked by kernel reduction.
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

/-! ## Section 1: Basic `RealField` Algebra & Order Lemmas -/

section FieldOps

variable {R : Type} (F : RealField R)

private def rfSub (a b : R) : R := F.add a (F.neg b)
private def rfDiv (a b : R) : R := F.mul a (F.inv b)

private def rfNat : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (rfNat n) F.one

private def rfInt : Int → R
  | Int.ofNat n => rfNat F n
  | Int.negSucc n => F.neg (rfNat F (n + 1))

private def rfPow (x : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (rfPow x n) x

private theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem neg_add_cancel (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

private theorem add_left_cancel {a b c : R} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private theorem add_right_cancel {a b c : R} (h : F.add b a = F.add c a) : b = c := by
  rw [F.add_comm b a, F.add_comm c a] at h
  exact add_left_cancel F h

private theorem eq_neg_of_add_eq_zero {a b : R} (h : F.add a b = F.zero) : b = F.neg a :=
  add_left_cancel F (h.trans (F.add_neg_cancel a).symm)

private theorem neg_zero : F.neg F.zero = F.zero :=
  (eq_neg_of_add_eq_zero F (F.zero_add F.zero)).symm

private theorem neg_neg (a : R) : F.neg (F.neg a) = a :=
  (eq_neg_of_add_eq_zero F (neg_add_cancel F a)).symm

private theorem neg_add (a b : R) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply eq_neg_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a), F.add_assoc (F.neg a),
      F.add_neg_cancel, add_zero, F.add_neg_cancel]

private theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel F h

private theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply eq_neg_of_add_eq_zero F
  rw [← F.left_distrib, F.add_neg_cancel, mul_zero]

private theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

private theorem sub_self (a : R) : rfSub F a a = F.zero := F.add_neg_cancel a

private theorem sub_zero (a : R) : rfSub F a F.zero = a := by
  unfold rfSub; rw [neg_zero, add_zero]

private theorem add_sub_cancel (a b : R) : rfSub F (F.add a b) b = a := by
  unfold rfSub; rw [F.add_assoc, F.add_neg_cancel, add_zero]

private theorem sub_add_cancel (a b : R) : F.add (rfSub F a b) b = a := by
  unfold rfSub; rw [F.add_assoc, neg_add_cancel, add_zero]

private theorem eq_of_sub_eq_zero {a b : R} (h : rfSub F a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  rw [sub_add_cancel, F.zero_add] at h1
  exact h1

private theorem mul_sub (a b c : R) : F.mul a (rfSub F b c) = rfSub F (F.mul a b) (F.mul a c) := by
  unfold rfSub; rw [F.left_distrib, mul_neg]

private theorem sub_mul (a b c : R) : F.mul (rfSub F a b) c = rfSub F (F.mul a c) (F.mul b c) := by
  unfold rfSub; rw [right_distrib, neg_mul]

private theorem inv_mul_cancel {a : R} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem mul_div_cancel {a b : R} (hb : b ≠ F.zero) : F.mul (rfDiv F a b) b = a := by
  unfold rfDiv; rw [F.mul_assoc, inv_mul_cancel F hb, mul_one]

private theorem div_mul_cancel {a b : R} (hb : b ≠ F.zero) : F.mul b (rfDiv F a b) = a := by
  rw [F.mul_comm, mul_div_cancel F hb]

private theorem rfNat_add (m n : Nat) : rfNat F (m + n) = F.add (rfNat F m) (rfNat F n) := by
  induction n with
  | zero => rw [Nat.add_zero]; symm; exact add_zero F _
  | succ n ih =>
    rw [Nat.add_succ, rfNat, ih, rfNat, F.add_assoc]

private theorem rfNat_mul (m n : Nat) : rfNat F (m * n) = F.mul (rfNat F m) (rfNat F n) := by
  induction n with
  | zero => simp [rfNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, rfNat_add, ih, rfNat, F.left_distrib, mul_one]

private theorem rfInt_neg (k : Int) : rfInt F (-k) = F.neg (rfInt F k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (neg_zero F).symm
    | succ m => rfl
  | negSucc n =>
    change rfNat F (n + 1) = F.neg (F.neg (rfNat F (n + 1)))
    exact (neg_neg F _).symm

private theorem rfInt_ofNat_sub (m n : Nat) :
    rfInt F (Int.ofNat m - Int.ofNat n) = rfSub F (rfNat F m) (rfNat F n) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hi : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := (Int.ofNat_sub h).symm
    rw [hi]
    change rfNat F (m - n) = rfSub F (rfNat F m) (rfNat F n)
    conv => rhs; rw [hm, rfNat_add]
    exact (add_sub_cancel F _ _).symm
  · have hlt : m < n := by omega
    have hn : n = (n - m) + m := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
    have hpos : n - m = (n - m - 1) + 1 := by omega
    have hi : Int.ofNat m - Int.ofNat n = Int.negSucc (n - m - 1) := by
      rw [Int.negSucc_eq]
      change (m : Int) - (n : Int) = -(((n - m - 1 : Nat) : Int) + 1)
      omega
    rw [hi]
    change F.neg (rfNat F ((n - m - 1) + 1)) = rfSub F (rfNat F m) (rfNat F n)
    rw [← hpos]
    symm
    apply eq_neg_of_add_eq_zero F
    unfold rfSub
    rw [F.add_comm (rfNat F (n - m)), F.add_assoc, F.add_comm (F.neg (rfNat F n)),
        ← F.add_assoc, F.add_comm (rfNat F m), ← rfNat_add, ← hn, F.add_neg_cancel]

private theorem rfInt_add (a b : Int) : rfInt F (a + b) = F.add (rfInt F a) (rfInt F b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact rfNat_add F m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        rw [Int.negSucc_eq]
        change (m : Int) + -(((n : Int)) + 1) = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [h, rfInt_ofNat_sub]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        rw [Int.negSucc_eq]
        change -(((m : Int)) + 1) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [h, rfInt_ofNat_sub]
      change rfSub F (rfNat F n) (rfNat F (m + 1)) = F.add (F.neg (rfNat F (m + 1))) (rfNat F n)
      unfold rfSub; rw [F.add_comm]
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change F.neg (rfNat F (m + n + 1 + 1)) = F.add (F.neg (rfNat F (m + 1))) (F.neg (rfNat F (n + 1)))
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, rfNat_add, neg_add]

private theorem rfInt_mul (a b : Int) : rfInt F (a * b) = F.mul (rfInt F a) (rfInt F b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact rfNat_mul F m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * -(Int.ofNat (n + 1)) = -(Int.ofNat (m * (n + 1)))
        rw [Int.mul_neg]; rfl
      rw [h, rfInt_neg]
      change F.neg (rfNat F (m * (n + 1))) = F.mul (rfNat F m) (F.neg (rfNat F (n + 1)))
      rw [rfNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change (-(Int.ofNat (m + 1))) * Int.ofNat n = -(Int.ofNat ((m + 1) * n))
        rw [Int.neg_mul]; rfl
      rw [h, rfInt_neg]
      change F.neg (rfNat F ((m + 1) * n)) = F.mul (F.neg (rfNat F (m + 1))) (rfNat F n)
      rw [rfNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(Int.ofNat (m + 1))) * (-(Int.ofNat (n + 1))) = Int.ofNat ((m + 1) * (n + 1))
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]; rfl
      rw [h]
      change rfNat F ((m + 1) * (n + 1)) = F.mul (F.neg (rfNat F (m + 1))) (F.neg (rfNat F (n + 1)))
      rw [rfNat_mul, neg_mul, mul_neg, neg_neg]

private theorem mul_swap2 (a b c : R) : F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
  rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]

private theorem mul_interchange (a b c d : R) :
    F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := by
  rw [F.mul_assoc, ← F.mul_assoc b c d, F.mul_comm b c, F.mul_assoc c b d, ← F.mul_assoc]

/-! ### Order Lemmas -/

private theorem add_le_add_right {a b c : R} (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

private theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right F h1) (F.add_le_add_left c d b h2)

private theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (rfSub F b a) := by
  have h1 := add_le_add_right F (c := F.neg a) h
  rw [F.add_neg_cancel] at h1
  exact h1

private theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (rfSub F b a)) : F.le a b := by
  have h1 := add_le_add_right F (c := a) h
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

private theorem neg_nonneg_of_nonpos {a : R} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have h1 := sub_nonneg_of_le F h
  unfold rfSub at h1
  rw [F.zero_add] at h1
  exact h1

private theorem sq_nonneg (a : R) : F.le F.zero (F.mul a a) := by
  cases F.le_total F.zero a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn := neg_nonneg_of_nonpos F h
    have hsq := F.mul_nonneg (F.neg a) (F.neg a) hn hn
    rw [neg_mul, mul_neg, neg_neg] at hsq
    exact hsq

private theorem zero_le_one : F.le F.zero F.one := by
  have h := sq_nonneg F F.one
  rw [F.one_mul] at h
  exact h

private theorem zero_lt_one : rfLt F F.zero F.one :=
  ⟨zero_le_one F, F.zero_ne_one⟩

private theorem lt_of_le_of_lt {a b c : R} (h1 : F.le a b) (h2 : rfLt F b c) : rfLt F a c := by
  refine ⟨F.le_trans a b c h1 h2.1, fun heq => ?_⟩
  subst heq
  exact h2.2 (F.le_antisymm b a h2.1 h1)

private theorem lt_of_lt_of_le {a b c : R} (h1 : rfLt F a b) (h2 : F.le b c) : rfLt F a c := by
  refine ⟨F.le_trans a b c h1.1 h2, fun heq => ?_⟩
  subst heq
  exact h1.2 (F.le_antisymm a b h1.1 h2)

private theorem lt_trans {a b c : R} (h1 : rfLt F a b) (h2 : rfLt F b c) : rfLt F a c :=
  lt_of_le_of_lt F h1.1 h2

private theorem not_lt_of_le {a b : R} (h : F.le b a) : ¬ rfLt F a b :=
  fun hlt => hlt.2 (F.le_antisymm a b hlt.1 h)

private theorem add_lt_add_left {a b c : R} (h : rfLt F a b) : rfLt F (F.add c a) (F.add c b) :=
  ⟨F.add_le_add_left a b c h.1, fun heq => h.2 (add_left_cancel F heq)⟩

private theorem add_lt_add_right {a b c : R} (h : rfLt F a b) : rfLt F (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_lt_add_left F h

private theorem add_pos_of_nonneg_of_pos {a b : R} (ha : F.le F.zero a) (hb : rfLt F F.zero b) :
    rfLt F F.zero (F.add a b) := by
  have h1 := add_lt_add_left F (c := a) hb
  rw [add_zero] at h1
  exact lt_of_le_of_lt F ha h1

private theorem add_pos_of_pos_of_nonneg {a b : R} (ha : rfLt F F.zero a) (hb : F.le F.zero b) :
    rfLt F F.zero (F.add a b) := by
  rw [F.add_comm]
  exact add_pos_of_nonneg_of_pos F hb ha

private theorem sub_pos_of_lt {a b : R} (h : rfLt F a b) : rfLt F F.zero (rfSub F b a) := by
  refine ⟨sub_nonneg_of_le F h.1, fun heq => h.2 (eq_of_sub_eq_zero F heq.symm).symm⟩

private theorem lt_of_sub_pos {a b : R} (h : rfLt F F.zero (rfSub F b a)) : rfLt F a b := by
  refine ⟨le_of_sub_nonneg F h.1, fun heq => ?_⟩
  subst heq
  rw [sub_self] at h
  exact h.2 rfl

private theorem eq_zero_of_mul_eq_zero {a b : R} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, mul_zero] at h1
    exact h1

private theorem mul_pos {a b : R} (ha : rfLt F F.zero a) (hb : rfLt F F.zero b) :
    rfLt F F.zero (F.mul a b) := by
  refine ⟨F.mul_nonneg a b ha.1 hb.1, fun heq => ?_⟩
  rcases eq_zero_of_mul_eq_zero F heq.symm with h | h
  · exact ha.2 h.symm
  · exact hb.2 h.symm

private theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg F
  rw [← mul_sub]
  exact F.mul_nonneg c _ hc (sub_nonneg_of_le F hab)

private theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left F hc hab

private theorem mul_lt_mul_of_pos_left {a b c : R} (hc : rfLt F F.zero c) (hab : rfLt F a b) :
    rfLt F (F.mul c a) (F.mul c b) := by
  apply lt_of_sub_pos F
  rw [← mul_sub]
  exact mul_pos F hc (sub_pos_of_lt F hab)

private theorem mul_le_cancel_pos_left {a b c : R} (hc : rfLt F F.zero c)
    (h : F.le (F.mul c a) (F.mul c b)) : F.le a b := by
  cases F.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact F.le_refl b
    · exfalso
      have hlt : rfLt F (F.mul c b) (F.mul c a) := mul_lt_mul_of_pos_left F hc ⟨hba, fun e => heq e.symm⟩
      exact not_lt_of_le F h hlt

private theorem mul_lt_cancel_pos_left {a b c : R} (hc : rfLt F F.zero c)
    (h : rfLt F (F.mul c a) (F.mul c b)) : rfLt F a b := by
  refine ⟨mul_le_cancel_pos_left F hc h.1, fun heq => h.2 (by rw [heq])⟩

private theorem inv_pos {a : R} (ha : rfLt F F.zero a) : rfLt F F.zero (F.inv a) := by
  apply mul_lt_cancel_pos_left F ha
  rw [mul_zero, F.mul_inv_cancel a (Ne.symm ha.2)]
  exact zero_lt_one F

private theorem div_nonneg {a b : R} (ha : F.le F.zero a) (hb : rfLt F F.zero b) :
    F.le F.zero (rfDiv F a b) :=
  F.mul_nonneg a (F.inv b) ha (inv_pos F hb).1

private theorem div_pos {a b : R} (ha : rfLt F F.zero a) (hb : rfLt F F.zero b) :
    rfLt F F.zero (rfDiv F a b) :=
  mul_pos F ha (inv_pos F hb)

private theorem rfNat_nonneg (n : Nat) : F.le F.zero (rfNat F n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    change F.le F.zero (F.add (rfNat F n) F.one)
    have h := add_le_add F ih (zero_le_one F)
    rw [F.zero_add] at h
    exact h

private theorem rfNat_pos (n : Nat) (hn : 0 < n) : rfLt F F.zero (rfNat F n) := by
  cases n with
  | zero => omega
  | succ k =>
    change rfLt F F.zero (F.add (rfNat F k) F.one)
    exact add_pos_of_nonneg_of_pos F (rfNat_nonneg F k) (zero_lt_one F)

private theorem rfInt_pos (k : Int) (hk : 0 < k) : rfLt F F.zero (rfInt F k) := by
  cases k with
  | ofNat n => exact rfNat_pos F n (Int.ofNat_lt.mp hk)
  | negSucc _ => omega

private theorem rfPow_nonneg {x : R} (hx : F.le F.zero x) (n : Nat) : F.le F.zero (rfPow F x n) := by
  induction n with
  | zero => exact zero_le_one F
  | succ n ih => exact F.mul_nonneg _ x ih hx

private theorem rfPow_pos {x : R} (hx : rfLt F F.zero x) (n : Nat) : rfLt F F.zero (rfPow F x n) := by
  induction n with
  | zero => exact zero_lt_one F
  | succ n ih => exact mul_pos F ih hx

private theorem rfPow_le_pow {a b : R} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (rfPow F a n) (rfPow F b n) := by
  induction n with
  | zero => exact F.le_refl F.one
  | succ n ih =>
    have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
    exact F.le_trans _ _ _
      (mul_le_mul_of_nonneg_right F ha ih)
      (mul_le_mul_of_nonneg_left F (rfPow_nonneg F hb n) hab)

private theorem add_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.add a b) := by
  have h := add_le_add F ha hb
  rw [F.zero_add] at h
  exact h

private theorem eq_zero_of_add_nonneg_eq_zero {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (h : F.add a b = F.zero) : a = F.zero ∧ b = F.zero := by
  have ha_le : F.le a F.zero := by
    have h1 := F.add_le_add_left F.zero b a hb
    rw [add_zero, h] at h1
    exact h1
  have ha0 : a = F.zero := F.le_antisymm a F.zero ha_le ha
  rw [ha0, F.zero_add] at h
  exact ⟨ha0, h⟩

/-! ## Section 2: `Poly1` and `Poly2` Exact Integer Reflection Engine -/

private def p1Add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: p1Add p q

private def p1Neg : List Int → List Int
  | [] => []
  | a :: p => (-a) :: p1Neg p

private def p1Sub (p q : List Int) : List Int := p1Add p (p1Neg q)

private def p1Scale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: p1Scale c p

private def p1Mul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => p1Add (p1Scale a q) (0 :: p1Mul p q)

private def p1Pow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => p1Mul (p1Pow p n) p

private def eval1 (x : R) : List Int → R
  | [] => F.zero
  | c :: cs => F.add (rfInt F c) (F.mul x (eval1 x cs))

private theorem eval1_add (x : R) (p q : List Int) :
    eval1 F x (p1Add p q) = F.add (eval1 F x p) (eval1 F x q) := by
  induction p generalizing q with
  | nil => simp [p1Add, eval1, F.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, eval1, add_zero]
    | cons b q =>
      simp only [p1Add, eval1, ih, rfInt_add, F.left_distrib]
      rw [F.add_assoc, ← F.add_assoc (rfInt F b), F.add_comm (rfInt F b),
          F.add_assoc (F.mul x (eval1 F x p)), ← F.add_assoc]

private theorem eval1_neg (x : R) (p : List Int) :
    eval1 F x (p1Neg p) = F.neg (eval1 F x p) := by
  induction p with
  | nil => exact (neg_zero F).symm
  | cons a p ih =>
    simp only [p1Neg, eval1, ih, rfInt_neg, mul_neg, neg_add]

private theorem eval1_sub (x : R) (p q : List Int) :
    eval1 F x (p1Sub p q) = rfSub F (eval1 F x p) (eval1 F x q) := by
  unfold p1Sub rfSub
  rw [eval1_add, eval1_neg]

private theorem eval1_scale (x : R) (c : Int) (p : List Int) :
    eval1 F x (p1Scale c p) = F.mul (rfInt F c) (eval1 F x p) := by
  induction p with
  | nil => simp [p1Scale, eval1, mul_zero]
  | cons a p ih =>
    simp only [p1Scale, eval1, ih, rfInt_mul, F.left_distrib]
    congr 1
    rw [← F.mul_assoc, F.mul_comm x (rfInt F c), F.mul_assoc]

private theorem eval1_mul (x : R) (p q : List Int) :
    eval1 F x (p1Mul p q) = F.mul (eval1 F x p) (eval1 F x q) := by
  induction p with
  | nil => simp [p1Mul, eval1, zero_mul]
  | cons a p ih =>
    simp only [p1Mul, eval1_add, eval1_scale, eval1, ih, right_distrib]
    congr 1
    change F.add F.zero (F.mul x (F.mul (eval1 F x p) (eval1 F x q))) =
      F.mul (F.mul x (eval1 F x p)) (eval1 F x q)
    rw [F.zero_add, F.mul_assoc]

private theorem eval1_pow (x : R) (p : List Int) (n : Nat) :
    eval1 F x (p1Pow p n) = rfPow F (eval1 F x p) n := by
  induction n with
  | zero =>
    simp only [p1Pow, eval1, rfPow, mul_zero, add_zero]
    exact F.zero_add F.one
  | succ n ih =>
    simp only [p1Pow, eval1_mul, ih, rfPow]

private def p1Trim : List Int → List Int
  | [] => []
  | c :: cs =>
    match p1Trim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

private theorem eval1_trim (x : R) (p : List Int) : eval1 F x (p1Trim p) = eval1 F x p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [p1Trim]
    cases h : p1Trim cs with
    | nil =>
      rw [h] at ih
      simp only [eval1] at ih ⊢
      rw [← ih, mul_zero, add_zero]
      by_cases hc : c = 0
      · subst hc; simp [eval1, rfInt, rfNat]
      · have hne : (c == 0) = false := by
          cases h1 : c == 0
          · rfl
          · exact False.elim (hc (beq_iff_eq.mp h1))
        simp [hne, eval1, mul_zero, add_zero]
    | cons t ts =>
      rw [h] at ih
      change F.add (rfInt F c) (F.mul x (eval1 F x (t :: ts))) = F.add (rfInt F c) (F.mul x (eval1 F x cs))
      rw [ih]

private theorem eval1_eq_of_trim (x : R) (p q : List Int) (h : p1Trim p = p1Trim q) :
    eval1 F x p = eval1 F x q := by
  rw [← eval1_trim F x p, ← eval1_trim F x q, h]

private def p2Add : List (List Int) → List (List Int) → List (List Int)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p1Add a b :: p2Add p q

private def p2Scale (c : List Int) : List (List Int) → List (List Int)
  | [] => []
  | a :: p => p1Mul c a :: p2Scale c p

private def p2Mul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | a :: p, q => p2Add (p2Scale a q) ([] :: p2Mul p q)

private def p2Pow (p : List (List Int)) : Nat → List (List Int)
  | 0 => [[1]]
  | n + 1 => p2Mul (p2Pow p n) p

private def eval2 (t b : R) : List (List Int) → R
  | [] => F.zero
  | p :: ps => F.add (eval1 F b p) (F.mul t (eval2 t b ps))

private theorem eval2_add (t b : R) (P Q : List (List Int)) :
    eval2 F t b (p2Add P Q) = F.add (eval2 F t b P) (eval2 F t b Q) := by
  induction P generalizing Q with
  | nil => simp [p2Add, eval2, F.zero_add]
  | cons a P ih =>
    cases Q with
    | nil => simp [p2Add, eval2, add_zero]
    | cons c Q =>
      simp only [p2Add, eval2, ih, eval1_add, F.left_distrib]
      rw [F.add_assoc, ← F.add_assoc (eval1 F b c), F.add_comm (eval1 F b c),
          F.add_assoc (F.mul t (eval2 F t b P)), ← F.add_assoc]

private theorem eval2_scale (t b : R) (c : List Int) (P : List (List Int)) :
    eval2 F t b (p2Scale c P) = F.mul (eval1 F b c) (eval2 F t b P) := by
  induction P with
  | nil => simp [p2Scale, eval2, mul_zero]
  | cons a P ih =>
    simp only [p2Scale, eval2, ih, eval1_mul, F.left_distrib]
    congr 1
    rw [← F.mul_assoc, F.mul_comm t (eval1 F b c), F.mul_assoc]

private theorem eval2_mul (t b : R) (P Q : List (List Int)) :
    eval2 F t b (p2Mul P Q) = F.mul (eval2 F t b P) (eval2 F t b Q) := by
  induction P with
  | nil => simp [p2Mul, eval2, zero_mul]
  | cons a P ih =>
    simp only [p2Mul, eval2_add, eval2_scale, eval2, ih, right_distrib]
    congr 1
    change F.add F.zero (F.mul t (F.mul (eval2 F t b P) (eval2 F t b Q))) =
      F.mul (F.mul t (eval2 F t b P)) (eval2 F t b Q)
    rw [F.zero_add, F.mul_assoc]

private theorem eval2_pow (t b : R) (P : List (List Int)) (n : Nat) :
    eval2 F t b (p2Pow P n) = rfPow F (eval2 F t b P) n := by
  induction n with
  | zero =>
    simp only [p2Pow, eval2, eval1, rfPow, mul_zero, add_zero]
    exact F.zero_add F.one
  | succ n ih =>
    simp only [p2Pow, eval2_mul, ih, rfPow]

private def p2Trim : List (List Int) → List (List Int)
  | [] => []
  | p :: ps =>
    let p' := p1Trim p
    match p2Trim ps with
    | [] => if p'.isEmpty then [] else [p']
    | ts => p' :: ts

private theorem eval2_trim (t b : R) (P : List (List Int)) :
    eval2 F t b (p2Trim P) = eval2 F t b P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [p2Trim]
    cases h : p2Trim ps with
    | nil =>
      rw [h] at ih
      simp only [eval2] at ih ⊢
      rw [← ih, mul_zero, add_zero]
      cases hp : p1Trim p with
      | nil =>
        have hp0 : eval1 F b p = F.zero := by rw [← eval1_trim F b p, hp]; rfl
        rw [hp0]; rfl
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, eval2, mul_zero, add_zero]
        rw [← hp, eval1_trim]
    | cons q qs =>
      rw [h] at ih
      change F.add (eval1 F b (p1Trim p)) (F.mul t (eval2 F t b (q :: qs))) =
        F.add (eval1 F b p) (F.mul t (eval2 F t b ps))
      rw [eval1_trim, ih]

private theorem eval2_eq_of_trim (t b : R) (P Q : List (List Int)) (h : p2Trim P = p2Trim Q) :
    eval2 F t b P = eval2 F t b Q := by
  rw [← eval2_trim F t b P, ← eval2_trim F t b Q, h]

private theorem rfInt_one : rfInt F 1 = F.one := by
  change F.add F.zero F.one = F.one; rw [F.zero_add]

private theorem rfInt_neg_one : rfInt F (-1) = F.neg F.one := by
  rw [rfInt_neg, rfInt_one]

private theorem sub_sub_eq_of_add {a b c x : R} (h : a = F.add b c) :
    rfSub F (rfSub F a x) c = rfSub F b x := by
  unfold rfSub
  rw [h, F.add_assoc b c (F.neg x), F.add_comm c (F.neg x), ← F.add_assoc b (F.neg x) c,
      F.add_assoc (F.add b (F.neg x)) c (F.neg c), F.add_neg_cancel, add_zero]

private theorem eval1_one_sub (x : R) : eval1 F x [1, -1] = rfSub F F.one x := by
  simp only [eval1, rfInt_one, rfInt_neg_one, mul_zero, add_zero, mul_neg, mul_one]; rfl

private theorem eval1_two_sub (x : R) : eval1 F x [2, -1] = rfSub F (rfInt F 2) x := by
  simp only [eval1, rfInt_neg_one, mul_zero, add_zero, mul_neg, mul_one]; rfl

private theorem eval2_sub (t b : R) : eval2 F t b [[0, -1], [1]] = rfSub F t b := by
  have h0 : rfInt F 0 = F.zero := rfl
  simp only [eval2, eval1, h0, rfInt_one, rfInt_neg_one, mul_zero, add_zero, F.zero_add, mul_neg, mul_one]
  rw [F.add_comm]; rfl

private theorem eval2_one_sub_t (t b : R) : eval2 F t b [[1], [-1]] = rfSub F F.one t := by
  simp only [eval2, eval1, rfInt_one, rfInt_neg_one, mul_zero, add_zero, mul_neg, mul_one]; rfl

/-! ## Section 3: Existence & Uniqueness of the Cubic Root `β ∈ (59/100, 3/5)` -/

private def gPoly : List Int := [-4, 12, -13, 7]

private theorem g_diff_id (x y : R) :
    F.mul (rfInt F 84) (rfSub F (eval1 F x gPoly) (eval1 F y gPoly)) =
      F.mul (rfSub F x y)
        (F.add
          (F.add (F.mul (rfInt F 147) (rfPow F (rfSub F x y) 2))
                 (rfPow F (rfSub F (F.mul (rfInt F 21) (F.add x y)) (rfInt F 26)) 2))
          (rfInt F 332)) := by
  have htrim :
      p2Trim (p2Scale [84] (p2Add [[-4], [12], [-13], [7]] [[4, -12, 13, -7]])) =
      p2Trim (p2Mul [[0, -1], [1]]
        (p2Add (p2Add
          (p2Scale [147] (p2Pow [[0, -1], [1]] 2))
          (p2Pow [[-26, 21], [21]] 2))
          [[332]])) := by decide
  have hlhs : eval2 F x y (p2Add [[-4], [12], [-13], [7]] [[4, -12, 13, -7]]) =
      rfSub F (eval1 F x gPoly) (eval1 F y gPoly) := by
    rw [eval2_add]
    have h1 : eval2 F x y [[-4], [12], [-13], [7]] = eval1 F x gPoly := by
      simp [eval2, eval1, gPoly, mul_zero, add_zero]
    have h2 : eval2 F x y [[4, -12, 13, -7]] = F.neg (eval1 F y gPoly) := by
      have : [4, -12, 13, -7] = p1Neg gPoly := rfl
      simp only [eval2, this, eval1_neg, mul_zero, add_zero]
    rw [h1, h2]; rfl
  have h84 : eval1 F y [84] = rfInt F 84 := by simp [eval1, mul_zero, add_zero]
  have h147 : eval1 F y [147] = rfInt F 147 := by simp [eval1, mul_zero, add_zero]
  have h332 : eval2 F x y [[332]] = rfInt F 332 := by simp [eval2, eval1, mul_zero, add_zero]
  have hxy : eval2 F x y [[0, -1], [1]] = rfSub F x y := by
    have hneg1 : rfInt F (-1) = F.neg F.one := by
      rw [rfInt_neg]; change F.neg (F.add F.zero F.one) = F.neg F.one; rw [F.zero_add]
    have hpos1 : rfInt F 1 = F.one := by
      change F.add F.zero F.one = F.one; rw [F.zero_add]
    have hzero : rfInt F 0 = F.zero := rfl
    simp only [eval2, eval1, hneg1, hpos1, hzero, mul_zero, add_zero, F.zero_add, mul_neg, mul_one]
    rw [F.add_comm]; rfl
  have hlin : eval2 F x y [[-26, 21], [21]] = rfSub F (F.mul (rfInt F 21) (F.add x y)) (rfInt F 26) := by
    have hneg26 : rfInt F (-26) = F.neg (rfInt F 26) := rfInt_neg F 26
    simp only [eval2, eval1, mul_zero, add_zero, F.left_distrib, hneg26]
    unfold rfSub
    rw [F.mul_comm y (rfInt F 21), F.mul_comm x (rfInt F 21),
        F.add_assoc (F.neg (rfInt F 26)), F.add_comm (F.neg (rfInt F 26)),
        F.add_comm (F.mul (rfInt F 21) y)]
  have hev' : F.mul (eval1 F y [84]) (eval2 F x y (p2Add [[-4], [12], [-13], [7]] [[4, -12, 13, -7]])) =
      F.mul (eval2 F x y [[0, -1], [1]])
        (F.add (F.add (F.mul (eval1 F y [147]) (rfPow F (eval2 F x y [[0, -1], [1]]) 2))
                      (rfPow F (eval2 F x y [[-26, 21], [21]]) 2))
               (eval2 F x y [[332]])) := by
    have h0 := eval2_eq_of_trim F x y _ _ htrim
    rw [eval2_scale, eval2_mul] at h0
    conv at h0 => rhs; rw [eval2_add, eval2_add, eval2_scale, eval2_pow, eval2_pow]
    exact h0
  rw [h84, hlhs, hxy, h147, hlin, h332] at hev'
  exact hev'

private theorem g_strict_mono {x y : R} (h : rfLt F x y) :
    rfLt F (eval1 F x gPoly) (eval1 F y gPoly) := by
  apply lt_of_sub_pos F
  apply mul_lt_cancel_pos_left F (rfInt_pos F 84 (by omega))
  rw [mul_zero, g_diff_id F y x]
  apply mul_pos F (sub_pos_of_lt F h)
  have h1 : F.le F.zero (F.mul (rfInt F 147) (rfPow F (rfSub F y x) 2)) :=
    F.mul_nonneg _ _ (rfInt_pos F 147 (by omega)).1 (rfPow_nonneg F (sub_nonneg_of_le F h.1) 2)
  have h2 : F.le F.zero (rfPow F (rfSub F (F.mul (rfInt F 21) (F.add y x)) (rfInt F 26)) 2) := by
    change F.le F.zero (F.mul (F.mul F.one _) _)
    rw [F.one_mul]; exact sq_nonneg F _
  exact add_pos_of_nonneg_of_pos F (add_nonneg F h1 h2) (rfInt_pos F 332 (by omega))

private theorem g_lipschitz {x y : R} (hy0 : F.le F.zero y) (hyx : F.le y x) (hx1 : F.le x F.one) :
    F.le (rfSub F (eval1 F x gPoly) (eval1 F y gPoly)) (F.mul (rfInt F 34) (rfSub F x y)) := by
  have htrim :
      p2Trim (p2Add [[-4], [12], [-13], [7]] [[4, -12, 13, -7]]) =
      p2Trim (p2Mul [[0, -1], [1]] [[12, -13, 7], [-13, 7], [7]]) := rfl
  have hev := eval2_eq_of_trim F x y _ _ htrim
  rw [eval2_add, eval2_mul] at hev
  have hlhs : eval2 F x y [[-4], [12], [-13], [7]] = eval1 F x gPoly := by
    simp [eval2, eval1, gPoly, mul_zero, add_zero]
  have hrhs0 : eval2 F x y [[4, -12, 13, -7]] = F.neg (eval1 F y gPoly) := by
    have : [4, -12, 13, -7] = p1Neg gPoly := rfl
    simp only [eval2, this, eval1_neg, mul_zero, add_zero]
  have hxy : eval2 F x y [[0, -1], [1]] = rfSub F x y := by
    have hneg1 : rfInt F (-1) = F.neg F.one := by
      rw [rfInt_neg]; change F.neg (F.add F.zero F.one) = F.neg F.one; rw [F.zero_add]
    have hpos1 : rfInt F 1 = F.one := by
      change F.add F.zero F.one = F.one; rw [F.zero_add]
    have hzero : rfInt F 0 = F.zero := rfl
    simp only [eval2, eval1, hneg1, hpos1, hzero, mul_zero, add_zero, F.zero_add, mul_neg, mul_one]
    rw [F.add_comm]; rfl
  have hfac : eval2 F x y [[12, -13, 7], [-13, 7], [7]] =
      F.add (F.add (rfInt F 12) (F.mul (rfInt F (-13)) (F.add x y)))
            (F.mul (rfInt F 7) (F.add (F.add (F.mul x x) (F.mul x y)) (F.mul y y))) := by
    have ht2 : p2Trim [[12, -13, 7], [-13, 7], [7]] =
        p2Trim (p2Add (p2Add [[12]] (p2Scale [-13] [[0, 1], [1]]))
          (p2Scale [7] (p2Add (p2Add [[], [], [1]] [[], [0, 1]]) [[0, 0, 1]]))) := by decide
    have hev2 := eval2_eq_of_trim F x y _ _ ht2
    rw [eval2_add, eval2_add, eval2_scale, eval2_scale, eval2_add, eval2_add] at hev2
    have h12 : eval2 F x y [[12]] = rfInt F 12 := by simp [eval2, eval1, mul_zero, add_zero]
    have hm13 : eval1 F y [-13] = rfInt F (-13) := by simp [eval1, mul_zero, add_zero]
    have h7 : eval1 F y [7] = rfInt F 7 := by simp [eval1, mul_zero, add_zero]
    have haddxy : eval2 F x y [[0, 1], [1]] = F.add x y := by
      simp only [eval2, eval1, rfInt, rfNat, mul_zero, add_zero, F.zero_add, mul_one]
      rw [F.add_comm]
    have hxx : eval2 F x y [[], [], [1]] = F.mul x x := by
      simp [eval2, eval1, rfInt, rfNat, mul_zero, add_zero, F.zero_add, mul_one]
    have hxy' : eval2 F x y [[], [0, 1]] = F.mul x y := by
      simp [eval2, eval1, rfInt, rfNat, mul_zero, add_zero, F.zero_add, mul_one]
    have hyy : eval2 F x y [[0, 0, 1]] = F.mul y y := by
      simp [eval2, eval1, rfInt, rfNat, mul_zero, add_zero, F.zero_add, mul_one]
    rw [h12, hm13, h7, haddxy, hxx, hxy', hyy] at hev2
    exact hev2
  rw [hlhs, hrhs0, hxy, hfac] at hev
  change rfSub F (eval1 F x gPoly) (eval1 F y gPoly) = _ at hev
  rw [hev, F.mul_comm (rfInt F 34)]
  apply mul_le_mul_of_nonneg_left F (sub_nonneg_of_le F hyx)
  -- Show 12 - 13(x+y) + 7(x^2 + xy + y^2) ≤ 34
  have hx0 : F.le F.zero x := F.le_trans _ _ _ hy0 hyx
  have hy1 : F.le y F.one := F.le_trans _ _ _ hyx hx1
  have hxy_nn : F.le F.zero (F.add x y) := add_nonneg F hx0 hy0
  have h13_np : F.le (F.mul (rfInt F (-13)) (F.add x y)) F.zero := by
    rw [rfInt_neg, neg_mul]
    have hpos := F.mul_nonneg _ _ (rfInt_pos F 13 (by omega)).1 hxy_nn
    have := add_le_add_right F (c := F.neg (F.mul (rfInt F 13) (F.add x y))) hpos
    rw [F.zero_add, F.add_neg_cancel] at this
    exact this
  have hxx : F.le (F.mul x x) F.one := by
    have := F.le_trans _ _ _ (mul_le_mul_of_nonneg_left F hx0 hx1) (by rw [mul_one]; exact hx1)
    exact this
  have hxy_le : F.le (F.mul x y) F.one :=
    F.le_trans _ _ _ (mul_le_mul_of_nonneg_left F hx0 hy1) (by rw [mul_one]; exact hx1)
  have hyy : F.le (F.mul y y) F.one :=
    F.le_trans _ _ _ (mul_le_mul_of_nonneg_left F hy0 hy1) (by rw [mul_one]; exact hy1)
  have hsum3 : F.le (F.add (F.add (F.mul x x) (F.mul x y)) (F.mul y y)) (rfInt F 3) := by
    have h12 := add_le_add F hxx hxy_le
    have h123 := add_le_add F h12 hyy
    have h3 : F.add (F.add F.one F.one) F.one = rfInt F 3 := by
      simp [rfInt, rfNat, F.zero_add]
    rw [h3] at h123
    exact h123
  have h7sum : F.le (F.mul (rfInt F 7) (F.add (F.add (F.mul x x) (F.mul x y)) (F.mul y y))) (rfInt F 21) := by
    have := mul_le_mul_of_nonneg_left F (rfInt_pos F 7 (by omega)).1 hsum3
    rw [← rfInt_mul] at this
    exact this
  have hpart1 : F.le (F.add (rfInt F 12) (F.mul (rfInt F (-13)) (F.add x y))) (rfInt F 12) := by
    have := F.add_le_add_left _ _ (rfInt F 12) h13_np
    rw [add_zero] at this
    exact this
  have htot := add_le_add F hpart1 h7sum
  rw [← rfInt_add] at htot
  have h33_34 : F.le (rfInt F 33) (rfInt F 34) := by
    have h1 : rfInt F 34 = F.add (rfInt F 33) F.one := rfl
    rw [h1]
    have := F.add_le_add_left F.zero F.one (rfInt F 33) (zero_le_one F)
    rw [add_zero] at this
    exact this
  exact F.le_trans _ _ _ htot h33_34

private theorem g_eval_rat (p q : Nat) (hq : 0 < q) :
    F.mul (rfPow F (rfInt F q) 3) (eval1 F (rfDiv F (rfInt F p) (rfInt F q)) gPoly) =
      rfInt F (((q : Int) * q * q) * (-4) + p * ((q * q) * 12 + p * (q * (-13) + p * 7))) := by
  have hq0 : rfInt F q ≠ F.zero := Ne.symm (rfInt_pos F q (by omega)).2
  simp only [eval1, gPoly, mul_zero, add_zero, rfPow, F.one_mul]
  have hdiv : ∀ (a : R), F.mul (rfInt F q) (F.mul (rfDiv F (rfInt F p) (rfInt F q)) a) =
      F.mul (rfInt F p) a := fun a => by
    rw [← F.mul_assoc, div_mul_cancel F hq0]
  have hdiv2 : ∀ (a : R),
      F.mul (F.mul (rfInt F q) (rfInt F q)) (F.mul (rfDiv F (rfInt F p) (rfInt F q)) a) =
      F.mul (rfInt F q) (F.mul (rfInt F p) a) := fun a => by
    rw [F.mul_assoc (rfInt F q) (rfInt F q), hdiv]
  have hdiv3 : ∀ (a : R),
      F.mul (F.mul (F.mul (rfInt F q) (rfInt F q)) (rfInt F q)) (F.mul (rfDiv F (rfInt F p) (rfInt F q)) a) =
      F.mul (F.mul (rfInt F q) (rfInt F q)) (F.mul (rfInt F p) a) := fun a => by
    rw [F.mul_assoc (F.mul (rfInt F q) (rfInt F q)) (rfInt F q), hdiv]
  rw [F.left_distrib, hdiv3,
      mul_swap2 F (F.mul (rfInt F q) (rfInt F q)) (rfInt F p),
      F.left_distrib (F.mul (rfInt F q) (rfInt F q)), hdiv2,
      mul_swap2 F (rfInt F q) (rfInt F p),
      F.left_distrib (rfInt F q), hdiv]
  simp only [← rfInt_mul, ← rfInt_add]

private theorem exists_beta :
    ∃ b : R, rfLt F (rfDiv F (rfInt F 59) (rfInt F 100)) b ∧
             rfLt F b (rfDiv F (rfInt F 3) (rfInt F 5)) ∧
             eval1 F b gPoly = F.zero := by
  let lo := rfDiv F (rfInt F 59) (rfInt F 100)
  let hi := rfDiv F (rfInt F 3) (rfInt F 5)
  have h100 : rfLt F F.zero (rfInt F 100) := rfInt_pos F 100 (by omega)
  have h5 : rfLt F F.zero (rfInt F 5) := rfInt_pos F 5 (by omega)
  have hlo_pos : rfLt F F.zero lo := div_pos F (rfInt_pos F 59 (by omega)) h100
  have hlo_lt_hi : rfLt F lo hi := by
    apply mul_lt_cancel_pos_left F h100
    have hl : F.mul (rfInt F 100) lo = rfInt F 59 := div_mul_cancel F (Ne.symm h100.2)
    have hr : F.mul (rfInt F 100) hi = rfInt F 60 := by
      have h100_5 : rfInt F 100 = F.mul (rfInt F 20) (rfInt F 5) := rfInt_mul F 20 5
      rw [h100_5, F.mul_assoc, div_mul_cancel F (Ne.symm h5.2), ← rfInt_mul]
      rfl
    rw [hl, hr]
    apply lt_of_sub_pos F
    have h60 : rfInt F 60 = F.add (rfInt F 59) F.one := rfl
    rw [h60, F.add_comm (rfInt F 59) F.one, add_sub_cancel]; exact zero_lt_one F
  have hhi_lt_1 : rfLt F hi F.one := by
    apply mul_lt_cancel_pos_left F h5
    rw [div_mul_cancel F (Ne.symm h5.2), mul_one]
    apply lt_of_sub_pos F
    have h53 : rfInt F 5 = F.add (rfInt F 3) (rfInt F 2) := rfInt_add F 3 2
    rw [h53, F.add_comm (rfInt F 3) (rfInt F 2), add_sub_cancel]; exact rfInt_pos F 2 (by omega)
  have hg_lo : rfLt F (eval1 F lo gPoly) F.zero := by
    apply mul_lt_cancel_pos_left F (rfPow_pos F h100 3)
    have hlo_eq : F.mul (rfPow F (rfInt F 100) 3) (eval1 F lo gPoly) = rfInt F (-7647) :=
      g_eval_rat F 59 100 (by omega)
    rw [hlo_eq, mul_zero]
    apply lt_of_sub_pos F
    unfold rfSub; rw [F.zero_add, ← rfInt_neg]
    exact rfInt_pos F 7647 (by omega)
  have hg_hi : rfLt F F.zero (eval1 F hi gPoly) := by
    apply mul_lt_cancel_pos_left F (rfPow_pos F h5 3)
    have hhi_eq : F.mul (rfPow F (rfInt F 5) 3) (eval1 F hi gPoly) = rfInt F 4 :=
      g_eval_rat F 3 5 (by omega)
    rw [hhi_eq, mul_zero]
    exact rfInt_pos F 4 (by omega)
  let S : R → Prop := fun x => F.le lo x ∧ F.le x hi ∧ F.le (eval1 F x gPoly) F.zero
  have hne : ∃ x, S x := ⟨lo, F.le_refl lo, hlo_lt_hi.1, hg_lo.1⟩
  have hbdd : ∃ u, ∀ x, S x → F.le x u := ⟨hi, fun _ hx => hx.2.1⟩
  obtain ⟨b, hb_ub, hb_lub⟩ := F.dedekind S hne hbdd
  have hlo_le_b : F.le lo b := hb_ub lo ⟨F.le_refl lo, hlo_lt_hi.1, hg_lo.1⟩
  have hb_le_hi : F.le b hi := hb_lub hi (fun _ hx => hx.2.1)
  have hgb_eq : eval1 F b gPoly = F.zero := by
    cases F.le_total (eval1 F b gPoly) F.zero with
    | inl hle =>
      by_cases heq : eval1 F b gPoly = F.zero
      · exact heq
      · exfalso
        have hlt : rfLt F (eval1 F b gPoly) F.zero := ⟨hle, heq⟩
        have hb_lt_hi : rfLt F b hi := by
          refine ⟨hb_le_hi, fun e => ?_⟩
          subst e
          exact not_lt_of_le F hle hg_hi
        have h34 := rfInt_pos F 34 (by omega)
        have h2 := rfInt_pos F 2 (by omega)
        let d1 := rfDiv F (rfSub F hi b) (rfInt F 2)
        let d2 := rfDiv F (F.neg (eval1 F b gPoly)) (rfInt F 34)
        have hd1 : rfLt F F.zero d1 := div_pos F (sub_pos_of_lt F hb_lt_hi) h2
        have hd2 : rfLt F F.zero d2 := by
          apply div_pos F _ h34
          have := sub_pos_of_lt F hlt; unfold rfSub at this; rw [F.zero_add] at this; exact this
        have hstep : ∃ d, rfLt F F.zero d ∧ F.le d d1 ∧ F.le d d2 := by
          cases F.le_total d1 d2 with
          | inl h => exact ⟨d1, hd1, F.le_refl d1, h⟩
          | inr h => exact ⟨d2, hd2, h, F.le_refl d2⟩
        obtain ⟨d, hd_pos, hd_d1, hd_d2⟩ := hstep
        have hd_le_diff : F.le d (rfSub F hi b) := by
          have hd1_le : F.le d1 (rfSub F hi b) := by
            apply mul_le_cancel_pos_left F h2
            rw [div_mul_cancel F (Ne.symm h2.2)]
            have h2x : F.mul (rfInt F 2) (rfSub F hi b) = F.add (rfSub F hi b) (rfSub F hi b) := by
              change F.mul (F.add (F.add F.zero F.one) F.one) _ = _
              rw [F.zero_add, right_distrib, F.one_mul]
            rw [h2x]
            have := F.add_le_add_left F.zero (rfSub F hi b) (rfSub F hi b) (sub_nonneg_of_le F hb_le_hi)
            rw [add_zero] at this; exact this
          exact F.le_trans _ _ _ hd_d1 hd1_le
        have hbd_le_hi : F.le (F.add b d) hi := by
          have := F.add_le_add_left d (rfSub F hi b) b hd_le_diff
          rw [F.add_comm b (rfSub F hi b), sub_add_cancel] at this
          exact this
        have hlip := g_lipschitz F (F.le_trans _ _ _ hlo_pos.1 hlo_le_b)
          (by have := F.add_le_add_left F.zero d b hd_pos.1; rw [add_zero] at this; exact this)
          (F.le_trans _ _ _ hbd_le_hi hhi_lt_1.1)
        have hsub_d : rfSub F (F.add b d) b = d := by rw [F.add_comm, add_sub_cancel]
        rw [hsub_d] at hlip
        have h34d : F.le (F.mul (rfInt F 34) d) (F.neg (eval1 F b gPoly)) := by
          have := mul_le_mul_of_nonneg_left F h34.1 hd_d2
          rw [div_mul_cancel F (Ne.symm h34.2)] at this
          exact this
        have hg_bd : F.le (eval1 F (F.add b d) gPoly) F.zero := by
          have h1 := F.le_trans _ _ _ hlip h34d
          have h2' := add_le_add_right F (c := eval1 F b gPoly) h1
          rw [sub_add_cancel, neg_add_cancel] at h2'
          exact h2'
        have hinS : S (F.add b d) := ⟨F.le_trans _ _ _ hlo_le_b (by have := F.add_le_add_left F.zero d b hd_pos.1; rw [add_zero] at this; exact this), hbd_le_hi, hg_bd⟩
        have hub := hb_ub (F.add b d) hinS
        have hlt_bd : rfLt F b (F.add b d) := by
          have := add_lt_add_left F (c := b) hd_pos; rw [add_zero] at this; exact this
        exact not_lt_of_le F hub hlt_bd
    | inr hge =>
      by_cases heq : eval1 F b gPoly = F.zero
      · exact heq
      · exfalso
        have hgt : rfLt F F.zero (eval1 F b gPoly) := ⟨hge, fun e => heq e.symm⟩
        have hlo_lt_b : rfLt F lo b := by
          refine ⟨hlo_le_b, fun e => ?_⟩
          subst e
          exact not_lt_of_le F hge hg_lo
        have h34 := rfInt_pos F 34 (by omega)
        have h2 := rfInt_pos F 2 (by omega)
        let d1 := rfDiv F (rfSub F b lo) (rfInt F 2)
        let d2 := rfDiv F (eval1 F b gPoly) (rfInt F 34)
        have hd1 : rfLt F F.zero d1 := div_pos F (sub_pos_of_lt F hlo_lt_b) h2
        have hd2 : rfLt F F.zero d2 := div_pos F hgt h34
        have hstep : ∃ d, rfLt F F.zero d ∧ F.le d d1 ∧ F.le d d2 := by
          cases F.le_total d1 d2 with
          | inl h => exact ⟨d1, hd1, F.le_refl d1, h⟩
          | inr h => exact ⟨d2, hd2, h, F.le_refl d2⟩
        obtain ⟨d, hd_pos, hd_d1, hd_d2⟩ := hstep
        have hd_le_diff : F.le d (rfSub F b lo) := by
          have hd1_le : F.le d1 (rfSub F b lo) := by
            apply mul_le_cancel_pos_left F h2
            rw [div_mul_cancel F (Ne.symm h2.2)]
            have h2x : F.mul (rfInt F 2) (rfSub F b lo) = F.add (rfSub F b lo) (rfSub F b lo) := by
              change F.mul (F.add (F.add F.zero F.one) F.one) _ = _
              rw [F.zero_add, right_distrib, F.one_mul]
            rw [h2x]
            have := F.add_le_add_left F.zero (rfSub F b lo) (rfSub F b lo) (sub_nonneg_of_le F hlo_le_b)
            rw [add_zero] at this; exact this
          exact F.le_trans _ _ _ hd_d1 hd1_le
        have hlo_le_bd : F.le lo (rfSub F b d) := by
          apply le_of_sub_nonneg F
          have h1 : rfSub F (rfSub F b d) lo = rfSub F (rfSub F b lo) d := by
            unfold rfSub; rw [F.add_assoc, F.add_comm (F.neg d), ← F.add_assoc]
          rw [h1]
          exact sub_nonneg_of_le F hd_le_diff
        have hbd_lt_b : rfLt F (rfSub F b d) b := by
          apply lt_of_sub_pos F
          have h1 : rfSub F b (rfSub F b d) = d := by
            unfold rfSub; rw [neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
          rw [h1]; exact hd_pos
        have hlip := g_lipschitz F (F.le_trans _ _ _ hlo_pos.1 hlo_le_bd)
          hbd_lt_b.1 (F.le_trans _ _ _ hb_le_hi hhi_lt_1.1)
        have hsub_d : rfSub F b (rfSub F b d) = d := by
          unfold rfSub; rw [neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
        rw [hsub_d] at hlip
        have h34d : F.le (F.mul (rfInt F 34) d) (eval1 F b gPoly) := by
          have := mul_le_mul_of_nonneg_left F h34.1 hd_d2
          rw [div_mul_cancel F (Ne.symm h34.2)] at this
          exact this
        have hg_bd_nn : F.le F.zero (eval1 F (rfSub F b d) gPoly) := by
          have h1 := F.le_trans _ _ _ hlip h34d
          have h2' := add_le_add_right F (c := eval1 F (rfSub F b d) gPoly) h1
          rw [sub_add_cancel] at h2'
          have h3 := add_le_add_right F (c := F.neg (eval1 F b gPoly)) h2'
          rw [F.add_neg_cancel, F.add_comm (eval1 F b gPoly), F.add_assoc, F.add_neg_cancel, add_zero] at h3
          exact h3
        have hub_bd : ∀ x, S x → F.le x (rfSub F b d) := by
          intro x hx
          cases F.le_total x (rfSub F b d) with
          | inl h => exact h
          | inr h =>
            by_cases ex : x = rfSub F b d
            · rw [ex]; exact F.le_refl _
            · exfalso
              have hgx_pos : rfLt F F.zero (eval1 F x gPoly) :=
                lt_of_le_of_lt F hg_bd_nn (g_strict_mono F ⟨h, fun e => ex e.symm⟩)
              exact not_lt_of_le F hx.2.2 hgx_pos
        exact not_lt_of_le F (hb_lub (rfSub F b d) hub_bd) hbd_lt_b
  refine ⟨b, ?_, ?_, hgb_eq⟩
  · refine ⟨hlo_le_b, fun e => ?_⟩
    rw [← e] at hgb_eq; exact hg_lo.2 hgb_eq
  · refine ⟨hb_le_hi, fun e => ?_⟩
    rw [e] at hgb_eq; exact hg_hi.2 hgb_eq.symm

end FieldOps

/-! ## Section 4: The 8 × 8 Support `D_8`, Near Decomposability, and Non-Tie-Point -/

private def D8 (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 0 | 1, 6 => true
  | 2, 1 | 2, 6 => true
  | 3, 4 | 3, 5 | 3, 6 => true
  | 4, 2 | 4, 7 => true
  | 5, 3 | 5, 7 => true
  | 6, 4 | 6, 7 => true
  | 7, 5 | 7, 7 => true
  | _, _ => false

private def Z8 (i j : Fin 8) : Bool := !(D8 i j)

private def bitAt (m : Nat) (i : Fin 8) : Bool := (m / 2 ^ i.val) % 2 == 1

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def maskOf (p : Fin 8 → Bool) : Nat :=
  b2n (p ⟨0, by omega⟩) +
  2 * b2n (p ⟨1, by omega⟩) +
  4 * b2n (p ⟨2, by omega⟩) +
  8 * b2n (p ⟨3, by omega⟩) +
  16 * b2n (p ⟨4, by omega⟩) +
  32 * b2n (p ⟨5, by omega⟩) +
  64 * b2n (p ⟨6, by omega⟩) +
  128 * b2n (p ⟨7, by omega⟩)

private theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

private theorem maskOf_lt (p : Fin 8 → Bool) : maskOf p < 256 := by
  unfold maskOf
  have h0 := b2n_le_one (p ⟨0, by omega⟩)
  have h1 := b2n_le_one (p ⟨1, by omega⟩)
  have h2 := b2n_le_one (p ⟨2, by omega⟩)
  have h3 := b2n_le_one (p ⟨3, by omega⟩)
  have h4 := b2n_le_one (p ⟨4, by omega⟩)
  have h5 := b2n_le_one (p ⟨5, by omega⟩)
  have h6 := b2n_le_one (p ⟨6, by omega⟩)
  have h7 := b2n_le_one (p ⟨7, by omega⟩)
  omega

private theorem bit_eq_decide (n : Nat) (b : Bool) (h : n % 2 = if b then 1 else 0) :
    (n % 2 == 1) = b := by
  cases b <;> simp [h]

private theorem bitAt_maskOf (p : Fin 8 → Bool) (i : Fin 8) : bitAt (maskOf p) i = p i := by
  have haux : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (j : Fin 8),
      bitAt (b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 + 32 * b2n b5 + 64 * b2n b6 + 128 * b2n b7) j =
        match j.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 j
    have h0 := b2n_le_one b0; have h1 := b2n_le_one b1; have h2 := b2n_le_one b2; have h3 := b2n_le_one b3
    have h4 := b2n_le_one b4; have h5 := b2n_le_one b5; have h6 := b2n_le_one b6; have h7 := b2n_le_one b7
    have hbT : b2n true = 1 := rfl; have hbF : b2n false = 0 := rfl
    unfold bitAt
    match j with
    | ⟨0, _⟩ => apply bit_eq_decide; change (_ / 1) % 2 = if b0 then 1 else 0; cases b0 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨1, _⟩ => apply bit_eq_decide; change (_ / 2) % 2 = if b1 then 1 else 0; cases b1 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨2, _⟩ => apply bit_eq_decide; change (_ / 4) % 2 = if b2 then 1 else 0; cases b2 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨3, _⟩ => apply bit_eq_decide; change (_ / 8) % 2 = if b3 then 1 else 0; cases b3 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨4, _⟩ => apply bit_eq_decide; change (_ / 16) % 2 = if b4 then 1 else 0; cases b4 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨5, _⟩ => apply bit_eq_decide; change (_ / 32) % 2 = if b5 then 1 else 0; cases b5 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨6, _⟩ => apply bit_eq_decide; change (_ / 64) % 2 = if b6 then 1 else 0; cases b6 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
    | ⟨7, _⟩ => apply bit_eq_decide; change (_ / 128) % 2 = if b7 then 1 else 0; cases b7 <;> simp only [hbT, hbF, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h := haux (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩)
                 (p ⟨4, by omega⟩) (p ⟨5, by omega⟩) (p ⟨6, by omega⟩) (p ⟨7, by omega⟩) i
  unfold maskOf
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => exact h

private theorem countTrue_le_of_imp (n : Nat) (p q : Fin n → Bool)
    (h : ∀ i, p i = true → q i = true) : countTrue n p ≤ countTrue n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue]
    have h1 := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    cases hp : p ⟨n, Nat.lt_succ_self n⟩
    · cases hq : q ⟨n, Nat.lt_succ_self n⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hq := h ⟨n, Nat.lt_succ_self n⟩ hp
      rw [hq]; simp only [↓reduceIte]; omega

private theorem countTrue_congr (n : Nat) (p q : Fin n → Bool) (h : ∀ i, p i = q i) :
    countTrue n p = countTrue n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countTrue]
    rw [ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private def zeroColOfMask (S : Fin 8 → Fin 8 → Bool) (m : Fin 256) (j : Fin 8) : Bool :=
  (!(bitAt m.val ⟨0, by omega⟩) || !(S ⟨0, by omega⟩ j)) &&
  (!(bitAt m.val ⟨1, by omega⟩) || !(S ⟨1, by omega⟩ j)) &&
  (!(bitAt m.val ⟨2, by omega⟩) || !(S ⟨2, by omega⟩ j)) &&
  (!(bitAt m.val ⟨3, by omega⟩) || !(S ⟨3, by omega⟩ j)) &&
  (!(bitAt m.val ⟨4, by omega⟩) || !(S ⟨4, by omega⟩ j)) &&
  (!(bitAt m.val ⟨5, by omega⟩) || !(S ⟨5, by omega⟩ j)) &&
  (!(bitAt m.val ⟨6, by omega⟩) || !(S ⟨6, by omega⟩ j)) &&
  (!(bitAt m.val ⟨7, by omega⟩) || !(S ⟨7, by omega⟩ j))

private theorem isFID_of_mask_check (S : Fin 8 → Fin 8 → Bool)
    (hchk : ∀ m : Fin 256,
      1 ≤ countTrue 8 (bitAt m.val) →
      countTrue 8 (bitAt m.val) < 8 →
      countTrue 8 (zeroColOfMask S m) < 8 - countTrue 8 (bitAt m.val)) :
    IsFullyIndecomposable 8 S := by
  intro ⟨rows, cols, h1, h2, h3, hzero⟩
  let m : Fin 256 := ⟨maskOf rows, maskOf_lt rows⟩
  have hbit : ∀ i : Fin 8, bitAt m.val i = rows i := bitAt_maskOf rows
  have hcnt : countTrue 8 (bitAt m.val) = countTrue 8 rows := countTrue_congr 8 _ _ hbit
  have hcol_imp : ∀ j : Fin 8, cols j = true → zeroColOfMask S m j = true := by
    intro j hj
    unfold zeroColOfMask
    have step : ∀ i : Fin 8, (!(bitAt m.val i) || !(S i j)) = true := fun i => by
      rw [hbit i]
      cases hr : rows i
      · rfl
      · rw [hzero i j hr hj]; rfl
    simp only [step, Bool.and_self]
  have hle := countTrue_le_of_imp 8 cols (zeroColOfMask S m) hcol_imp
  have hlt := hchk m (by omega) (by omega)
  omega

private def fidOkAt (S : Fin 8 → Fin 8 → Bool) (m : Nat) : Bool :=
  let c := countTrue 8 (bitAt m)
  if 1 ≤ c ∧ c < 8 then
    decide (countTrue 8 (zeroColOfMask S ⟨m % 256, Nat.mod_lt _ (by omega)⟩) < 8 - c)
  else true

private def allFid8 (S : Fin 8 → Fin 8 → Bool) : Nat → Nat → Bool
  | 0, acc => fidOkAt S acc
  | k + 1, acc => allFid8 S k (2 * acc) && allFid8 S k (2 * acc + 1)

private theorem allFid8_sound (S : Fin 8 → Fin 8 → Bool) (k : Nat) :
    ∀ acc, allFid8 S k acc = true → ∀ r, r < 2 ^ k → fidOkAt S (acc * 2 ^ k + r) = true := by
  induction k with
  | zero =>
    intro acc h r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact h
  | succ k ih =>
    intro acc h r hr
    simp only [allFid8, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : r < 2 ^ k
    · have hres := ih (2 * acc) h.1 r hlt
      have heq : 2 * acc * 2 ^ k + r = acc * 2 ^ (k + 1) + r := by
        rw [Nat.pow_succ, Nat.mul_comm 2 acc, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
      rw [heq] at hres; exact hres
    · have hr' : r - 2 ^ k < 2 ^ k := by omega
      have hres := ih (2 * acc + 1) h.2 (r - 2 ^ k) hr'
      have heq : (2 * acc + 1) * 2 ^ k + (r - 2 ^ k) = acc * 2 ^ (k + 1) + r := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm 2 acc, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]; omega
      rw [heq] at hres; exact hres

private theorem fidCheck_of_allFid8 (S : Fin 8 → Fin 8 → Bool) (h : allFid8 S 8 0 = true) :
    ∀ m : Fin 256,
      1 ≤ countTrue 8 (bitAt m.val) →
      countTrue 8 (bitAt m.val) < 8 →
      countTrue 8 (zeroColOfMask S m) < 8 - countTrue 8 (bitAt m.val) := by
  intro m h1 h2
  have hok := allFid8_sound S 8 0 h m.val m.isLt
  simp only [Nat.zero_mul, Nat.zero_add, fidOkAt, h1, h2, and_self, ↓reduceIte, decide_eq_true_eq] at hok
  have hm : (⟨m.val % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = m := Fin.ext (Nat.mod_eq_of_lt m.isLt)
  rw [hm] at hok
  exact hok

private theorem D8_fid_all : allFid8 D8 8 0 = true := rfl

private theorem D8_fid_check :
    ∀ m : Fin 256,
      1 ≤ countTrue 8 (bitAt m.val) →
      countTrue 8 (bitAt m.val) < 8 →
      countTrue 8 (zeroColOfMask D8 m) < 8 - countTrue 8 (bitAt m.val) :=
  fidCheck_of_allFid8 D8 D8_fid_all

private theorem D8_fid : IsFullyIndecomposable 8 D8 :=
  isFID_of_mask_check D8 D8_fid_check

private def D8_aug_del : Fin 8 → Fin 8 → Bool :=
  delEdge 8 (addEdge 8 D8 ⟨0, by omega⟩ ⟨4, by omega⟩) ⟨3, by omega⟩ ⟨4, by omega⟩

private theorem D8_aug_del_fid_all : allFid8 D8_aug_del 8 0 = true := rfl

private theorem D8_aug_del_fid_check :
    ∀ m : Fin 256,
      1 ≤ countTrue 8 (bitAt m.val) →
      countTrue 8 (bitAt m.val) < 8 →
      countTrue 8 (zeroColOfMask D8_aug_del m) < 8 - countTrue 8 (bitAt m.val) :=
  fidCheck_of_allFid8 D8_aug_del D8_aug_del_fid_all

private theorem D8_not_tie_point : ¬ IsTiePoint 8 D8 ⟨0, by omega⟩ ⟨4, by omega⟩ := by
  intro ⟨_, hall⟩
  have hpd := hall ⟨3, by omega⟩ ⟨4, by omega⟩ rfl
  exact isFID_of_mask_check D8_aug_del D8_aug_del_fid_check hpd

private def witMasks (r c : Fin 8) : Nat × Nat :=
  match r.val, c.val with
  | 0, 0 => (253, 1)
  | 0, 1 => (251, 2)
  | 0, 2 => (239, 4)
  | 0, 3 => (223, 8)
  | 1, 0 => (2, 191)
  | 1, 6 => (2, 254)
  | 2, 1 => (4, 191)
  | 2, 6 => (4, 253)
  | 3, 4 => (191, 16)
  | 3, 5 => (127, 32)
  | 3, 6 => (200, 79)
  | 4, 2 => (16, 127)
  | 4, 7 => (16, 251)
  | 5, 3 => (32, 127)
  | 5, 7 => (32, 247)
  | 6, 4 => (64, 127)
  | 6, 7 => (64, 239)
  | 7, 5 => (128, 127)
  | 7, 7 => (128, 223)
  | _, _ => (0, 0)

private theorem D8_del_witness_check :
    ∀ r c : Fin 8, D8 r c = true →
      let rm := (witMasks r c).1
      let cm := (witMasks r c).2
      1 ≤ countTrue 8 (bitAt rm) ∧
      countTrue 8 (bitAt rm) < 8 ∧
      countTrue 8 (bitAt cm) = 8 - countTrue 8 (bitAt rm) ∧
      ∀ i j : Fin 8, bitAt rm i = true → bitAt cm j = true → delEdge 8 D8 r c i j = false := by
  decide

private theorem D8_nearly_decomposable : IsNearlyDecomposable 8 D8 := by
  refine ⟨D8_fid, fun r c hrc => ?_⟩
  have h := D8_del_witness_check r c hrc
  exact ⟨bitAt (witMasks r c).1, bitAt (witMasks r c).2, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## Section 5: Sparse Permanent Evaluator, Face Parameterization, and Multiaffine Identity -/

section PermanentAndFace

variable {R : Type} (F : RealField R)

private def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || p ⟨n, Nat.lt_succ_self n⟩

private theorem anyFin_false_iff {n : Nat} {p : Fin n → Bool} (h : anyFin n p = false) :
    ∀ i : Fin n, p i = false := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_false_iff] at h
    intro i
    by_cases hi : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [this]; exact h.2
    · have hlt : i.val < n := by omega
      have : i = ⟨i.val, Nat.lt_succ_of_lt hlt⟩ := rfl
      exact ih h.1 ⟨i.val, hlt⟩

private def hasMatch : (n : Nat) → (Fin n → Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, S =>
    anyFin (n + 1) fun j =>
      S ⟨0, Nat.zero_lt_succ n⟩ j && hasMatch n (minor S ⟨0, Nat.zero_lt_succ n⟩ j)

private def sumFinMasked : (n : Nat) → (Fin n → Bool) → (Fin n → R) → R
  | 0, _, _ => F.zero
  | n + 1, p, f =>
    let rest := sumFinMasked n
      (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    if p ⟨n, Nat.lt_succ_self n⟩ = true then F.add rest (f ⟨n, Nat.lt_succ_self n⟩) else rest

private theorem sumFin_eq_masked {n : Nat} (p : Fin n → Bool) (f : Fin n → R)
    (hz : ∀ j, p j = false → f j = F.zero) :
    sumFin F n f = sumFinMasked F n p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, sumFinMasked]
    rw [ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => hz ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)]
    cases hp : p ⟨n, Nat.lt_succ_self n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hz ⟨n, Nat.lt_succ_self n⟩ hp, add_zero]
    · simp only [↓reduceIte]

private theorem sumFin_zero_of_all {n : Nat} (f : Fin n → R) (hz : ∀ j, f j = F.zero) :
    sumFin F n f = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hz ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), hz ⟨n, Nat.lt_succ_self n⟩, F.zero_add]

private theorem permanent_eq_zero_of_no_match :
    ∀ {n : Nat} (S : Fin n → Fin n → Bool) (M : Fin n → Fin n → R),
      (∀ i j, S i j = false → M i j = F.zero) →
      hasMatch n S = false →
      permanent F n M = F.zero
  | 0, _, _, _, h => by simp [hasMatch] at h
  | n + 1, S, M, hsupp, hno => by
    simp only [permanent]
    apply sumFin_zero_of_all F
    intro j
    have hall := anyFin_false_iff hno j
    simp only [Bool.and_eq_false_iff] at hall
    cases hall with
    | inl hs =>
      rw [hsupp ⟨0, Nat.zero_lt_succ n⟩ j hs, zero_mul]
    | inr hm =>
      have hsub : ∀ i k, minor S ⟨0, Nat.zero_lt_succ n⟩ j i k = false →
          minor M ⟨0, Nat.zero_lt_succ n⟩ j i k = F.zero := fun i k h =>
        hsupp _ _ h
      rw [permanent_eq_zero_of_no_match (minor S ⟨0, Nat.zero_lt_succ n⟩ j)
            (minor M ⟨0, Nat.zero_lt_succ n⟩ j) hsub hm, mul_zero]

private def permPruned : (n : Nat) → (Fin n → Fin n → Bool) → (Fin n → Fin n → R) → R
  | 0, _, _ => F.one
  | n + 1, S, M =>
    sumFinMasked F (n + 1)
      (fun j => S ⟨0, Nat.zero_lt_succ n⟩ j && hasMatch n (minor S ⟨0, Nat.zero_lt_succ n⟩ j))
      (fun j => F.mul (M ⟨0, Nat.zero_lt_succ n⟩ j)
        (permPruned n (minor S ⟨0, Nat.zero_lt_succ n⟩ j) (minor M ⟨0, Nat.zero_lt_succ n⟩ j)))

private theorem permanent_eq_permPruned :
    ∀ {n : Nat} (S : Fin n → Fin n → Bool) (M : Fin n → Fin n → R),
      (∀ i j, S i j = false → M i j = F.zero) →
      permanent F n M = permPruned F n S M
  | 0, _, _, _ => rfl
  | n + 1, S, M, hsupp => by
    simp only [permanent, permPruned]
    have hrec : ∀ j : Fin (n + 1),
        permanent F n (minor M ⟨0, Nat.zero_lt_succ n⟩ j) =
        permPruned F n (minor S ⟨0, Nat.zero_lt_succ n⟩ j) (minor M ⟨0, Nat.zero_lt_succ n⟩ j) :=
      fun j => permanent_eq_permPruned (minor S ⟨0, Nat.zero_lt_succ n⟩ j)
        (minor M ⟨0, Nat.zero_lt_succ n⟩ j) (fun i k h => hsupp _ _ h)
    have hcongr : sumFin F (n + 1) (fun j => F.mul (M ⟨0, Nat.zero_lt_succ n⟩ j)
          (permanent F n (minor M ⟨0, Nat.zero_lt_succ n⟩ j))) =
        sumFin F (n + 1) (fun j => F.mul (M ⟨0, Nat.zero_lt_succ n⟩ j)
          (permPruned F n (minor S ⟨0, Nat.zero_lt_succ n⟩ j) (minor M ⟨0, Nat.zero_lt_succ n⟩ j))) := by
      congr 1; funext j; rw [hrec j]
    rw [hcongr]
    apply sumFin_eq_masked F
    intro j hj
    simp only [Bool.and_eq_false_iff] at hj
    cases hj with
    | inl hs => rw [hsupp ⟨0, Nat.zero_lt_succ n⟩ j hs, zero_mul]
    | inr hm =>
      rw [← hrec j, permanent_eq_zero_of_no_match F (minor S ⟨0, Nat.zero_lt_succ n⟩ j)
            (minor M ⟨0, Nat.zero_lt_succ n⟩ j) (fun i k h => hsupp _ _ h) hm, mul_zero]

/-- Parameterized matrix `A(a, b, c, d, z, h)` on the closed face `Ω_8(Z_8)`. -/
private def matFace (a b c d z h : R) (i j : Fin 8) : R :=
  let t := F.add a b
  match i.val, j.val with
  | 0, 0 => a
  | 0, 1 => b
  | 0, 2 => z
  | 0, 3 => h
  | 1, 0 => rfSub F F.one a
  | 1, 6 => a
  | 2, 1 => rfSub F F.one b
  | 2, 6 => b
  | 3, 4 => c
  | 3, 5 => d
  | 3, 6 => rfSub F F.one t
  | 4, 2 => rfSub F F.one z
  | 4, 7 => z
  | 5, 3 => rfSub F F.one h
  | 5, 7 => h
  | 6, 4 => rfSub F F.one c
  | 6, 7 => c
  | 7, 5 => rfSub F F.one d
  | 7, 7 => d
  | _, _ => F.zero

private theorem matFace_of_D8_false (a b c d z h : R) (i j : Fin 8) (hd : D8 i j = false) :
    matFace F a b c d z h i j = F.zero := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
      first | rfl | cases hd

private theorem sumFin_8 (f : Fin 8 → R) :
    sumFin F 8 f =
      F.add (F.add (F.add (F.add (F.add (F.add (F.add (F.add F.zero (f ⟨0, by omega⟩))
        (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩))
        (f ⟨4, by omega⟩)) (f ⟨5, by omega⟩)) (f ⟨6, by omega⟩)) (f ⟨7, by omega⟩) := rfl

private theorem eq_sub_of_add_eq_one {x y : R} (h : F.add x y = F.one) : y = rfSub F F.one x := by
  rw [← h, F.add_comm x y, add_sub_cancel]

private theorem eq_of_add_sub_eq_one {x y : R} (h : F.add (rfSub F F.one x) y = F.one) : y = x := by
  have h1 := congrArg (fun u => F.add u x) h
  rw [F.add_comm (rfSub F F.one x) y, F.add_assoc y, sub_add_cancel, F.add_comm F.one x] at h1
  exact add_right_cancel F h1

/-- Every doubly stochastic matrix in `Ω_8(Z_8)` has the unique parameterization `matFace F a b c d z h`. -/
private theorem face_param (M : Fin 8 → Fin 8 → R)
    (hds : IsDoublyStochastic F 8 M) (hsupp : SupportContained F 8 M Z8) :
    let a := M ⟨0, by omega⟩ ⟨0, by omega⟩
    let b := M ⟨0, by omega⟩ ⟨1, by omega⟩
    let z := M ⟨0, by omega⟩ ⟨2, by omega⟩
    let h := M ⟨0, by omega⟩ ⟨3, by omega⟩
    let c := M ⟨3, by omega⟩ ⟨4, by omega⟩
    let d := M ⟨3, by omega⟩ ⟨5, by omega⟩
    let t := F.add a b
    F.le F.zero a ∧ F.le F.zero b ∧ F.le F.zero c ∧ F.le F.zero d ∧
    F.le F.zero z ∧ F.le F.zero h ∧
    F.add c d = t ∧ F.add z h = rfSub F F.one t ∧
    F.le F.zero t ∧ F.le t F.one ∧
    (∀ i j, M i j = matFace F a b c d z h i j) := by
  rcases hds with ⟨hnn, hrow, hcol⟩
  have hz : ∀ i j : Fin 8, D8 i j = false → M i j = F.zero := fun i j hd =>
    hsupp i j (by unfold Z8; rw [hd]; rfl)
  let a := M ⟨0, by omega⟩ ⟨0, by omega⟩
  let b := M ⟨0, by omega⟩ ⟨1, by omega⟩
  let z := M ⟨0, by omega⟩ ⟨2, by omega⟩
  let h := M ⟨0, by omega⟩ ⟨3, by omega⟩
  let c := M ⟨3, by omega⟩ ⟨4, by omega⟩
  let d := M ⟨3, by omega⟩ ⟨5, by omega⟩
  let t := F.add a b
  have hc0 : F.add a (M ⟨1, by omega⟩ ⟨0, by omega⟩) = F.one := by
    have hc := hcol ⟨0, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨2, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨0, by omega⟩ rfl,
      hz ⟨5, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨0, by omega⟩ rfl,
      F.zero_add, add_zero] at hc
    exact hc
  have hm10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = rfSub F F.one a := eq_sub_of_add_eq_one F hc0
  have hr1 : F.add (M ⟨1, by omega⟩ ⟨0, by omega⟩) (M ⟨1, by omega⟩ ⟨6, by omega⟩) = F.one := by
    have hr := hrow ⟨1, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨1, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨1, by omega⟩ ⟨2, by omega⟩ rfl, hz ⟨1, by omega⟩ ⟨3, by omega⟩ rfl,
      hz ⟨1, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨1, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨1, by omega⟩ ⟨7, by omega⟩ rfl,
      F.zero_add, add_zero] at hr
    exact hr
  have hm16 : M ⟨1, by omega⟩ ⟨6, by omega⟩ = a := eq_of_add_sub_eq_one F (hm10 ▸ hr1)
  have hc1 : F.add b (M ⟨2, by omega⟩ ⟨1, by omega⟩) = F.one := by
    have hc := hcol ⟨1, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨1, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨1, by omega⟩ rfl,
      hz ⟨5, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨1, by omega⟩ rfl,
      F.zero_add, add_zero] at hc
    exact hc
  have hm21 : M ⟨2, by omega⟩ ⟨1, by omega⟩ = rfSub F F.one b := eq_sub_of_add_eq_one F hc1
  have hr2 : F.add (M ⟨2, by omega⟩ ⟨1, by omega⟩) (M ⟨2, by omega⟩ ⟨6, by omega⟩) = F.one := by
    have hr := hrow ⟨2, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨2, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨2, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨3, by omega⟩ rfl,
      hz ⟨2, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨7, by omega⟩ rfl,
      F.zero_add, add_zero] at hr
    exact hr
  have hm26 : M ⟨2, by omega⟩ ⟨6, by omega⟩ = b := eq_of_add_sub_eq_one F (hm21 ▸ hr2)
  have hc2 : F.add z (M ⟨4, by omega⟩ ⟨2, by omega⟩) = F.one := by
    have hc := hcol ⟨2, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨1, by omega⟩ ⟨2, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨2, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨2, by omega⟩ rfl,
      hz ⟨5, by omega⟩ ⟨2, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨2, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨2, by omega⟩ rfl,
      F.zero_add, add_zero] at hc
    exact hc
  have hm42 : M ⟨4, by omega⟩ ⟨2, by omega⟩ = rfSub F F.one z := eq_sub_of_add_eq_one F hc2
  have hr4 : F.add (M ⟨4, by omega⟩ ⟨2, by omega⟩) (M ⟨4, by omega⟩ ⟨7, by omega⟩) = F.one := by
    have hr := hrow ⟨4, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨4, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨3, by omega⟩ rfl,
      hz ⟨4, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨6, by omega⟩ rfl,
      F.zero_add, add_zero] at hr
    exact hr
  have hm47 : M ⟨4, by omega⟩ ⟨7, by omega⟩ = z := eq_of_add_sub_eq_one F (hm42 ▸ hr4)
  have hc3 : F.add h (M ⟨5, by omega⟩ ⟨3, by omega⟩) = F.one := by
    have hc := hcol ⟨3, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨1, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨3, by omega⟩ rfl,
      hz ⟨4, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨3, by omega⟩ rfl,
      F.zero_add, add_zero] at hc
    exact hc
  have hm53 : M ⟨5, by omega⟩ ⟨3, by omega⟩ = rfSub F F.one h := eq_sub_of_add_eq_one F hc3
  have hr5 : F.add (M ⟨5, by omega⟩ ⟨3, by omega⟩) (M ⟨5, by omega⟩ ⟨7, by omega⟩) = F.one := by
    have hr := hrow ⟨5, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨5, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨2, by omega⟩ rfl,
      hz ⟨5, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨6, by omega⟩ rfl,
      F.zero_add, add_zero] at hr
    exact hr
  have hm57 : M ⟨5, by omega⟩ ⟨7, by omega⟩ = h := eq_of_add_sub_eq_one F (hm53 ▸ hr5)
  have hc4 : F.add c (M ⟨6, by omega⟩ ⟨4, by omega⟩) = F.one := by
    have hc := hcol ⟨4, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨0, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨1, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨4, by omega⟩ rfl,
      hz ⟨4, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨4, by omega⟩ rfl,
      F.zero_add, add_zero] at hc
    exact hc
  have hm64 : M ⟨6, by omega⟩ ⟨4, by omega⟩ = rfSub F F.one c := eq_sub_of_add_eq_one F hc4
  have hr6 : F.add (M ⟨6, by omega⟩ ⟨4, by omega⟩) (M ⟨6, by omega⟩ ⟨7, by omega⟩) = F.one := by
    have hr := hrow ⟨6, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨6, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨2, by omega⟩ rfl,
      hz ⟨6, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨6, by omega⟩ rfl,
      F.zero_add, add_zero] at hr
    exact hr
  have hm67 : M ⟨6, by omega⟩ ⟨7, by omega⟩ = c := eq_of_add_sub_eq_one F (hm64 ▸ hr6)
  have hc5 : F.add d (M ⟨7, by omega⟩ ⟨5, by omega⟩) = F.one := by
    have hc := hcol ⟨5, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨0, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨1, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨2, by omega⟩ ⟨5, by omega⟩ rfl,
      hz ⟨4, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨6, by omega⟩ ⟨5, by omega⟩ rfl,
      F.zero_add, add_zero] at hc
    exact hc
  have hm75 : M ⟨7, by omega⟩ ⟨5, by omega⟩ = rfSub F F.one d := eq_sub_of_add_eq_one F hc5
  have hr7 : F.add (M ⟨7, by omega⟩ ⟨5, by omega⟩) (M ⟨7, by omega⟩ ⟨7, by omega⟩) = F.one := by
    have hr := hrow ⟨7, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨7, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨2, by omega⟩ rfl,
      hz ⟨7, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨6, by omega⟩ rfl,
      F.zero_add, add_zero] at hr
    exact hr
  have hm77 : M ⟨7, by omega⟩ ⟨7, by omega⟩ = d := eq_of_add_sub_eq_one F (hm75 ▸ hr7)
  have hc6 : F.add (F.add a b) (M ⟨3, by omega⟩ ⟨6, by omega⟩) = F.one := by
    have hc := hcol ⟨6, by omega⟩; rw [sumFin_8] at hc
    simp only [hz ⟨0, by omega⟩ ⟨6, by omega⟩ rfl, hz ⟨4, by omega⟩ ⟨6, by omega⟩ rfl, hz ⟨5, by omega⟩ ⟨6, by omega⟩ rfl,
      hz ⟨6, by omega⟩ ⟨6, by omega⟩ rfl, hz ⟨7, by omega⟩ ⟨6, by omega⟩ rfl, hm16, hm26, F.zero_add, add_zero] at hc
    exact hc
  have hm36 : M ⟨3, by omega⟩ ⟨6, by omega⟩ = rfSub F F.one t := eq_sub_of_add_eq_one F hc6
  have hr3 : F.add (F.add c d) (M ⟨3, by omega⟩ ⟨6, by omega⟩) = F.one := by
    have hr := hrow ⟨3, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨3, by omega⟩ ⟨0, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨1, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨2, by omega⟩ rfl,
      hz ⟨3, by omega⟩ ⟨3, by omega⟩ rfl, hz ⟨3, by omega⟩ ⟨7, by omega⟩ rfl, F.zero_add, add_zero] at hr
    exact hr
  have hcd : F.add c d = t := add_right_cancel F (hr3.trans hc6.symm)
  have hr0 : F.add t (F.add z h) = F.one := by
    have hr := hrow ⟨0, by omega⟩; rw [sumFin_8] at hr
    simp only [hz ⟨0, by omega⟩ ⟨4, by omega⟩ rfl, hz ⟨0, by omega⟩ ⟨5, by omega⟩ rfl, hz ⟨0, by omega⟩ ⟨6, by omega⟩ rfl,
      hz ⟨0, by omega⟩ ⟨7, by omega⟩ rfl, F.zero_add, add_zero, F.add_assoc] at hr
    rw [← F.add_assoc] at hr
    exact hr
  have hzh : F.add z h = rfSub F F.one t := eq_sub_of_add_eq_one F hr0
  have ht_nn : F.le F.zero t := add_nonneg F (hnn ⟨0, by omega⟩ ⟨0, by omega⟩) (hnn ⟨0, by omega⟩ ⟨1, by omega⟩)
  have ht_le1 : F.le t F.one := by
    apply le_of_sub_nonneg F
    rw [← hm36]
    exact hnn ⟨3, by omega⟩ ⟨6, by omega⟩
  refine ⟨hnn ⟨0, by omega⟩ ⟨0, by omega⟩, hnn ⟨0, by omega⟩ ⟨1, by omega⟩, hnn ⟨3, by omega⟩ ⟨4, by omega⟩, hnn ⟨3, by omega⟩ ⟨5, by omega⟩,
          hnn ⟨0, by omega⟩ ⟨2, by omega⟩, hnn ⟨0, by omega⟩ ⟨3, by omega⟩, hcd, hzh, ht_nn, ht_le1, ?_⟩
  intro i j
  cases hd : D8 i j
  · rw [hz i j hd, matFace_of_D8_false F a b c d z h i j hd]
  · match i with
    | ⟨0, _⟩ =>
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => cases hd
    | ⟨1, _⟩ =>
      match j with
      | ⟨0, _⟩ => exact hm10
      | ⟨6, _⟩ => exact hm16
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ => cases hd
    | ⟨2, _⟩ =>
      match j with
      | ⟨1, _⟩ => exact hm21
      | ⟨6, _⟩ => exact hm26
      | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ => cases hd
    | ⟨3, _⟩ =>
      match j with
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => exact hm36
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨7, _⟩ => cases hd
    | ⟨4, _⟩ =>
      match j with
      | ⟨2, _⟩ => exact hm42
      | ⟨7, _⟩ => exact hm47
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => cases hd
    | ⟨5, _⟩ =>
      match j with
      | ⟨3, _⟩ => exact hm53
      | ⟨7, _⟩ => exact hm57
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => cases hd
    | ⟨6, _⟩ =>
      match j with
      | ⟨4, _⟩ => exact hm64
      | ⟨7, _⟩ => exact hm67
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => cases hd
    | ⟨7, _⟩ =>
      match j with
      | ⟨5, _⟩ => exact hm75
      | ⟨7, _⟩ => exact hm77
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => cases hd

/-- Bundle invariant factors `F_s(p) = s^2 - (s + 2)p` and `G_s(p) = 1 - s + p`. -/
private def bundleF (s p : R) : R :=
  rfSub F (F.mul s s) (F.mul (F.add s (rfInt F 2)) p)

private def bundleG (s p : R) : R :=
  F.add (rfSub F F.one s) p

/-- Invariant permanent formula `P_8(t, u, v, w)` on `Ω_8(Z_8)`. -/
private def P8 (t u v w : R) : R :=
  F.add
    (F.mul (F.mul (bundleF F t u) (bundleF F t v)) (bundleG F (rfSub F F.one t) w))
    (F.mul (rfSub F F.one t)
      (F.mul (F.mul (bundleG F t u) (bundleG F t v)) (bundleF F (rfSub F F.one t) w)))

private theorem bundleF_pair (r q : R) :
    F.add (F.mul (F.mul r r) (rfSub F F.one q)) (F.mul (F.mul q q) (rfSub F F.one r)) =
      bundleF F (F.add r q) (F.mul r q) := by
  unfold bundleF rfSub
  have h2 : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
  have h1 : F.mul (F.mul r q) (F.add (F.add r q) (F.add F.one F.one)) =
      F.add (F.add (F.mul (F.mul r r) q) (F.mul (F.mul q q) r)) (F.add (F.mul r q) (F.mul r q)) := by
    simp only [F.left_distrib, mul_one]
    congr 1
    · congr 1
      · rw [F.mul_comm (F.mul r q) r, ← F.mul_assoc]
      · rw [F.mul_assoc r q q, F.mul_comm r (F.mul q q)]
  rw [h2, F.mul_comm (F.add (F.add r q) (F.add F.one F.one)) (F.mul r q), h1]
  simp only [F.left_distrib, right_distrib, mul_one, mul_neg, neg_add]
  -- Simplify (r^2 + rq + (rq + q^2)) + (-(r^2 q) + -(q^2 r) + (-(rq) + -(rq)))
  have hc : ∀ x y z w : R, F.add (F.add (F.add x y) (F.add y z)) (F.add w (F.add (F.neg y) (F.neg y))) =
      F.add (F.add x z) w := fun x y z w => by
    have hstep1 : F.add (F.add x y) (F.add y z) = F.add (F.add x z) (F.add y y) := by
      rw [F.add_assoc x y, F.add_comm y (F.add y z), F.add_assoc y z y, F.add_comm z y,
          ← F.add_assoc y y z, F.add_comm (F.add y y) z, ← F.add_assoc x z]
    have hy0 : F.add (F.add y y) (F.add (F.neg y) (F.neg y)) = F.zero := by
      rw [← F.add_assoc (F.add y y) (F.neg y) (F.neg y), F.add_assoc y y (F.neg y),
          F.add_neg_cancel, add_zero, F.add_neg_cancel]
    rw [hstep1, F.add_comm w, ← F.add_assoc (F.add (F.add x z) (F.add y y)),
        F.add_assoc (F.add x z) (F.add y y), hy0, add_zero]
  have h1' : F.mul q r = F.mul r q := F.mul_comm q r
  rw [h1', hc (F.mul r r) (F.mul r q) (F.mul q q) _]
  rw [F.add_assoc (F.mul r r), ← F.add_assoc (F.neg (F.mul (F.mul r r) q)) (F.mul q q),
      F.add_comm (F.neg (F.mul (F.mul r r) q)) (F.mul q q), F.add_assoc (F.mul q q),
      ← F.add_assoc (F.mul r r)]

private theorem bundleG_pair (r q : R) :
    F.mul (rfSub F F.one r) (rfSub F F.one q) = bundleG F (F.add r q) (F.mul r q) := by
  unfold bundleG rfSub
  simp only [F.left_distrib, right_distrib, F.one_mul, mul_one, mul_neg, neg_mul, neg_neg, neg_add]
  rw [← F.add_assoc (F.add F.one (F.neg r)) (F.neg q) (F.mul r q), F.add_assoc F.one (F.neg r) (F.neg q)]

private theorem perm_matFace (a b c d z h : R) (hcdeq : F.add c d = F.add a b)
    (hzheq : F.add z h = rfSub F F.one (F.add a b)) :
    permanent F 8 (matFace F a b c d z h) =
      P8 F (F.add a b) (F.mul a b) (F.mul c d) (F.mul z h) := by
  have hsupp : ∀ i j : Fin 8, D8 i j = false → matFace F a b c d z h i j = F.zero :=
    matFace_of_D8_false F a b c d z h
  rw [permanent_eq_permPruned F D8 (matFace F a b c d z h) hsupp]
  -- Lazy kernel WHNF reduction of permPruned on D8 yields the exact 6-matching tree!
  have hred : permPruned F 8 D8 (matFace F a b c d z h) =
      (F.add (F.add (F.add (F.add F.zero
        (F.mul a (F.add F.zero (F.mul a (F.add F.zero (F.mul (rfSub F F.one b)
          (F.add (F.add F.zero (F.mul c (F.add F.zero (F.mul (rfSub F F.one z) (F.add F.zero (F.mul (rfSub F F.one h) (F.add F.zero (F.mul c (F.add F.zero (F.mul (rfSub F F.one d) F.one))))))))))
                 (F.mul d (F.add F.zero (F.mul (rfSub F F.one z) (F.add F.zero (F.mul (rfSub F F.one h) (F.add F.zero (F.mul (rfSub F F.one c) (F.add F.zero (F.mul d F.one))))))))))))))))
        (F.mul b (F.add F.zero (F.mul (rfSub F F.one a) (F.add F.zero (F.mul b
          (F.add (F.add F.zero (F.mul c (F.add F.zero (F.mul (rfSub F F.one z) (F.add F.zero (F.mul (rfSub F F.one h) (F.add F.zero (F.mul c (F.add F.zero (F.mul (rfSub F F.one d) F.one))))))))))
                 (F.mul d (F.add F.zero (F.mul (rfSub F F.one z) (F.add F.zero (F.mul (rfSub F F.one h) (F.add F.zero (F.mul (rfSub F F.one c) (F.add F.zero (F.mul d F.one))))))))))))))))
        (F.mul z (F.add F.zero (F.mul (rfSub F F.one a) (F.add F.zero (F.mul (rfSub F F.one b) (F.add F.zero (F.mul (rfSub F F.one (F.add a b)) (F.add F.zero (F.mul z (F.add F.zero (F.mul (rfSub F F.one h) (F.add F.zero (F.mul (rfSub F F.one c) (F.add F.zero (F.mul (rfSub F F.one d) F.one))))))))))))))))
        (F.mul h (F.add F.zero (F.mul (rfSub F F.one a) (F.add F.zero (F.mul (rfSub F F.one b) (F.add F.zero (F.mul (rfSub F F.one (F.add a b)) (F.add F.zero (F.mul (rfSub F F.one z) (F.add F.zero (F.mul h (F.add F.zero (F.mul (rfSub F F.one c) (F.add F.zero (F.mul (rfSub F F.one d) F.one)))))))))))))))) := rfl
  rw [hred]
  simp only [F.zero_add, mul_one, F.left_distrib]
  -- Match the 6 products with P8 via bundleF_pair and bundleG_pair
  conv =>
    rhs
    unfold P8
    rw [← hzheq, ← bundleF_pair F a b, ← bundleG_pair F a b, ← bundleG_pair F z h, ← bundleF_pair F z h,
        ← hcdeq, ← bundleF_pair F c d, ← bundleG_pair F c d]
  -- Expand RHS into the same 6 matching products and align by comm/assoc
  simp only [F.left_distrib, right_distrib, F.mul_assoc]
  have htail4 : ∀ x y p q : R,
      F.mul x (F.mul y (F.mul p q)) = F.mul p (F.mul q (F.mul x y)) := fun x y p q => by
    rw [← F.mul_assoc x y (F.mul p q), F.mul_comm (F.mul x y) (F.mul p q), F.mul_assoc p q]
  have ht1 :
      F.mul a (F.mul a (F.mul (rfSub F F.one b) (F.mul c (F.mul (rfSub F F.one z)
        (F.mul (rfSub F F.one h) (F.mul c (rfSub F F.one d))))))) =
      F.mul a (F.mul a (F.mul (rfSub F F.one b) (F.mul c (F.mul c (F.mul (rfSub F F.one d)
        (F.mul (rfSub F F.one z) (rfSub F F.one h))))))) := by
    congr 1; congr 1; congr 1; congr 1
    exact htail4 _ _ _ _
  have ht2 :
      F.mul a (F.mul a (F.mul (rfSub F F.one b) (F.mul d (F.mul (rfSub F F.one z)
        (F.mul (rfSub F F.one h) (F.mul (rfSub F F.one c) d)))))) =
      F.mul a (F.mul a (F.mul (rfSub F F.one b) (F.mul d (F.mul d (F.mul (rfSub F F.one c)
        (F.mul (rfSub F F.one z) (rfSub F F.one h))))))) := by
    congr 1; congr 1; congr 1; congr 1
    rw [F.mul_comm (rfSub F F.one c) d]
    exact htail4 _ _ _ _
  have ht3 :
      F.mul b (F.mul (rfSub F F.one a) (F.mul b (F.mul c (F.mul (rfSub F F.one z)
        (F.mul (rfSub F F.one h) (F.mul c (rfSub F F.one d))))))) =
      F.mul b (F.mul b (F.mul (rfSub F F.one a) (F.mul c (F.mul c (F.mul (rfSub F F.one d)
        (F.mul (rfSub F F.one z) (rfSub F F.one h))))))) := by
    congr 1
    rw [mul_swap2 F (rfSub F F.one a) b]
    congr 1; congr 1; congr 1
    exact htail4 _ _ _ _
  have ht4 :
      F.mul b (F.mul (rfSub F F.one a) (F.mul b (F.mul d (F.mul (rfSub F F.one z)
        (F.mul (rfSub F F.one h) (F.mul (rfSub F F.one c) d)))))) =
      F.mul b (F.mul b (F.mul (rfSub F F.one a) (F.mul d (F.mul d (F.mul (rfSub F F.one c)
        (F.mul (rfSub F F.one z) (rfSub F F.one h))))))) := by
    congr 1
    rw [mul_swap2 F (rfSub F F.one a) b]
    congr 1; congr 1; congr 1
    rw [F.mul_comm (rfSub F F.one c) d]
    exact htail4 _ _ _ _
  have hmove5 : ∀ u a' b' t' p q c' d' : R,
      F.mul u (F.mul a' (F.mul b' (F.mul t' (F.mul p (F.mul q (F.mul c' d')))))) =
      F.mul t' (F.mul a' (F.mul b' (F.mul c' (F.mul d' (F.mul u (F.mul p q)))))) := fun u a' b' t' p q c' d' => by
    rw [mul_swap2 F u a', mul_swap2 F u b', mul_swap2 F u t']
    rw [mul_swap2 F b' t', mul_swap2 F a' t']
    congr 1; congr 1; congr 1
    rw [← F.mul_assoc p q (F.mul c' d'), ← F.mul_assoc u (F.mul p q) (F.mul c' d'),
        F.mul_comm (F.mul u (F.mul p q)) (F.mul c' d'), F.mul_assoc c' d']
  have ht5 :
      F.mul z (F.mul (rfSub F F.one a) (F.mul (rfSub F F.one b) (F.mul (rfSub F F.one (F.add a b))
        (F.mul z (F.mul (rfSub F F.one h) (F.mul (rfSub F F.one c) (rfSub F F.one d))))))) =
      F.mul (rfSub F F.one (F.add a b)) (F.mul (rfSub F F.one a) (F.mul (rfSub F F.one b)
        (F.mul (rfSub F F.one c) (F.mul (rfSub F F.one d) (F.mul z (F.mul z (rfSub F F.one h))))))) :=
    hmove5 _ _ _ _ _ _ _ _
  have ht6 :
      F.mul h (F.mul (rfSub F F.one a) (F.mul (rfSub F F.one b) (F.mul (rfSub F F.one (F.add a b))
        (F.mul (rfSub F F.one z) (F.mul h (F.mul (rfSub F F.one c) (rfSub F F.one d))))))) =
      F.mul (rfSub F F.one (F.add a b)) (F.mul (rfSub F F.one a) (F.mul (rfSub F F.one b)
        (F.mul (rfSub F F.one c) (F.mul (rfSub F F.one d) (F.mul h (F.mul h (rfSub F F.one z))))))) := by
    rw [hmove5]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    exact F.mul_comm (rfSub F F.one z) h
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  simp only [F.add_assoc]
  have hswap : ∀ x y z : R, F.add x (F.add y z) = F.add y (F.add x z) := fun x y z => by
    rw [← F.add_assoc, F.add_comm x y, F.add_assoc]
  congr 1
  rw [hswap]
  congr 1; congr 1; congr 1
  rw [← hzheq, right_distrib, right_distrib, F.add_assoc]

/-! ## Section 6: Corner Positivity (`> 1/50`) and Unique Global Minimum `q_8(t) ≥ q_8(β)` -/

/-- Exact rational corner value `C_{ijk}(t)` at `(U, V, W) = (i, j, k)`. -/
private def cornerC (i j k : Bool) (t : R) : R :=
  let u := if i then rfDiv F (F.mul t t) (rfInt F 4) else F.zero
  let v := if j then rfDiv F (F.mul t t) (rfInt F 4) else F.zero
  let omt := rfSub F F.one t
  let w := if k then rfDiv F (F.mul omt omt) (rfInt F 4) else F.zero
  P8 F t u v w

/-- Multiaffine convex combination identity (3.8) of `arXiv:2608.13025`:
    for `u = U * t^2 / 4`, `v = V * t^2 / 4`, `w = W * (1-t)^2 / 4`,
    `P8(t, u, v, w)` is the exact convex combination of the 8 corners `cornerC i j k t`. -/
private theorem P8_multiaffine (t U V W : R) :
    let u := F.mul U (rfDiv F (F.mul t t) (rfInt F 4))
    let v := F.mul V (rfDiv F (F.mul t t) (rfInt F 4))
    let omt := rfSub F F.one t
    let w := F.mul W (rfDiv F (F.mul omt omt) (rfInt F 4))
    let u0 := rfSub F F.one U
    let v0 := rfSub F F.one V
    let w0 := rfSub F F.one W
    P8 F t u v w =
      F.add
        (F.add
          (F.add (F.mul (F.mul u0 (F.mul v0 w0)) (cornerC F false false false t))
                 (F.mul (F.mul u0 (F.mul v0 W))  (cornerC F false false true  t)))
          (F.add (F.mul (F.mul u0 (F.mul V  w0)) (cornerC F false true  false t))
                 (F.mul (F.mul u0 (F.mul V  W))  (cornerC F false true  true  t))))
        (F.add
          (F.add (F.mul (F.mul U  (F.mul v0 w0)) (cornerC F true  false false t))
                 (F.mul (F.mul U  (F.mul v0 W))  (cornerC F true  false true  t)))
          (F.add (F.mul (F.mul U  (F.mul V  w0)) (cornerC F true  true  false t))
                 (F.mul (F.mul U  (F.mul V  W))  (cornerC F true  true  true  t)))) := by
  intro u v omt w u0 v0 w0
  -- Affine interpolation lemma: for any affine function f(x) = a + b*x,
  -- f(X * c) = (1 - X) * f(0) + X * f(c)
  have haff : ∀ (a b c X : R),
      F.add a (F.mul b (F.mul X c)) =
      F.add (F.mul (rfSub F F.one X) a) (F.mul X (F.add a (F.mul b c))) := fun a b c X => by
    rw [sub_mul, F.one_mul, F.left_distrib]
    unfold rfSub
    rw [F.add_assoc, ← F.add_assoc (F.neg (F.mul X a)), neg_add_cancel, F.zero_add,
        ← F.mul_assoc X b c, F.mul_comm X b, F.mul_assoc b X c]
  have hF_aff : ∀ (s c X : R),
      bundleF F s (F.mul X c) =
      F.add (F.mul (rfSub F F.one X) (bundleF F s F.zero)) (F.mul X (bundleF F s c)) := fun s c X => by
    unfold bundleF rfSub
    rw [mul_zero, neg_zero, add_zero]
    have h := haff (F.mul s s) (F.neg (F.add s (rfInt F 2))) c X
    simp only [neg_mul] at h
    exact h
  have hG_aff : ∀ (s c X : R),
      bundleG F s (F.mul X c) =
      F.add (F.mul (rfSub F F.one X) (bundleG F s F.zero)) (F.mul X (bundleG F s c)) := fun s c X => by
    unfold bundleG
    rw [add_zero]
    have h := haff (rfSub F F.one s) F.one c X
    simp only [F.one_mul] at h
    exact h
  have hP_aff_u : ∀ (x y : R),
      P8 F t u x y = F.add (F.mul u0 (P8 F t F.zero x y))
        (F.mul U (P8 F t (rfDiv F (F.mul t t) (rfInt F 4)) x y)) := fun x y => by
    unfold P8
    rw [hF_aff t _ U, hG_aff t _ U]
    simp only [F.left_distrib, right_distrib, F.mul_assoc]
    -- Rearrange 4 additive terms
    have h4 : ∀ p1 p2 q1 q2 : R,
        F.add (F.add p1 p2) (F.add q1 q2) = F.add (F.add p1 q1) (F.add p2 q2) := fun p1 p2 q1 q2 => by
      rw [F.add_assoc, ← F.add_assoc p2 q1, F.add_comm p2 q1, F.add_assoc q1 p2, ← F.add_assoc]
    rw [h4]
    congr 1
    · congr 1
      rw [← F.mul_assoc (rfSub F F.one t) u0, F.mul_comm (rfSub F F.one t) u0, F.mul_assoc u0]
    · congr 1
      rw [← F.mul_assoc (rfSub F F.one t) U, F.mul_comm (rfSub F F.one t) U, F.mul_assoc U]
  have hP_aff_v : ∀ (x y : R),
      P8 F t x v y = F.add (F.mul v0 (P8 F t x F.zero y))
        (F.mul V (P8 F t x (rfDiv F (F.mul t t) (rfInt F 4)) y)) := fun x y => by
    unfold P8
    rw [hF_aff t _ V, hG_aff t _ V]
    simp only [F.left_distrib, right_distrib, F.mul_assoc]
    have h4 : ∀ p1 p2 q1 q2 : R,
        F.add (F.add p1 p2) (F.add q1 q2) = F.add (F.add p1 q1) (F.add p2 q2) := fun p1 p2 q1 q2 => by
      rw [F.add_assoc, ← F.add_assoc p2 q1, F.add_comm p2 q1, F.add_assoc q1 p2, ← F.add_assoc]
    rw [h4]
    congr 1
    · congr 1
      · rw [← F.mul_assoc (bundleF F t x) v0, F.mul_comm (bundleF F t x) v0, F.mul_assoc v0]
      · rw [← F.mul_assoc (bundleG F t x) v0, F.mul_comm (bundleG F t x) v0, F.mul_assoc v0,
            ← F.mul_assoc (rfSub F F.one t) v0, F.mul_comm (rfSub F F.one t) v0, F.mul_assoc v0]
    · congr 1
      · rw [← F.mul_assoc (bundleF F t x) V, F.mul_comm (bundleF F t x) V, F.mul_assoc V]
      · rw [← F.mul_assoc (bundleG F t x) V, F.mul_comm (bundleG F t x) V, F.mul_assoc V,
            ← F.mul_assoc (rfSub F F.one t) V, F.mul_comm (rfSub F F.one t) V, F.mul_assoc V]
  have hP_aff_w : ∀ (x y : R),
      P8 F t x y w = F.add (F.mul w0 (P8 F t x y F.zero))
        (F.mul W (P8 F t x y (rfDiv F (F.mul omt omt) (rfInt F 4)))) := fun x y => by
    unfold P8
    rw [hG_aff omt _ W, hF_aff omt _ W]
    simp only [F.left_distrib, F.mul_assoc]
    have h4 : ∀ p1 p2 q1 q2 : R,
        F.add (F.add p1 p2) (F.add q1 q2) = F.add (F.add p1 q1) (F.add p2 q2) := fun p1 p2 q1 q2 => by
      rw [F.add_assoc, ← F.add_assoc p2 q1, F.add_comm p2 q1, F.add_assoc q1 p2, ← F.add_assoc]
    rw [h4]
    congr 1
    · congr 1
      · rw [← F.mul_assoc (bundleF F t y) w0, F.mul_comm (bundleF F t y) w0, F.mul_assoc w0,
            ← F.mul_assoc (bundleF F t x) w0, F.mul_comm (bundleF F t x) w0, F.mul_assoc w0]
      · rw [← F.mul_assoc (bundleG F t y) w0, F.mul_comm (bundleG F t y) w0, F.mul_assoc w0,
            ← F.mul_assoc (bundleG F t x) w0, F.mul_comm (bundleG F t x) w0, F.mul_assoc w0,
            ← F.mul_assoc omt w0, F.mul_comm omt w0, F.mul_assoc w0]
    · congr 1
      · rw [← F.mul_assoc (bundleF F t y) W, F.mul_comm (bundleF F t y) W, F.mul_assoc W,
            ← F.mul_assoc (bundleF F t x) W, F.mul_comm (bundleF F t x) W, F.mul_assoc W]
      · rw [← F.mul_assoc (bundleG F t y) W, F.mul_comm (bundleG F t y) W, F.mul_assoc W,
            ← F.mul_assoc (bundleG F t x) W, F.mul_comm (bundleG F t x) W, F.mul_assoc W,
            ← F.mul_assoc omt W, F.mul_comm omt W, F.mul_assoc W]
  rw [hP_aff_u, hP_aff_v, hP_aff_v, hP_aff_w, hP_aff_w, hP_aff_w, hP_aff_w]
  unfold cornerC
  dsimp only
  simp only [↓reduceIte, Bool.false_eq_true, F.left_distrib, ← F.mul_assoc]
  simp only [F.mul_assoc]
  rfl

/-! ### Exact Polynomial Expressions & Bounds for the 8 Corners -/

private def bern1Poly (N : Nat) (cs : List Int) : List Int :=
  let rec go : Nat → List Int → List Int
    | _, [] => []
    | k, c :: rest =>
      p1Add (p1Scale c (p1Mul (p1Pow [0, 1] k) (p1Pow [1, -1] (N - k)))) (go (k + 1) rest)
  go 0 cs

private theorem eval1_bern1Poly_nonneg (t : R) (ht0 : F.le F.zero t) (ht1 : F.le t F.one)
    (N : Nat) (cs : List Int) (hpos : cs.all (fun c => decide (0 ≤ c)) = true) :
    F.le F.zero (eval1 F t (bern1Poly N cs)) := by
  unfold bern1Poly
  have hgo : ∀ (k : Nat) (l : List Int), l.all (fun c => decide (0 ≤ c)) = true →
      F.le F.zero (eval1 F t (bern1Poly.go N k l)) := by
    intro k l hl
    induction l generalizing k with
    | nil => exact F.le_refl F.zero
    | cons c rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [bern1Poly.go, eval1_add, eval1_scale, eval1_mul, eval1_pow]
      apply add_nonneg F
      · have hc : F.le F.zero (rfInt F c) := by
          have hc0 := hl.1
          cases c with
          | ofNat n => exact rfNat_nonneg F n
          | negSucc _ => omega
        have ht_ev : eval1 F t [0, 1] = t := by
          simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
        have homt_ev : eval1 F t [1, -1] = rfSub F F.one t := eval1_one_sub F t
        rw [ht_ev, homt_ev]
        exact F.mul_nonneg _ _ hc
          (F.mul_nonneg _ _ (rfPow_nonneg F ht0 k) (rfPow_nonneg F (sub_nonneg_of_le F ht1) (N - k)))
      · exact ih (k + 1) hl.2
  exact hgo 0 cs hpos

private theorem bundleF_zero_eq (s : R) : bundleF F s F.zero = F.mul s s := by
  unfold bundleF rfSub; rw [mul_zero, neg_zero, add_zero]

private theorem bundleG_zero_eq (s : R) : bundleG F s F.zero = rfSub F F.one s := by
  unfold bundleG; rw [add_zero]

private theorem bundleF_max_eq (s : R) :
    F.mul (rfInt F 4) (bundleF F s (rfDiv F (F.mul s s) (rfInt F 4))) =
      F.mul (F.mul s s) (rfSub F (rfInt F 2) s) := by
  have h4 : rfInt F 4 ≠ F.zero := Ne.symm (rfInt_pos F 4 (by omega)).2
  unfold bundleF
  rw [mul_sub, F.mul_comm (F.add s (rfInt F 2)), ← F.mul_assoc (rfInt F 4) (rfDiv F (F.mul s s) (rfInt F 4)),
      div_mul_cancel F h4, F.mul_comm (rfInt F 4) (F.mul s s), ← mul_sub]
  congr 1
  unfold rfSub
  rw [neg_add, F.add_comm (F.neg s), ← F.add_assoc]
  congr 1
  have h42 : rfInt F 4 = F.add (rfInt F 2) (rfInt F 2) := rfInt_add F 2 2
  rw [h42, F.add_assoc, F.add_neg_cancel, add_zero]

private theorem bundleG_max_eq (s : R) :
    F.mul (rfInt F 4) (bundleG F s (rfDiv F (F.mul s s) (rfInt F 4))) =
      F.mul (rfSub F (rfInt F 2) s) (rfSub F (rfInt F 2) s) := by
  have h4 : rfInt F 4 ≠ F.zero := Ne.symm (rfInt_pos F 4 (by omega)).2
  unfold bundleG
  rw [F.left_distrib, div_mul_cancel F h4]
  have htrim : p1Trim (p1Add (p1Scale 4 [1, -1]) [0, 0, 1]) = p1Trim (p1Mul [2, -1] [2, -1]) := rfl
  have hev := eval1_eq_of_trim F s _ _ htrim
  rw [eval1_add, eval1_scale, eval1_mul] at hev
  have h1 : eval1 F s [1, -1] = rfSub F F.one s := eval1_one_sub F s
  have h2 : eval1 F s [0, 0, 1] = F.mul s s := by
    simp only [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
  have h3 : eval1 F s [2, -1] = rfSub F (rfInt F 2) s := eval1_two_sub F s
  rw [h1, h2, h3] at hev
  exact hev

private theorem sub_one_sub (t : R) : rfSub F F.one (rfSub F F.one t) = t := by
  unfold rfSub; rw [neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]

private theorem sub_two_one_sub (t : R) : rfSub F (rfInt F 2) (rfSub F F.one t) = F.add F.one t := by
  unfold rfSub
  have h2 : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
  rw [h2, neg_add, neg_neg, F.add_assoc F.one F.one, ← F.add_assoc F.one (F.neg F.one),
      F.add_neg_cancel, F.zero_add]

/-- Exact formula `64 * C_{111}(t) = eval1 F t [16, -64, 88, -24, -59, 82, -43, 8]`. -/
private def q8Poly64 : List Int := [16, -64, 88, -24, -59, 82, -43, 8]

private theorem C111_mul64 (t : R) :
    F.mul (rfInt F 64) (cornerC F true true true t) = eval1 F t q8Poly64 := by
  unfold cornerC P8
  simp only [↓reduceIte]
  have h64 : rfInt F 64 = F.mul (rfInt F 4) (F.mul (rfInt F 4) (rfInt F 4)) := by
    rw [← rfInt_mul, ← rfInt_mul]; rfl
  rw [h64, F.left_distrib]
  have hterm1 :
      F.mul (F.mul (rfInt F 4) (F.mul (rfInt F 4) (rfInt F 4)))
        (F.mul (F.mul (bundleF F t (rfDiv F (F.mul t t) (rfInt F 4)))
                      (bundleF F t (rfDiv F (F.mul t t) (rfInt F 4))))
               (bundleG F (rfSub F F.one t) (rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4)))) =
      F.mul (F.mul (F.mul (F.mul t t) (rfSub F (rfInt F 2) t))
                   (F.mul (F.mul t t) (rfSub F (rfInt F 2) t)))
            (F.mul (F.add F.one t) (F.add F.one t)) := by
    have hrearr : ∀ a b c x y z : R,
        F.mul (F.mul a (F.mul b c)) (F.mul (F.mul x y) z) =
        F.mul (F.mul (F.mul a x) (F.mul b y)) (F.mul c z) := fun a b c x y z => by
      rw [← F.mul_assoc a b c, mul_interchange F (F.mul a b) c (F.mul x y) z,
          mul_interchange F a b x y]
    rw [hrearr, bundleF_max_eq, bundleG_max_eq, sub_two_one_sub]
  have hterm2 :
      F.mul (F.mul (rfInt F 4) (F.mul (rfInt F 4) (rfInt F 4)))
        (F.mul (rfSub F F.one t)
          (F.mul (F.mul (bundleG F t (rfDiv F (F.mul t t) (rfInt F 4)))
                        (bundleG F t (rfDiv F (F.mul t t) (rfInt F 4))))
                 (bundleF F (rfSub F F.one t) (rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4))))) =
      F.mul (rfSub F F.one t)
        (F.mul (F.mul (F.mul (rfSub F (rfInt F 2) t) (rfSub F (rfInt F 2) t))
                      (F.mul (rfSub F (rfInt F 2) t) (rfSub F (rfInt F 2) t)))
               (F.mul (F.mul (rfSub F F.one t) (rfSub F F.one t)) (F.add F.one t))) := by
    rw [← F.mul_assoc (F.mul (rfInt F 4) _), F.mul_comm (F.mul (rfInt F 4) _) (rfSub F F.one t), F.mul_assoc]
    congr 1
    have hrearr : ∀ a b c x y z : R,
        F.mul (F.mul a (F.mul b c)) (F.mul (F.mul x y) z) =
        F.mul (F.mul (F.mul a x) (F.mul b y)) (F.mul c z) := fun a b c x y z => by
      rw [← F.mul_assoc a b c, mul_interchange F (F.mul a b) c (F.mul x y) z,
          mul_interchange F a b x y]
    rw [hrearr, bundleG_max_eq, bundleF_max_eq, sub_two_one_sub]
  rw [hterm1, hterm2]
  have htrim :
      p1Trim (p1Add
        (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) (p1Mul [0, 0, 1] [2, -1])) (p1Mul [1, 1] [1, 1]))
        (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) (p1Mul [2, -1] [2, -1]))
          (p1Mul (p1Mul [1, -1] [1, -1]) [1, 1])))) =
      p1Trim q8Poly64 := rfl
  have hev := eval1_eq_of_trim F t _ _ htrim
  simp only [eval1_add, eval1_mul] at hev
  have ht2 : eval1 F t [0, 0, 1] = F.mul t t := by
    simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
  have h2mt : eval1 F t [2, -1] = rfSub F (rfInt F 2) t := eval1_two_sub F t
  have h1pt : eval1 F t [1, 1] = F.add F.one t := by
    simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
  have h1mt : eval1 F t [1, -1] = rfSub F F.one t := eval1_one_sub F t
  rw [ht2, h2mt, h1pt, h1mt] at hev
  exact hev

/-- Helper: `50 * C_{ijk}(t) > 1` for all 7 non-`(1,1,1)` corners on `t ∈ [0, 1]`. -/
private theorem corner_gt_inv50 (i j k : Bool) (hnot : ¬ (i = true ∧ j = true ∧ k = true))
    (t : R) (ht0 : F.le F.zero t) (ht1 : F.le t F.one) :
    rfLt F F.one (F.mul (rfInt F 50) (cornerC F i j k t)) := by
  have h16_gt : ∀ x : R, F.le F.one (F.mul (rfInt F 16) x) → rfLt F F.one (F.mul (rfInt F 50) x) := by
    intro x hx
    apply mul_lt_cancel_pos_left F (rfInt_pos F 16 (by omega))
    rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 16) (rfInt F 50), F.mul_assoc]
    have h50 := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 hx
    rw [mul_one] at h50
    have h16_50 : rfLt F (rfInt F 16) (rfInt F 50) := by
      apply lt_of_sub_pos F
      have : rfInt F 50 = F.add (rfInt F 16) (rfInt F 34) := rfInt_add F 16 34
      rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 34 (by omega)
    exact lt_of_lt_of_le F h16_50 h50
  have hC100 : ∀ u : R, F.le F.zero u → F.le u F.one →
      rfLt F F.one (F.mul (rfInt F 50) (cornerC F true false false u)) := by
    intro u hu0 hu1
    -- 4 * C100(u) = u^5*(2-u) + (1-u)^4*(2-u)^2
    have h4C : F.mul (rfInt F 4) (cornerC F true false false u) =
        F.add (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))
              (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)) := by
      unfold cornerC P8
      simp only [↓reduceIte, Bool.false_eq_true, bundleF_zero_eq, bundleG_zero_eq, sub_one_sub]
      rw [F.left_distrib]
      have h1 : F.mul (rfInt F 4) (F.mul (F.mul (bundleF F u (rfDiv F (F.mul u u) (rfInt F 4))) (F.mul u u)) u) =
          F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u) := by
        rw [← F.mul_assoc, ← F.mul_assoc, bundleF_max_eq]
        simp only [rfPow, F.one_mul, F.mul_assoc]
        congr 1; congr 1
        rw [mul_swap2 F (rfSub F (rfInt F 2) u) u, mul_swap2 F (rfSub F (rfInt F 2) u) u,
            F.mul_comm (rfSub F (rfInt F 2) u) u]
      have h2 : F.mul (rfInt F 4) (F.mul (rfSub F F.one u) (F.mul (F.mul (bundleG F u (rfDiv F (F.mul u u) (rfInt F 4)))
            (rfSub F F.one u)) (F.mul (rfSub F F.one u) (rfSub F F.one u)))) =
          F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2) := by
        rw [← F.mul_assoc (rfInt F 4), F.mul_comm (rfInt F 4) (rfSub F F.one u), F.mul_assoc,
            ← F.mul_assoc (rfInt F 4), ← F.mul_assoc (rfInt F 4), bundleG_max_eq]
        simp only [rfPow, F.one_mul, F.mul_assoc]
        congr 1
        rw [← F.mul_assoc (rfSub F (rfInt F 2) u) (rfSub F (rfInt F 2) u),
            F.mul_comm (F.mul (rfSub F (rfInt F 2) u) (rfSub F (rfInt F 2) u)),
            F.mul_assoc (rfSub F F.one u), F.mul_assoc (rfSub F F.one u)]
      rw [h1, h2]
    -- Show 50 * (4 * C100(u)) > 4, i.e., 25 * (X4 + Y4) > 2 where X4 = u^5*(2-u), Y4 = (1-u)^4*(2-u)^2
    apply mul_lt_cancel_pos_left F (rfInt_pos F 4 (by omega))
    rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 4) (rfInt F 50), F.mul_assoc, h4C]
    have h2mu_nn : F.le F.zero (rfSub F (rfInt F 2) u) := by
      have h12 : F.le F.one (rfInt F 2) := by
        have : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
        rw [this]; have := F.add_le_add_left F.zero F.one F.one (zero_le_one F); rw [add_zero] at this; exact this
      exact sub_nonneg_of_le F (F.le_trans _ _ _ hu1 h12)
    have hX_nn : F.le F.zero (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)) :=
      F.mul_nonneg _ _ (rfPow_nonneg F hu0 5) h2mu_nn
    have hY_nn : F.le F.zero (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)) :=
      F.mul_nonneg _ _ (rfPow_nonneg F (sub_nonneg_of_le F hu1) 4) (rfPow_nonneg F h2mu_nn 2)
    have h10 := rfInt_pos F 10 (by omega)
    -- 4-interval case split on 10*u vs 5, 6, 7 (zero fractions needed!)
    cases F.le_total (F.mul (rfInt F 10) u) (rfInt F 5) with
    | inl hle5 =>
      -- 10*u ≤ 5 => 10*(1-u) ≥ 5 and 10*(2-u) ≥ 15 => 10^6 * Y4 ≥ 5^4 * 15^2 = 140625; 50*140625 = 7031250 > 4000000
      apply mul_lt_cancel_pos_left F (rfPow_pos F h10 6)
      have hsub1 : F.le (rfInt F 5) (F.mul (rfInt F 10) (rfSub F F.one u)) := by
        rw [mul_sub, mul_one]; apply le_of_sub_nonneg F
        have : rfSub F (rfSub F (rfInt F 10) (F.mul (rfInt F 10) u)) (rfInt F 5) =
            rfSub F (rfInt F 5) (F.mul (rfInt F 10) u) := by
          exact sub_sub_eq_of_add F (rfInt_add F 5 5)
        rw [this]; exact sub_nonneg_of_le F hle5
      have hsub2 : F.le (rfInt F 15) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
        rw [mul_sub, ← rfInt_mul]; apply le_of_sub_nonneg F
        have h20 : rfInt F (10 * 2) = rfInt F 20 := rfl
        have h20' : rfInt F 20 = F.add (rfInt F 5) (rfInt F 15) := rfInt_add F 5 15
        rw [h20, sub_sub_eq_of_add F h20']
        exact sub_nonneg_of_le F hle5
      have hpow_mul : ∀ (c x : R) (m : Nat), F.mul (rfPow F c m) (rfPow F x m) = rfPow F (F.mul c x) m := by
        intro c x m; induction m with
        | zero => simp [rfPow, F.one_mul]
        | succ m ih =>
          simp only [rfPow]
          rw [← ih, F.mul_assoc (rfPow F c m), ← F.mul_assoc c (rfPow F x m),
              F.mul_comm c (rfPow F x m), F.mul_assoc (rfPow F x m), ← F.mul_assoc]
      have hY_scale : F.mul (rfPow F (rfInt F 10) 6)
          (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)) =
          F.mul (rfPow F (F.mul (rfInt F 10) (rfSub F F.one u)) 4)
                (rfPow F (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) 2) := by
        have h6 : rfPow F (rfInt F 10) 6 = F.mul (rfPow F (rfInt F 10) 4) (rfPow F (rfInt F 10) 2) := by
          simp [rfPow, F.one_mul, F.mul_assoc]
        rw [h6, ← hpow_mul, ← hpow_mul]
        exact mul_interchange F _ _ _ _
      have hY_ge : F.le (rfInt F 140625)
          (F.mul (rfPow F (rfInt F 10) 6)
            (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2))) := by
        rw [hY_scale]
        have h4 := rfPow_le_pow F (rfInt_pos F 5 (by omega)).1 hsub1 4
        have h2 := rfPow_le_pow F (rfInt_pos F 15 (by omega)).1 hsub2 2
        have hmul := F.le_trans _ _ _
          (mul_le_mul_of_nonneg_right F (rfPow_nonneg F (rfInt_pos F 15 (by omega)).1 2) h4)
          (mul_le_mul_of_nonneg_left F (rfPow_nonneg F (F.le_trans _ _ _ (rfInt_pos F 5 (by omega)).1 hsub1) 4) h2)
        have hc : F.mul (rfPow F (rfInt F 5) 4) (rfPow F (rfInt F 15) 2) = rfInt F 140625 := by
          simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
        rw [hc] at hmul; exact hmul
      have hle_sum : F.le (F.mul (rfPow F (rfInt F 10) 6)
            (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)))
          (F.mul (rfPow F (rfInt F 10) 6) (F.add (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))
            (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)))) := by
        apply mul_le_mul_of_nonneg_left F (rfPow_nonneg F h10.1 6)
        have := add_le_add_right F (c := F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)) hX_nn
        rw [F.zero_add] at this; exact this
      have h50_ge := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 (F.le_trans _ _ _ hY_ge hle_sum)
      rw [← F.mul_assoc, F.mul_comm (rfInt F 50) (rfPow F (rfInt F 10) 6), F.mul_assoc] at h50_ge
      have hL : F.mul (rfPow F (rfInt F 10) 6) (rfInt F 4) = rfInt F 4000000 := by
        simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
      have hR : F.mul (rfInt F 50) (rfInt F 140625) = rfInt F 7031250 := (rfInt_mul F 50 140625).symm
      rw [hL]; rw [hR] at h50_ge
      have hlt : rfLt F (rfInt F 4000000) (rfInt F 7031250) := by
        apply lt_of_sub_pos F
        have : rfInt F 7031250 = F.add (rfInt F 4000000) (rfInt F 3031250) := rfInt_add F 4000000 3031250
        rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 3031250 (by omega)
      exact lt_of_lt_of_le F hlt h50_ge
    | inr hge5 =>
      have hpow_mul : ∀ (c x : R) (m : Nat), F.mul (rfPow F c m) (rfPow F x m) = rfPow F (F.mul c x) m := by
        intro c x m; induction m with
        | zero => simp [rfPow, F.one_mul]
        | succ m ih =>
          simp only [rfPow]
          rw [← ih, F.mul_assoc (rfPow F c m), ← F.mul_assoc c (rfPow F x m),
              F.mul_comm c (rfPow F x m), F.mul_assoc (rfPow F x m), ← F.mul_assoc]
      cases F.le_total (F.mul (rfInt F 10) u) (rfInt F 6) with
      | inl hle6 =>
        -- 5 ≤ 10u ≤ 6 => 10^6 X4 ≥ 5^5 * 14 = 43750, 10^6 Y4 ≥ 4^4 * 14^2 = 50176; 50*(43750+50176) = 4696300 > 4000000
        apply mul_lt_cancel_pos_left F (rfPow_pos F h10 6)
        have hsub1 : F.le (rfInt F 4) (F.mul (rfInt F 10) (rfSub F F.one u)) := by
          rw [mul_sub, mul_one]; apply le_of_sub_nonneg F
          have : rfSub F (rfSub F (rfInt F 10) (F.mul (rfInt F 10) u)) (rfInt F 4) =
              rfSub F (rfInt F 6) (F.mul (rfInt F 10) u) := by
            exact sub_sub_eq_of_add F (rfInt_add F 6 4)
          rw [this]; exact sub_nonneg_of_le F hle6
        have hsub2 : F.le (rfInt F 14) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
          rw [mul_sub, ← rfInt_mul]; apply le_of_sub_nonneg F
          have h20 : rfInt F (10 * 2) = rfInt F 20 := rfl
          have h20' : rfInt F 20 = F.add (rfInt F 6) (rfInt F 14) := rfInt_add F 6 14
          rw [h20, sub_sub_eq_of_add F h20']
          exact sub_nonneg_of_le F hle6
        have hX_scale : F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)) =
            F.mul (rfPow F (F.mul (rfInt F 10) u) 5) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
          change F.mul (F.mul (rfPow F (rfInt F 10) 5) (rfInt F 10)) _ = _
          rw [← hpow_mul]; simp only [F.mul_assoc]
          congr 1; exact mul_swap2 F (rfInt F 10) (rfPow F u 5) _
        have hY_scale : F.mul (rfPow F (rfInt F 10) 6)
            (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)) =
            F.mul (rfPow F (F.mul (rfInt F 10) (rfSub F F.one u)) 4)
                  (rfPow F (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) 2) := by
          have h6 : rfPow F (rfInt F 10) 6 = F.mul (rfPow F (rfInt F 10) 4) (rfPow F (rfInt F 10) 2) := by
            simp [rfPow, F.one_mul, F.mul_assoc]
          rw [h6, ← hpow_mul, ← hpow_mul]
          exact mul_interchange F _ _ _ _
        have hX_ge : F.le (rfInt F 43750) (F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))) := by
          rw [hX_scale]
          have h5 := rfPow_le_pow F (rfInt_pos F 5 (by omega)).1 hge5 5
          have hmul := F.le_trans _ _ _
            (mul_le_mul_of_nonneg_right F (rfInt_pos F 14 (by omega)).1 h5)
            (mul_le_mul_of_nonneg_left F (rfPow_nonneg F (F.le_trans _ _ _ (rfInt_pos F 5 (by omega)).1 hge5) 5) hsub2)
          have hc : F.mul (rfPow F (rfInt F 5) 5) (rfInt F 14) = rfInt F 43750 := by
            simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
          rw [hc] at hmul; exact hmul
        have hY_ge : F.le (rfInt F 50176)
            (F.mul (rfPow F (rfInt F 10) 6)
              (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2))) := by
          rw [hY_scale]
          have h4 := rfPow_le_pow F (rfInt_pos F 4 (by omega)).1 hsub1 4
          have h2 := rfPow_le_pow F (rfInt_pos F 14 (by omega)).1 hsub2 2
          have hmul := F.le_trans _ _ _
            (mul_le_mul_of_nonneg_right F (rfPow_nonneg F (rfInt_pos F 14 (by omega)).1 2) h4)
            (mul_le_mul_of_nonneg_left F (rfPow_nonneg F (F.le_trans _ _ _ (rfInt_pos F 4 (by omega)).1 hsub1) 4) h2)
          have hc : F.mul (rfPow F (rfInt F 4) 4) (rfPow F (rfInt F 14) 2) = rfInt F 50176 := by
            simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
          rw [hc] at hmul; exact hmul
        have hsum_ge := add_le_add F hX_ge hY_ge
        rw [← F.left_distrib, ← rfInt_add] at hsum_ge
        have h50_ge := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 hsum_ge
        rw [← F.mul_assoc, F.mul_comm (rfInt F 50) (rfPow F (rfInt F 10) 6), F.mul_assoc, ← rfInt_mul] at h50_ge
        have hL : F.mul (rfPow F (rfInt F 10) 6) (rfInt F 4) = rfInt F 4000000 := by
          simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
        rw [hL]
        have hlt : rfLt F (rfInt F 4000000) (rfInt F 4696300) := by
          apply lt_of_sub_pos F
          have : rfInt F 4696300 = F.add (rfInt F 4000000) (rfInt F 696300) := rfInt_add F 4000000 696300
          rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 696300 (by omega)
        exact lt_of_lt_of_le F hlt h50_ge
      | inr hge6 =>
        cases F.le_total (F.mul (rfInt F 10) u) (rfInt F 7) with
        | inl hle7 =>
          -- 6 ≤ 10u ≤ 7 => 10^6 X4 ≥ 6^5 * 13 = 101088; 50*101088 = 5054400 > 4000000
          apply mul_lt_cancel_pos_left F (rfPow_pos F h10 6)
          have hsub2 : F.le (rfInt F 13) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
            rw [mul_sub, ← rfInt_mul]; apply le_of_sub_nonneg F
            have h20 : rfInt F (10 * 2) = rfInt F 20 := rfl
            have h20' : rfInt F 20 = F.add (rfInt F 7) (rfInt F 13) := rfInt_add F 7 13
            rw [h20, sub_sub_eq_of_add F h20']
            exact sub_nonneg_of_le F hle7
          have hX_scale : F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)) =
              F.mul (rfPow F (F.mul (rfInt F 10) u) 5) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
            change F.mul (F.mul (rfPow F (rfInt F 10) 5) (rfInt F 10)) _ = _
            rw [← hpow_mul]; simp only [F.mul_assoc]
            congr 1; exact mul_swap2 F (rfInt F 10) (rfPow F u 5) _
          have hX_ge : F.le (rfInt F 101088) (F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))) := by
            rw [hX_scale]
            have h5 := rfPow_le_pow F (rfInt_pos F 6 (by omega)).1 hge6 5
            have hmul := F.le_trans _ _ _
              (mul_le_mul_of_nonneg_right F (rfInt_pos F 13 (by omega)).1 h5)
              (mul_le_mul_of_nonneg_left F (rfPow_nonneg F (F.le_trans _ _ _ (rfInt_pos F 6 (by omega)).1 hge6) 5) hsub2)
            have hc : F.mul (rfPow F (rfInt F 6) 5) (rfInt F 13) = rfInt F 101088 := by
              simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
            rw [hc] at hmul; exact hmul
          have hle_sum : F.le (F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)))
              (F.mul (rfPow F (rfInt F 10) 6) (F.add (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))
                (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)))) := by
            apply mul_le_mul_of_nonneg_left F (rfPow_nonneg F h10.1 6)
            have := F.add_le_add_left F.zero _ (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)) hY_nn
            rw [add_zero] at this; exact this
          have h50_ge := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 (F.le_trans _ _ _ hX_ge hle_sum)
          rw [← F.mul_assoc, F.mul_comm (rfInt F 50) (rfPow F (rfInt F 10) 6), F.mul_assoc, ← rfInt_mul] at h50_ge
          have hL : F.mul (rfPow F (rfInt F 10) 6) (rfInt F 4) = rfInt F 4000000 := by
            simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
          rw [hL]
          have hlt : rfLt F (rfInt F 4000000) (rfInt F 5054400) := by
            apply lt_of_sub_pos F
            have : rfInt F 5054400 = F.add (rfInt F 4000000) (rfInt F 1054400) := rfInt_add F 4000000 1054400
            rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 1054400 (by omega)
          exact lt_of_lt_of_le F hlt h50_ge
        | inr hge7 =>
          -- 7 ≤ 10u ≤ 10 => 10^6 X4 ≥ 7^5 * 10 = 168070; 50*168070 = 8403500 > 4000000
          apply mul_lt_cancel_pos_left F (rfPow_pos F h10 6)
          have hsub2 : F.le (rfInt F 10) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
            rw [mul_sub, ← rfInt_mul]; apply le_of_sub_nonneg F
            have h20 : rfInt F (10 * 2) = rfInt F 20 := rfl
            have h20' : rfInt F 20 = F.add (rfInt F 10) (rfInt F 10) := rfInt_add F 10 10
            rw [h20, sub_sub_eq_of_add F h20']
            have h10u : F.le (F.mul (rfInt F 10) u) (rfInt F 10) := by
              have := mul_le_mul_of_nonneg_left F h10.1 hu1; rw [mul_one] at this; exact this
            exact sub_nonneg_of_le F h10u
          have hX_scale : F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)) =
              F.mul (rfPow F (F.mul (rfInt F 10) u) 5) (F.mul (rfInt F 10) (rfSub F (rfInt F 2) u)) := by
            change F.mul (F.mul (rfPow F (rfInt F 10) 5) (rfInt F 10)) _ = _
            rw [← hpow_mul]; simp only [F.mul_assoc]
            congr 1; exact mul_swap2 F (rfInt F 10) (rfPow F u 5) _
          have hX_ge : F.le (rfInt F 168070) (F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))) := by
            rw [hX_scale]
            have h5 := rfPow_le_pow F (rfInt_pos F 7 (by omega)).1 hge7 5
            have hmul := F.le_trans _ _ _
              (mul_le_mul_of_nonneg_right F h10.1 h5)
              (mul_le_mul_of_nonneg_left F (rfPow_nonneg F (F.le_trans _ _ _ (rfInt_pos F 7 (by omega)).1 hge7) 5) hsub2)
            have hc : F.mul (rfPow F (rfInt F 7) 5) (rfInt F 10) = rfInt F 168070 := by
              simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
            rw [hc] at hmul; exact hmul
          have hle_sum : F.le (F.mul (rfPow F (rfInt F 10) 6) (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)))
              (F.mul (rfPow F (rfInt F 10) 6) (F.add (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u))
                (F.mul (rfPow F (rfSub F F.one u) 4) (rfPow F (rfSub F (rfInt F 2) u) 2)))) := by
            apply mul_le_mul_of_nonneg_left F (rfPow_nonneg F h10.1 6)
            have := F.add_le_add_left F.zero _ (F.mul (rfPow F u 5) (rfSub F (rfInt F 2) u)) hY_nn
            rw [add_zero] at this; exact this
          have h50_ge := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 (F.le_trans _ _ _ hX_ge hle_sum)
          rw [← F.mul_assoc, F.mul_comm (rfInt F 50) (rfPow F (rfInt F 10) 6), F.mul_assoc, ← rfInt_mul] at h50_ge
          have hL : F.mul (rfPow F (rfInt F 10) 6) (rfInt F 4) = rfInt F 4000000 := by
            simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
          rw [hL]
          have hlt : rfLt F (rfInt F 4000000) (rfInt F 8403500) := by
            apply lt_of_sub_pos F
            have : rfInt F 8403500 = F.add (rfInt F 4000000) (rfInt F 4403500) := rfInt_add F 4000000 4403500
            rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 4403500 (by omega)
          exact lt_of_lt_of_le F hlt h50_ge
  cases i <;> cases j <;> cases k
  · -- (false, false, false): 16 * C000(t) - 1 = (2t - 1)^2 * Bern2([15, 10, 15]) >= 0
    apply h16_gt
    apply le_of_sub_nonneg F
    have hC0 : cornerC F false false false t = F.add (rfPow F t 5) (rfPow F (rfSub F F.one t) 5) := by
      unfold cornerC P8
      simp only [Bool.false_eq_true, ↓reduceIte, bundleF_zero_eq, bundleG_zero_eq, sub_one_sub]
      simp only [rfPow, F.one_mul, F.mul_assoc]
    rw [hC0]
    have htrim :
        p1Trim (p1Sub (p1Scale 16 (p1Add (p1Pow [0, 1] 5) (p1Pow [1, -1] 5))) [1]) =
        p1Trim (p1Mul (p1Pow [-1, 2] 2) (bern1Poly 2 [15, 10, 15])) := rfl
    have hev := eval1_eq_of_trim F t _ _ htrim
    rw [eval1_sub, eval1_scale, eval1_add, eval1_pow, eval1_pow, eval1_mul, eval1_pow] at hev
    have ht1' : eval1 F t [0, 1] = t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
    have homt : eval1 F t [1, -1] = rfSub F F.one t := eval1_one_sub F t
    have hone : eval1 F t [1] = F.one := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero]
    rw [ht1', homt, hone] at hev
    rw [hev]
    apply F.mul_nonneg
    · change F.le F.zero (F.mul (F.mul F.one _) _); rw [F.one_mul]; exact sq_nonneg F _
    · exact eval1_bern1Poly_nonneg F t ht0 ht1 2 [15, 10, 15] (by decide)
  · -- (false, false, true): C001(t) = C100(1 - t)
    have hsym : cornerC F false false true t = cornerC F true false false (rfSub F F.one t) := by
      unfold cornerC P8
      simp only [Bool.false_eq_true, ↓reduceIte, bundleF_zero_eq, bundleG_zero_eq, sub_one_sub]
      rw [F.add_comm]
      congr 1
      · rw [F.mul_comm (rfSub F F.one t),
            F.mul_comm (F.mul (rfSub F F.one t) (rfSub F F.one t))]
      · simp only [F.mul_assoc]
        congr 1
        rw [← F.mul_assoc t t, ← F.mul_assoc (F.mul t t) t,
            F.mul_comm (F.mul (F.mul t t) t), F.mul_assoc t t t]
    rw [hsym]
    exact hC100 (rfSub F F.one t) (sub_nonneg_of_le F ht1)
      (by apply le_of_sub_nonneg F; rw [sub_one_sub]; exact ht0)
  · -- (false, true, false): C010(t) = C100(t)
    have hsym : cornerC F false true false t = cornerC F true false false t := by
      unfold cornerC P8
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [F.mul_comm (bundleF F t F.zero), F.mul_comm (bundleG F t F.zero)]
    rw [hsym]
    exact hC100 t ht0 ht1
  · -- (false, true, true): C011(t) = C101(t), 1024*C101(t) - 27 = (2t-1)^2 * Bern4([229,808,1046,808,229]) >= 0
    have hsym : cornerC F false true true t = cornerC F true false true t := by
      unfold cornerC P8
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [F.mul_comm (bundleF F t F.zero), F.mul_comm (bundleG F t F.zero)]
    rw [hsym]
    have h16 : F.mul (rfInt F 16) (cornerC F true false true t) =
        eval1 F t (p1Add
          (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) [0, 0, 1]) (p1Mul [1, 1] [1, 1]))
          (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) [1, -1]) (p1Mul (p1Mul [1, -1] [1, -1]) [1, 1])))) := by
      unfold cornerC P8
      simp only [↓reduceIte, Bool.false_eq_true, bundleF_zero_eq, bundleG_zero_eq]
      have h16_44 : rfInt F 16 = F.mul (rfInt F 4) (rfInt F 4) := rfInt_mul F 4 4
      rw [h16_44, F.left_distrib]
      have hA : F.mul (F.mul (rfInt F 4) (rfInt F 4))
            (F.mul (F.mul (bundleF F t (rfDiv F (F.mul t t) (rfInt F 4))) (F.mul t t))
              (bundleG F (rfSub F F.one t) (rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4)))) =
          F.mul (F.mul (F.mul (F.mul t t) (rfSub F (rfInt F 2) t)) (F.mul t t))
                (F.mul (F.add F.one t) (F.add F.one t)) := by
        have hr : ∀ a b x y z : R, F.mul (F.mul a b) (F.mul (F.mul x y) z) =
            F.mul (F.mul (F.mul a x) y) (F.mul b z) := fun a b x y z => by
          simp only [F.mul_assoc]; congr 1
          rw [F.mul_comm b, F.mul_assoc x, F.mul_comm b, F.mul_assoc y]
        rw [hr, bundleF_max_eq, bundleG_max_eq, sub_two_one_sub]
      have hB : F.mul (F.mul (rfInt F 4) (rfInt F 4))
            (F.mul (rfSub F F.one t) (F.mul (F.mul (bundleG F t (rfDiv F (F.mul t t) (rfInt F 4))) (rfSub F F.one t))
              (bundleF F (rfSub F F.one t) (rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4))))) =
          F.mul (rfSub F F.one t) (F.mul (F.mul (F.mul (rfSub F (rfInt F 2) t) (rfSub F (rfInt F 2) t)) (rfSub F F.one t))
            (F.mul (F.mul (rfSub F F.one t) (rfSub F F.one t)) (F.add F.one t))) := by
        rw [← F.mul_assoc (F.mul (rfInt F 4) (rfInt F 4)), F.mul_comm (F.mul (rfInt F 4) (rfInt F 4)) (rfSub F F.one t), F.mul_assoc]
        congr 1
        have hr : ∀ a b x y z : R, F.mul (F.mul a b) (F.mul (F.mul x y) z) =
            F.mul (F.mul (F.mul a x) y) (F.mul b z) := fun a b x y z => by
          simp only [F.mul_assoc]; congr 1
          rw [F.mul_comm b, F.mul_assoc x, F.mul_comm b, F.mul_assoc y]
        rw [hr, bundleG_max_eq, bundleF_max_eq, sub_two_one_sub]
      rw [hA, hB]
      simp only [eval1_add, eval1_mul]
      have ht2 : eval1 F t [0, 0, 1] = F.mul t t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
      have h2mt : eval1 F t [2, -1] = rfSub F (rfInt F 2) t := eval1_two_sub F t
      have h1pt : eval1 F t [1, 1] = F.add F.one t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
      have h1mt : eval1 F t [1, -1] = rfSub F F.one t := eval1_one_sub F t
      rw [ht2, h2mt, h1pt, h1mt]
    have hge27 : F.le (rfInt F 27) (F.mul (rfInt F 1024) (cornerC F true false true t)) := by
      have h1024 : rfInt F 1024 = F.mul (rfInt F 64) (rfInt F 16) := rfInt_mul F 64 16
      rw [h1024, F.mul_assoc, h16]
      apply le_of_sub_nonneg F
      have htrim :
          p1Trim (p1Sub (p1Scale 64 (p1Add
            (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) [0, 0, 1]) (p1Mul [1, 1] [1, 1]))
            (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) [1, -1]) (p1Mul (p1Mul [1, -1] [1, -1]) [1, 1]))))) [27]) =
          p1Trim (p1Mul (p1Pow [-1, 2] 2) (bern1Poly 4 [229, 808, 1046, 808, 229])) := rfl
      have hev := eval1_eq_of_trim F t _ _ htrim
      rw [eval1_sub, eval1_scale, eval1_mul, eval1_pow] at hev
      have h27 : eval1 F t [27] = rfInt F 27 := by simp [eval1, mul_zero, add_zero]
      rw [h27] at hev
      rw [hev]
      apply F.mul_nonneg
      · change F.le F.zero (F.mul (F.mul F.one _) _); rw [F.one_mul]; exact sq_nonneg F _
      · exact eval1_bern1Poly_nonneg F t ht0 ht1 4 [229, 808, 1046, 808, 229] (by decide)
    -- 50 * 27 = 1350 > 1024
    apply mul_lt_cancel_pos_left F (rfInt_pos F 1024 (by omega))
    rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 1024) (rfInt F 50), F.mul_assoc]
    have h50 := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 hge27
    rw [← rfInt_mul] at h50
    have hlt : rfLt F (rfInt F 1024) (rfInt F 1350) := by
      apply lt_of_sub_pos F
      have : rfInt F 1350 = F.add (rfInt F 1024) (rfInt F 326) := rfInt_add F 1024 326
      rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 326 (by omega)
    exact lt_of_lt_of_le F hlt h50
  · -- (true, false, false): C100(t)
    exact hC100 t ht0 ht1
  · -- (true, false, true): C101(t), identical to C011(t)
    have h16 : F.mul (rfInt F 16) (cornerC F true false true t) =
        eval1 F t (p1Add
          (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) [0, 0, 1]) (p1Mul [1, 1] [1, 1]))
          (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) [1, -1]) (p1Mul (p1Mul [1, -1] [1, -1]) [1, 1])))) := by
      unfold cornerC P8
      simp only [↓reduceIte, Bool.false_eq_true, bundleF_zero_eq, bundleG_zero_eq]
      have h16_44 : rfInt F 16 = F.mul (rfInt F 4) (rfInt F 4) := rfInt_mul F 4 4
      rw [h16_44, F.left_distrib]
      have hA : F.mul (F.mul (rfInt F 4) (rfInt F 4))
            (F.mul (F.mul (bundleF F t (rfDiv F (F.mul t t) (rfInt F 4))) (F.mul t t))
              (bundleG F (rfSub F F.one t) (rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4)))) =
          F.mul (F.mul (F.mul (F.mul t t) (rfSub F (rfInt F 2) t)) (F.mul t t))
                (F.mul (F.add F.one t) (F.add F.one t)) := by
        have hr : ∀ a b x y z : R, F.mul (F.mul a b) (F.mul (F.mul x y) z) =
            F.mul (F.mul (F.mul a x) y) (F.mul b z) := fun a b x y z => by
          simp only [F.mul_assoc]; congr 1
          rw [F.mul_comm b, F.mul_assoc x, F.mul_comm b, F.mul_assoc y]
        rw [hr, bundleF_max_eq, bundleG_max_eq, sub_two_one_sub]
      have hB : F.mul (F.mul (rfInt F 4) (rfInt F 4))
            (F.mul (rfSub F F.one t) (F.mul (F.mul (bundleG F t (rfDiv F (F.mul t t) (rfInt F 4))) (rfSub F F.one t))
              (bundleF F (rfSub F F.one t) (rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4))))) =
          F.mul (rfSub F F.one t) (F.mul (F.mul (F.mul (rfSub F (rfInt F 2) t) (rfSub F (rfInt F 2) t)) (rfSub F F.one t))
            (F.mul (F.mul (rfSub F F.one t) (rfSub F F.one t)) (F.add F.one t))) := by
        rw [← F.mul_assoc (F.mul (rfInt F 4) (rfInt F 4)), F.mul_comm (F.mul (rfInt F 4) (rfInt F 4)) (rfSub F F.one t), F.mul_assoc]
        congr 1
        have hr : ∀ a b x y z : R, F.mul (F.mul a b) (F.mul (F.mul x y) z) =
            F.mul (F.mul (F.mul a x) y) (F.mul b z) := fun a b x y z => by
          simp only [F.mul_assoc]; congr 1
          rw [F.mul_comm b, F.mul_assoc x, F.mul_comm b, F.mul_assoc y]
        rw [hr, bundleG_max_eq, bundleF_max_eq, sub_two_one_sub]
      rw [hA, hB]
      simp only [eval1_add, eval1_mul]
      have ht2 : eval1 F t [0, 0, 1] = F.mul t t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
      have h2mt : eval1 F t [2, -1] = rfSub F (rfInt F 2) t := eval1_two_sub F t
      have h1pt : eval1 F t [1, 1] = F.add F.one t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
      have h1mt : eval1 F t [1, -1] = rfSub F F.one t := eval1_one_sub F t
      rw [ht2, h2mt, h1pt, h1mt]
    have hge27 : F.le (rfInt F 27) (F.mul (rfInt F 1024) (cornerC F true false true t)) := by
      have h1024 : rfInt F 1024 = F.mul (rfInt F 64) (rfInt F 16) := rfInt_mul F 64 16
      rw [h1024, F.mul_assoc, h16]
      apply le_of_sub_nonneg F
      have htrim :
          p1Trim (p1Sub (p1Scale 64 (p1Add
            (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) [0, 0, 1]) (p1Mul [1, 1] [1, 1]))
            (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) [1, -1]) (p1Mul (p1Mul [1, -1] [1, -1]) [1, 1]))))) [27]) =
          p1Trim (p1Mul (p1Pow [-1, 2] 2) (bern1Poly 4 [229, 808, 1046, 808, 229])) := rfl
      have hev := eval1_eq_of_trim F t _ _ htrim
      rw [eval1_sub, eval1_scale, eval1_mul, eval1_pow] at hev
      have h27 : eval1 F t [27] = rfInt F 27 := by simp [eval1, mul_zero, add_zero]
      rw [h27] at hev
      rw [hev]
      apply F.mul_nonneg
      · change F.le F.zero (F.mul (F.mul F.one _) _); rw [F.one_mul]; exact sq_nonneg F _
      · exact eval1_bern1Poly_nonneg F t ht0 ht1 4 [229, 808, 1046, 808, 229] (by decide)
    apply mul_lt_cancel_pos_left F (rfInt_pos F 1024 (by omega))
    rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 1024) (rfInt F 50), F.mul_assoc]
    have h50 := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 hge27
    rw [← rfInt_mul] at h50
    have hlt : rfLt F (rfInt F 1024) (rfInt F 1350) := by
      apply lt_of_sub_pos F
      have : rfInt F 1350 = F.add (rfInt F 1024) (rfInt F 326) := rfInt_add F 1024 326
      rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 326 (by omega)
    exact lt_of_lt_of_le F hlt h50
  · -- (true, true, false): 11664 * C110(t) - 256 = (3t - 2)^2 * Bern4([2852,5384,5169,2543,473]) >= 0
    have h16 : F.mul (rfInt F 16) (cornerC F true true false t) =
        eval1 F t (p1Add
          (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) (p1Mul [0, 0, 1] [2, -1])) [0, 1])
          (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) (p1Mul [2, -1] [2, -1])) (p1Mul [1, -1] [1, -1])))) := by
      unfold cornerC P8
      simp only [↓reduceIte, Bool.false_eq_true, bundleF_zero_eq, bundleG_zero_eq, sub_one_sub]
      have h16_44 : rfInt F 16 = F.mul (rfInt F 4) (rfInt F 4) := rfInt_mul F 4 4
      rw [h16_44, F.left_distrib]
      have hA : F.mul (F.mul (rfInt F 4) (rfInt F 4))
            (F.mul (F.mul (bundleF F t (rfDiv F (F.mul t t) (rfInt F 4)))
                          (bundleF F t (rfDiv F (F.mul t t) (rfInt F 4)))) t) =
          F.mul (F.mul (F.mul (F.mul t t) (rfSub F (rfInt F 2) t))
                       (F.mul (F.mul t t) (rfSub F (rfInt F 2) t))) t := by
        have hr : ∀ a b x y z : R, F.mul (F.mul a b) (F.mul (F.mul x y) z) =
            F.mul (F.mul (F.mul a x) (F.mul b y)) z := fun a b x y z => by
          rw [← F.mul_assoc (F.mul a b) (F.mul x y) z, mul_interchange F a b x y]
        rw [hr, bundleF_max_eq]
      have hB : F.mul (F.mul (rfInt F 4) (rfInt F 4))
            (F.mul (rfSub F F.one t)
              (F.mul (F.mul (bundleG F t (rfDiv F (F.mul t t) (rfInt F 4)))
                            (bundleG F t (rfDiv F (F.mul t t) (rfInt F 4))))
                     (F.mul (rfSub F F.one t) (rfSub F F.one t)))) =
          F.mul (rfSub F F.one t)
            (F.mul (F.mul (F.mul (rfSub F (rfInt F 2) t) (rfSub F (rfInt F 2) t))
                          (F.mul (rfSub F (rfInt F 2) t) (rfSub F (rfInt F 2) t)))
                   (F.mul (rfSub F F.one t) (rfSub F F.one t))) := by
        rw [← F.mul_assoc (F.mul (rfInt F 4) (rfInt F 4)), F.mul_comm (F.mul (rfInt F 4) (rfInt F 4)) (rfSub F F.one t), F.mul_assoc]
        congr 1
        have hr : ∀ a b x y z : R, F.mul (F.mul a b) (F.mul (F.mul x y) z) =
            F.mul (F.mul (F.mul a x) (F.mul b y)) z := fun a b x y z => by
          rw [← F.mul_assoc (F.mul a b) (F.mul x y) z, mul_interchange F a b x y]
        rw [hr, bundleG_max_eq]
      rw [hA, hB]
      simp only [eval1_add, eval1_mul]
      have ht1' : eval1 F t [0, 1] = t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
      have ht2 : eval1 F t [0, 0, 1] = F.mul t t := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
      have h2mt : eval1 F t [2, -1] = rfSub F (rfInt F 2) t := eval1_two_sub F t
      have h1mt : eval1 F t [1, -1] = rfSub F F.one t := eval1_one_sub F t
      rw [ht1', ht2, h2mt, h1mt]
    have hge256 : F.le (rfInt F 256) (F.mul (rfInt F 11664) (cornerC F true true false t)) := by
      have h11664 : rfInt F 11664 = F.mul (rfInt F 729) (rfInt F 16) := rfInt_mul F 729 16
      rw [h11664, F.mul_assoc, h16]
      apply le_of_sub_nonneg F
      have htrim :
          p1Trim (p1Sub (p1Scale 729 (p1Add
            (p1Mul (p1Mul (p1Mul [0, 0, 1] [2, -1]) (p1Mul [0, 0, 1] [2, -1])) [0, 1])
            (p1Mul [1, -1] (p1Mul (p1Mul (p1Mul [2, -1] [2, -1]) (p1Mul [2, -1] [2, -1])) (p1Mul [1, -1] [1, -1]))))) [256]) =
          p1Trim (p1Mul (p1Pow [-2, 3] 2) (bern1Poly 4 [2852, 5384, 5169, 2543, 473])) := rfl
      have hev := eval1_eq_of_trim F t _ _ htrim
      rw [eval1_sub, eval1_scale, eval1_mul, eval1_pow] at hev
      have h256 : eval1 F t [256] = rfInt F 256 := by simp [eval1, mul_zero, add_zero]
      rw [h256] at hev
      rw [hev]
      apply F.mul_nonneg
      · change F.le F.zero (F.mul (F.mul F.one _) _); rw [F.one_mul]; exact sq_nonneg F _
      · exact eval1_bern1Poly_nonneg F t ht0 ht1 4 [2852, 5384, 5169, 2543, 473] (by decide)
    -- 50 * 256 = 12800 > 11664
    apply mul_lt_cancel_pos_left F (rfInt_pos F 11664 (by omega))
    rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 11664) (rfInt F 50), F.mul_assoc]
    have h50 := mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 hge256
    rw [← rfInt_mul] at h50
    have hlt : rfLt F (rfInt F 11664) (rfInt F 12800) := by
      apply lt_of_sub_pos F
      have : rfInt F 12800 = F.add (rfInt F 11664) (rfInt F 1136) := rfInt_add F 11664 1136
      rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 1136 (by omega)
    exact lt_of_lt_of_le F hlt h50
  · exact False.elim (hnot ⟨rfl, rfl, rfl⟩)

/-- 2D Bernstein polynomial in `(t, s)` with `s = 100*b - 59` for `R_int(t, b)`. -/
private def bern2Term (k m : Nat) (c : Int) : List (List Int) :=
  let bpoly := p1Scale c (p1Mul (p1Pow [-59, 100] m) (p1Pow [60, -100] (2 - m)))
  p2Scale bpoly (p2Mul (p2Pow [[], [1]] k) (p2Pow [[1], [-1]] (5 - k)))

private def bern2Matrix : List (Nat × Nat × Int) :=
  [(0, 0, 146667292), (0, 1, 292096160), (0, 2, 145459200),
   (1, 0, 601121594), (1, 1, 1198369720), (1, 2, 597398400),
   (2, 0, 935968753), (2, 1, 1869755640), (2, 2, 934060800),
   (3, 0, 803727007), (3, 1, 1609786560), (3, 2, 806291200),
   (4, 0, 355586871), (4, 1, 713631480), (4, 2, 358135600),
   (5, 0, 60814315),  (5, 1, 122207000), (5, 2, 61406000)]

private def R2Poly : List (List Int) :=
  bern2Matrix.foldl (fun acc ⟨k, m, c⟩ => p2Add acc (bern2Term k m c)) []

private def S2Poly : List (List Int) :=
  [[0, -54880000, -7850000, 13790000, -3920000],
   [54880000, 1980000],
   [5870000, 34090000],
   [-47880000, -11760000],
   [15680000]]

private def q8Poly2Diff : List (List Int) :=
  -- 3430000 * (64 * q8(t) - 64 * q8(b)) = 219520000 * (q8(t) - q8(b))
  p2Scale [3430000] (p2Add [[16], [-64], [88], [-24], [-59], [82], [-43], [8]] [p1Neg q8Poly64])

private theorem q8_diff_poly2_trim :
    p2Trim q8Poly2Diff =
    p2Trim (p2Add (p2Mul (p2Pow [[0, -1], [1]] 2) R2Poly) (p2Scale gPoly S2Poly)) := rfl

private theorem eval2_R2Poly_pos (t b : R) (ht0 : F.le F.zero t) (ht1 : F.le t F.one)
    (hb_lo : rfLt F (rfDiv F (rfInt F 59) (rfInt F 100)) b)
    (hb_hi : rfLt F b (rfDiv F (rfInt F 3) (rfInt F 5))) :
    rfLt F F.zero (eval2 F t b R2Poly) := by
  have h100 := rfInt_pos F 100 (by omega)
  have h5 := rfInt_pos F 5 (by omega)
  let s := rfSub F (F.mul (rfInt F 100) b) (rfInt F 59)
  have hs_pos : rfLt F F.zero s := by
    apply sub_pos_of_lt F
    have := mul_lt_mul_of_pos_left F h100 hb_lo
    rw [div_mul_cancel F (Ne.symm h100.2)] at this
    exact this
  have hs_lt1 : rfLt F s F.one := by
    apply lt_of_sub_pos F
    have h60 : rfSub F F.one s = rfSub F (rfInt F 60) (F.mul (rfInt F 100) b) := by
      unfold s rfSub
      rw [neg_add, neg_neg, F.add_comm (F.neg (F.mul (rfInt F 100) b)), ← F.add_assoc]
      have h159 : F.add F.one (rfInt F 59) = rfInt F 60 := by
        rw [F.add_comm]; rfl
      rw [h159]
    rw [h60]
    apply sub_pos_of_lt F
    have := mul_lt_mul_of_pos_left F h100 hb_hi
    have h100_hi : F.mul (rfInt F 100) (rfDiv F (rfInt F 3) (rfInt F 5)) = rfInt F 60 := by
      have h100_5 : rfInt F 100 = F.mul (rfInt F 20) (rfInt F 5) := rfInt_mul F 20 5
      rw [h100_5, F.mul_assoc, div_mul_cancel F (Ne.symm h5.2), ← rfInt_mul]; rfl
    rw [h100_hi] at this
    exact this
  have hs_ev : eval1 F b [-59, 100] = s := by
    simp only [eval1, mul_zero, add_zero, rfInt_neg]
    unfold s rfSub; rw [F.add_comm, F.mul_comm]
  have homs_ev : eval1 F b [60, -100] = rfSub F F.one s := by
    simp only [eval1, mul_zero, add_zero, rfInt_neg, mul_neg]
    unfold s rfSub
    rw [neg_add, neg_neg, F.add_comm (F.neg (F.mul (rfInt F 100) b)), ← F.add_assoc]
    have h159 : F.add F.one (rfInt F 59) = rfInt F 60 := by rw [F.add_comm]; rfl
    rw [h159, F.mul_comm]
  have ht_ev : eval2 F t b [[], [1]] = t := by
    simp [eval2, eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
  have homt_ev : eval2 F t b [[1], [-1]] = rfSub F F.one t := eval2_one_sub_t F t b
  -- Every term of bern2Term k m c is >= 0, and if t = 0 then (0, 0) > 0, else if t = 1 then (5, 0) > 0, else (0, 0) + (5, 0) > 0!
  have hterm_nn : ∀ k m (c : Int), 0 < c → F.le F.zero (eval2 F t b (bern2Term k m c)) := by
    intro k m c hc
    unfold bern2Term
    rw [eval2_scale, eval1_scale, eval1_mul, eval1_pow, eval1_pow, eval2_mul, eval2_pow, eval2_pow,
        hs_ev, homs_ev, ht_ev, homt_ev]
    exact F.mul_nonneg _ _
      (F.mul_nonneg _ _ (rfInt_pos F c hc).1
        (F.mul_nonneg _ _ (rfPow_nonneg F hs_pos.1 m) (rfPow_nonneg F (sub_nonneg_of_le F hs_lt1.1) (2 - m))))
      (F.mul_nonneg _ _ (rfPow_nonneg F ht0 k) (rfPow_nonneg F (sub_nonneg_of_le F ht1) (5 - k)))
  have hterm_pos_if : ∀ k m (c : Int), 0 < c →
      (k = 0 ∨ rfLt F F.zero t) → (5 - k = 0 ∨ rfLt F t F.one) →
      rfLt F F.zero (eval2 F t b (bern2Term k m c)) := by
    intro k m c hc hk1 hk2
    unfold bern2Term
    rw [eval2_scale, eval1_scale, eval1_mul, eval1_pow, eval1_pow, eval2_mul, eval2_pow, eval2_pow,
        hs_ev, homs_ev, ht_ev, homt_ev]
    apply mul_pos F
    · exact mul_pos F (rfInt_pos F c hc)
        (mul_pos F (rfPow_pos F hs_pos m) (rfPow_pos F (sub_pos_of_lt F hs_lt1) (2 - m)))
    · apply mul_pos F
      · cases hk1 with
        | inl h => subst h; exact zero_lt_one F
        | inr h => exact rfPow_pos F h k
      · cases hk2 with
        | inl h => rw [h]; exact zero_lt_one F
        | inr h => exact rfPow_pos F (sub_pos_of_lt F h) (5 - k)
  -- Fast linear foldl lemmas over bern2Matrix (zero simp explosion!)
  have hfold_nn : ∀ (l : List (Nat × Nat × Int)) (acc : List (List Int)),
      F.le F.zero (eval2 F t b acc) →
      l.all (fun x => decide (0 < x.2.2)) = true →
      F.le F.zero (eval2 F t b (l.foldl (fun a x => p2Add a (bern2Term x.1 x.2.1 x.2.2)) acc)) := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hl
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [List.foldl_cons]
      apply ih
      · rw [eval2_add]
        exact add_nonneg F hacc (hterm_nn x.1 x.2.1 x.2.2 hl.1)
      · exact hl.2
  have hfold_pos : ∀ (l : List (Nat × Nat × Int)) (acc : List (List Int)),
      rfLt F F.zero (eval2 F t b acc) →
      l.all (fun x => decide (0 < x.2.2)) = true →
      rfLt F F.zero (eval2 F t b (l.foldl (fun a x => p2Add a (bern2Term x.1 x.2.1 x.2.2)) acc)) := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hl
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [List.foldl_cons]
      apply ih
      · rw [eval2_add]
        exact add_pos_of_pos_of_nonneg F hacc (hterm_nn x.1 x.2.1 x.2.2 hl.1)
      · exact hl.2
  unfold R2Poly
  by_cases ht_lt1 : rfLt F t F.one
  · have hsplit : bern2Matrix = (0, 0, 146667292) :: bern2Matrix.tail := rfl
    rw [hsplit, List.foldl_cons]
    apply hfold_pos bern2Matrix.tail _ _ rfl
    rw [eval2_add]
    have hz0 : eval2 F t b [] = F.zero := rfl
    rw [hz0, F.zero_add]
    exact hterm_pos_if 0 0 146667292 (by omega) (Or.inl rfl) (Or.inr ht_lt1)
  · have ht_eq1 : t = F.one := by
      by_cases h : t = F.one
      · exact h
      · exact False.elim (ht_lt1 ⟨ht1, h⟩)
    have ht_pos : rfLt F F.zero t := by rw [ht_eq1]; exact zero_lt_one F
    let pref : List (Nat × Nat × Int) := bern2Matrix.take 15
    let suff : List (Nat × Nat × Int) := bern2Matrix.drop 16
    have hsplit : bern2Matrix = pref ++ (5, 0, 60814315) :: suff := rfl
    rw [hsplit, List.foldl_append, List.foldl_cons]
    apply hfold_pos suff _ _ rfl
    rw [eval2_add]
    apply add_pos_of_nonneg_of_pos F
    · exact hfold_nn pref [] (F.le_refl F.zero) rfl
    · exact hterm_pos_if 5 0 60814315 (by omega) (Or.inr ht_pos) (Or.inl rfl)

/-- Global optimality and strict uniqueness of `β` for `C_{111}(t)` on `t ∈ [0, 1]`. -/
private theorem C111_min_beta (t b : R) (ht0 : F.le F.zero t) (ht1 : F.le t F.one)
    (hb_lo : rfLt F (rfDiv F (rfInt F 59) (rfInt F 100)) b)
    (hb_hi : rfLt F b (rfDiv F (rfInt F 3) (rfInt F 5)))
    (hgb : eval1 F b gPoly = F.zero) :
    F.le (cornerC F true true true b) (cornerC F true true true t) ∧
    (cornerC F true true true t = cornerC F true true true b → t = b) := by
  have hev := eval2_eq_of_trim F t b _ _ q8_diff_poly2_trim
  unfold q8Poly2Diff at hev
  rw [eval2_scale, eval2_add, eval2_add, eval2_mul, eval2_pow, eval2_scale, hgb, zero_mul, add_zero] at hev
  have hl1 : eval2 F t b [[16], [-64], [88], [-24], [-59], [82], [-43], [8]] = eval1 F t q8Poly64 := by
    simp [eval2, eval1, q8Poly64, mul_zero, add_zero]
  have hl2 : eval2 F t b [p1Neg q8Poly64] = F.neg (eval1 F b q8Poly64) := by
    simp [eval2, eval1_neg, mul_zero, add_zero]
  have h343 : eval1 F b [3430000] = rfInt F 3430000 := by simp [eval1, mul_zero, add_zero]
  have htmb : eval2 F t b [[0, -1], [1]] = rfSub F t b := eval2_sub F t b
  rw [hl1, hl2, h343, htmb, ← C111_mul64 F t, ← C111_mul64 F b] at hev
  change F.mul (rfInt F 3430000) (rfSub F (F.mul (rfInt F 64) (cornerC F true true true t))
      (F.mul (rfInt F 64) (cornerC F true true true b))) =
      F.mul (rfPow F (rfSub F t b) 2) (eval2 F t b R2Poly) at hev
  rw [← mul_sub, ← F.mul_assoc, ← rfInt_mul] at hev
  change F.mul (rfInt F 219520000) (rfSub F (cornerC F true true true t) (cornerC F true true true b)) =
      F.mul (rfPow F (rfSub F t b) 2) (eval2 F t b R2Poly) at hev
  have hR_pos := eval2_R2Poly_pos F t b ht0 ht1 hb_lo hb_hi
  have hsq_nn : F.le F.zero (rfPow F (rfSub F t b) 2) := by
    change F.le F.zero (F.mul (F.mul F.one _) _); rw [F.one_mul]; exact sq_nonneg F _
  have h219 := rfInt_pos F 219520000 (by omega)
  constructor
  · apply le_of_sub_nonneg F
    apply mul_le_cancel_pos_left F h219
    rw [mul_zero, hev]
    exact F.mul_nonneg _ _ hsq_nn hR_pos.1
  · intro heq
    rw [heq, sub_self, mul_zero] at hev
    rcases eq_zero_of_mul_eq_zero F hev.symm with hsq0 | hR0
    · change F.mul (F.mul F.one (rfSub F t b)) (rfSub F t b) = F.zero at hsq0
      rw [F.one_mul] at hsq0
      rcases eq_zero_of_mul_eq_zero F hsq0 with h | h
      · exact eq_of_sub_eq_zero F h
      · exact eq_of_sub_eq_zero F h
    · exact False.elim (hR_pos.2 hR0.symm)

/-- Strict upper bound `50 * C_{111}(β) < 1` (since `C_{111}(β) ≤ C_{111}(3/5) = 1/50 - 577/156250`). -/
private theorem C111_beta_lt_inv50 (b : R)
    (hb_lo : rfLt F (rfDiv F (rfInt F 59) (rfInt F 100)) b)
    (hb_hi : rfLt F b (rfDiv F (rfInt F 3) (rfInt F 5)))
    (hgb : eval1 F b gPoly = F.zero) :
    rfLt F (F.mul (rfInt F 50) (cornerC F true true true b)) F.one := by
  let t35 := rfDiv F (rfInt F 3) (rfInt F 5)
  have h5 := rfInt_pos F 5 (by omega)
  have ht35_0 : F.le F.zero t35 := (div_pos F (rfInt_pos F 3 (by omega)) h5).1
  have ht35_1 : F.le t35 F.one := by
    apply mul_le_cancel_pos_left F h5
    rw [div_mul_cancel F (Ne.symm h5.2), mul_one]
    have h53 : rfInt F 5 = F.add (rfInt F 3) (rfInt F 2) := rfInt_add F 3 2
    rw [h53]; have := F.add_le_add_left F.zero (rfInt F 2) (rfInt F 3) (rfInt_pos F 2 (by omega)).1
    rw [add_zero] at this; exact this
  have hle := (C111_min_beta F t35 b ht35_0 ht35_1 hb_lo hb_hi hgb).1
  -- Show 50 * C111(3/5) < 1 by multiplying by 64 * 5^7 = 5000000
  have h5_7 : rfPow F (rfInt F 5) 7 = rfInt F 78125 := by simp only [rfPow, F.one_mul, ← rfInt_mul]; rfl
  have h5_0 : rfInt F 5 ≠ F.zero := Ne.symm h5.2
  have hq35 : F.mul (rfPow F (rfInt F 5) 7) (F.mul (rfInt F 64) (cornerC F true true true t35)) =
      rfInt F 81536 := by
    rw [C111_mul64]
    simp only [eval1, q8Poly64, mul_zero, add_zero]
    have hd : ∀ (k : Nat) (x : R),
        F.mul (rfPow F (rfInt F 5) (k + 1)) (F.mul t35 x) =
        F.mul (rfInt F 3) (F.mul (rfPow F (rfInt F 5) k) x) := fun k x => by
      simp only [rfPow]
      rw [F.mul_assoc (rfPow F (rfInt F 5) k) (rfInt F 5), ← F.mul_assoc (rfInt F 5) t35,
          div_mul_cancel F h5_0, ← F.mul_assoc, F.mul_comm (rfPow F (rfInt F 5) k) (rfInt F 3), F.mul_assoc]
    rw [F.left_distrib (rfPow F (rfInt F 5) 7), hd 6]
    rw [F.left_distrib (rfPow F (rfInt F 5) 6), hd 5]
    rw [F.left_distrib (rfPow F (rfInt F 5) 5), hd 4]
    rw [F.left_distrib (rfPow F (rfInt F 5) 4), hd 3]
    rw [F.left_distrib (rfPow F (rfInt F 5) 3), hd 2]
    rw [F.left_distrib (rfPow F (rfInt F 5) 2), hd 1]
    rw [F.left_distrib (rfPow F (rfInt F 5) 1), hd 0]
    simp only [rfPow, F.one_mul, ← rfInt_mul, ← rfInt_add]
    rfl
  have hlt35 : rfLt F (F.mul (rfInt F 50) (cornerC F true true true t35)) F.one := by
    apply mul_lt_cancel_pos_left F (rfInt_pos F 5000000 (by omega))
    rw [mul_one]
    have hfac : rfInt F 5000000 = F.mul (rfPow F (rfInt F 5) 7) (rfInt F 64) := by
      rw [h5_7, ← rfInt_mul]; rfl
    conv =>
      lhs
      rw [hfac, F.mul_assoc (rfPow F (rfInt F 5) 7) (rfInt F 64),
          ← F.mul_assoc (rfInt F 64) (rfInt F 50), F.mul_comm (rfInt F 64) (rfInt F 50),
          F.mul_assoc (rfInt F 50), ← F.mul_assoc (rfPow F (rfInt F 5) 7) (rfInt F 50),
          F.mul_comm (rfPow F (rfInt F 5) 7) (rfInt F 50), F.mul_assoc (rfInt F 50), hq35, ← rfInt_mul]
    change rfLt F (rfInt F 4076800) (rfInt F 5000000)
    apply lt_of_sub_pos F
    have hdiff : rfInt F 5000000 = F.add (rfInt F 4076800) (rfInt F 923200) := rfInt_add F 4076800 923200
    rw [hdiff, F.add_comm, add_sub_cancel]
    exact rfInt_pos F 923200 (by omega)
  exact lt_of_le_of_lt F (mul_le_mul_of_nonneg_left F (rfInt_pos F 50 (by omega)).1 hle) hlt35

/-! ## Section 7: Global Uniqueness on `Ω_8(Z_8)`, Cofactor Inequality, and Main Theorem -/

private theorem pair_prod_le_sq_div4 (r q : R) :
    F.le (F.mul r q) (rfDiv F (F.mul (F.add r q) (F.add r q)) (rfInt F 4)) ∧
    (F.mul r q = rfDiv F (F.mul (F.add r q) (F.add r q)) (rfInt F 4) → r = q) := by
  have h4 := rfInt_pos F 4 (by omega)
  have hid : rfSub F (F.mul (F.add r q) (F.add r q)) (F.mul (rfInt F 4) (F.mul r q)) =
      F.mul (rfSub F r q) (rfSub F r q) := by
    have h4eq : rfInt F 4 = F.add (F.add F.one F.one) (F.add F.one F.one) := by
      simp [rfInt, rfNat, F.zero_add, F.add_assoc]
    unfold rfSub
    simp only [F.left_distrib, right_distrib, mul_neg, neg_mul, F.mul_comm q r]
    rw [h4eq]; simp only [right_distrib, F.one_mul, neg_add]
    -- (r^2 + rq + (rq + q^2)) + (-(rq + rq) + -(rq + rq)) = (r^2 + -(rq)) + (-(rq) + q^2)
    have hcancel : ∀ x y z : R,
        F.add (F.add (F.add x y) (F.add y z)) (F.add (F.add (F.neg y) (F.neg y)) (F.add (F.neg y) (F.neg y))) =
        F.add (F.add x (F.neg y)) (F.add (F.neg y) z) := fun x y z => by
      have h1 : F.add (F.add x y) (F.add y z) = F.add (F.add x z) (F.add y y) := by
        rw [F.add_assoc, ← F.add_assoc y y z, F.add_comm (F.add y y) z, ← F.add_assoc]
      rw [h1, F.add_assoc (F.add x z), ← F.add_assoc (F.add y y) (F.add (F.neg y) (F.neg y))]
      have h0 : F.add (F.add y y) (F.add (F.neg y) (F.neg y)) = F.zero := by
        rw [F.add_assoc, ← F.add_assoc y (F.neg y), F.add_neg_cancel, F.zero_add, F.add_neg_cancel]
      rw [h0, F.zero_add, F.add_assoc, F.add_comm z (F.add (F.neg y) (F.neg y)),
          F.add_assoc (F.neg y) (F.neg y) z, ← F.add_assoc]
    simp only [neg_neg]
    exact hcancel (F.mul r r) (F.mul r q) (F.mul q q)
  constructor
  · apply mul_le_cancel_pos_left F h4
    rw [div_mul_cancel F (Ne.symm h4.2)]
    apply le_of_sub_nonneg F
    rw [hid]
    exact sq_nonneg F _
  · intro heq
    have h1 := congrArg (F.mul (rfInt F 4)) heq
    rw [div_mul_cancel F (Ne.symm h4.2)] at h1
    have hsub0 : rfSub F (F.mul (F.add r q) (F.add r q)) (F.mul (rfInt F 4) (F.mul r q)) = F.zero := by
      rw [← h1, sub_self]
    rw [hid] at hsub0
    rcases eq_zero_of_mul_eq_zero F hsub0 with h | h
    · exact eq_of_sub_eq_zero F h
    · exact eq_of_sub_eq_zero F h

private theorem eq_half_of_add_and_eq {r q s : R} (hadd : F.add r q = s) (heq : r = q) :
    r = rfDiv F s (rfInt F 2) ∧ q = rfDiv F s (rfInt F 2) := by
  have h2 := rfInt_pos F 2 (by omega)
  subst heq
  have h2r : F.mul (rfInt F 2) r = s := by
    have : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
    rw [this, right_distrib, F.one_mul]; exact hadd
  have hr : r = rfDiv F s (rfInt F 2) := by
    rw [← h2r, F.mul_comm (rfInt F 2) r]; unfold rfDiv
    rw [F.mul_assoc, F.mul_inv_cancel _ (Ne.symm h2.2), mul_one]
  exact ⟨hr, hr⟩

/-- Matrix `A_β` at the unique global minimizer `β`. -/
private def matAbeta (b : R) : Fin 8 → Fin 8 → R :=
  let h := rfDiv F b (rfInt F 2)
  let oh := rfDiv F (rfSub F F.one b) (rfInt F 2)
  matFace F h h h h oh oh

private theorem matAbeta_doubly_stochastic (b : R)
    (hb0 : rfLt F F.zero b) (hb1 : rfLt F b F.one) :
    IsDoublyStochastic F 8 (matAbeta F b) ∧ HasSupport F 8 (matAbeta F b) D8 := by
  have h2 := rfInt_pos F 2 (by omega)
  have h20 : rfInt F 2 ≠ F.zero := Ne.symm h2.2
  let h := rfDiv F b (rfInt F 2)
  let oh := rfDiv F (rfSub F F.one b) (rfInt F 2)
  have hh_add : F.add h h = b := by
    have : F.add h h = F.mul (rfInt F 2) h := by
      have h2eq : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
      rw [h2eq, right_distrib, F.one_mul]
    rw [this]; exact div_mul_cancel F h20
  have hoh_add : F.add oh oh = rfSub F F.one b := by
    have : F.add oh oh = F.mul (rfInt F 2) oh := by
      have h2eq : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
      rw [h2eq, right_distrib, F.one_mul]
    rw [this]; exact div_mul_cancel F h20
  have hh_pos : rfLt F F.zero h := div_pos F hb0 h2
  have hoh_pos : rfLt F F.zero oh := div_pos F (sub_pos_of_lt F hb1) h2
  have h1mh_pos : rfLt F F.zero (rfSub F F.one h) := by
    apply sub_pos_of_lt F
    have hlt : rfLt F h b := by
      have := add_lt_add_left F (c := h) hh_pos; rw [add_zero, hh_add] at this; exact this
    exact lt_trans F hlt hb1
  have h1moh_pos : rfLt F F.zero (rfSub F F.one oh) := by
    apply sub_pos_of_lt F
    have hlt : rfLt F oh (rfSub F F.one b) := by
      have := add_lt_add_left F (c := oh) hoh_pos; rw [add_zero, hoh_add] at this; exact this
    have hlt1 : rfLt F (rfSub F F.one b) F.one := by
      apply lt_of_sub_pos F; rw [sub_one_sub]; exact hb0
    exact lt_trans F hlt hlt1
  have h1mb_pos : rfLt F F.zero (rfSub F F.one b) := sub_pos_of_lt F hb1
  have hsupp : HasSupport F 8 (matAbeta F b) D8 := by
    intro i j
    cases hd : D8 i j
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      exact matFace_of_D8_false F h h h h oh oh i j hd
    · refine ⟨fun _ => ?_, (fun h => by cases h)⟩
      match i with
      | ⟨0, _⟩ =>
        match j with
        | ⟨0, _⟩ | ⟨1, _⟩ => exact hh_pos
        | ⟨2, _⟩ | ⟨3, _⟩ => exact hoh_pos
        | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => cases hd
      | ⟨1, _⟩ =>
        match j with
        | ⟨0, _⟩ => exact h1mh_pos
        | ⟨6, _⟩ => exact hh_pos
        | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ => cases hd
      | ⟨2, _⟩ =>
        match j with
        | ⟨1, _⟩ => exact h1mh_pos
        | ⟨6, _⟩ => exact hh_pos
        | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ => cases hd
      | ⟨3, _⟩ =>
        match j with
        | ⟨4, _⟩ | ⟨5, _⟩ => exact hh_pos
        | ⟨6, _⟩ => unfold matAbeta matFace; dsimp only; rw [hh_add]; exact h1mb_pos
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨7, _⟩ => cases hd
      | ⟨4, _⟩ =>
        match j with
        | ⟨2, _⟩ => exact h1moh_pos
        | ⟨7, _⟩ => exact hoh_pos
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => cases hd
      | ⟨5, _⟩ =>
        match j with
        | ⟨3, _⟩ => exact h1moh_pos
        | ⟨7, _⟩ => exact hoh_pos
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => cases hd
      | ⟨6, _⟩ =>
        match j with
        | ⟨4, _⟩ => exact h1mh_pos
        | ⟨7, _⟩ => exact hh_pos
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => cases hd
      | ⟨7, _⟩ =>
        match j with
        | ⟨5, _⟩ => exact h1mh_pos
        | ⟨7, _⟩ => exact hh_pos
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => cases hd
  refine ⟨⟨?_, ?_, ?_⟩, hsupp⟩
  · intro i j
    cases hd : D8 i j
    · rw [(hsupp i j).2 hd]; exact F.le_refl F.zero
    · exact ((hsupp i j).1 hd).1
  · intro i
    rw [sumFin_8]
    match i with
    | ⟨0, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero]
      rw [F.add_assoc, hh_add, hoh_add, F.add_comm b, sub_add_cancel]
    | ⟨1, _⟩ | ⟨2, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero, sub_add_cancel]
    | ⟨3, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero]
      rw [hh_add, F.add_comm b, sub_add_cancel]
    | ⟨4, _⟩ | ⟨5, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero, sub_add_cancel]
  · intro j
    rw [sumFin_8]
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero]
      rw [F.add_comm h, sub_add_cancel]
    | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero]
      rw [F.add_comm oh, sub_add_cancel]
    | ⟨6, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add, add_zero]
      rw [hh_add, F.add_comm b, sub_add_cancel]
    | ⟨7, _⟩ =>
      simp only [matAbeta, matFace, F.zero_add]
      rw [F.add_assoc, hh_add, hoh_add, sub_add_cancel]

private theorem perm_matAbeta (b : R) :
    permanent F 8 (matAbeta F b) = cornerC F true true true b := by
  have h2 := rfInt_pos F 2 (by omega)
  have h20 : rfInt F 2 ≠ F.zero := Ne.symm h2.2
  have h40 : rfInt F 4 ≠ F.zero := Ne.symm (rfInt_pos F 4 (by omega)).2
  let h := rfDiv F b (rfInt F 2)
  let oh := rfDiv F (rfSub F F.one b) (rfInt F 2)
  have hh_add : F.add h h = b := by
    have : F.add h h = F.mul (rfInt F 2) h := by
      have h2eq : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
      rw [h2eq, right_distrib, F.one_mul]
    rw [this]; exact div_mul_cancel F h20
  have hoh_add : F.add oh oh = rfSub F F.one b := by
    have : F.add oh oh = F.mul (rfInt F 2) oh := by
      have h2eq : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
      rw [h2eq, right_distrib, F.one_mul]
    rw [this]; exact div_mul_cancel F h20
  have hsq_div : ∀ x : R, F.mul (rfDiv F x (rfInt F 2)) (rfDiv F x (rfInt F 2)) =
      rfDiv F (F.mul x x) (rfInt F 4) := fun x => by
    have h4 := rfInt_pos F 4 (by omega)
    have hmul : F.mul (rfInt F 4) (F.mul (rfDiv F x (rfInt F 2)) (rfDiv F x (rfInt F 2))) = F.mul x x := by
      have h4_22 : rfInt F 4 = F.mul (rfInt F 2) (rfInt F 2) := rfInt_mul F 2 2
      rw [h4_22]
      have hre : ∀ a b c d : R, F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := fun a b c d => by
        simp only [F.mul_assoc]; congr 1; rw [← F.mul_assoc b c d, F.mul_comm b c, F.mul_assoc c b d]
      rw [hre, div_mul_cancel F h20]
    have hle1 : F.le (F.mul (rfDiv F x (rfInt F 2)) (rfDiv F x (rfInt F 2))) (rfDiv F (F.mul x x) (rfInt F 4)) := by
      apply mul_le_cancel_pos_left F h4
      rw [hmul, div_mul_cancel F h40]; exact F.le_refl _
    have hle2 : F.le (rfDiv F (F.mul x x) (rfInt F 4)) (F.mul (rfDiv F x (rfInt F 2)) (rfDiv F x (rfInt F 2))) := by
      apply mul_le_cancel_pos_left F h4
      rw [hmul, div_mul_cancel F h40]; exact F.le_refl _
    exact F.le_antisymm _ _ hle1 hle2
  unfold matAbeta
  rw [perm_matFace F h h h h oh oh rfl (by rw [hh_add, hoh_add]), hh_add]
  unfold cornerC
  dsimp only [h, oh]
  simp only [↓reduceIte, hsq_div]

/-- Exact cofactor inequality `per(A_β(0|4)) > per(A_β)` via `permPruned` + `Poly1` Bernstein certificate. -/
private theorem cofactor_gt_perm (b : R)
    (hb_lo : rfLt F (rfDiv F (rfInt F 59) (rfInt F 100)) b)
    (hb_hi : rfLt F b (rfDiv F (rfInt F 3) (rfInt F 5)))
    (hgb : eval1 F b gPoly = F.zero) :
    rfLt F (permanent F 8 (matAbeta F b)) (permanent F 7 (minor (matAbeta F b) ⟨0, by omega⟩ ⟨4, by omega⟩)) := by
  have h2 := rfInt_pos F 2 (by omega)
  have h20 : rfInt F 2 ≠ F.zero := Ne.symm h2.2
  have h64 := rfInt_pos F 64 (by omega)
  have h100 := rfInt_pos F 100 (by omega)
  have h5 := rfInt_pos F 5 (by omega)
  have hminor_supp : ∀ i j : Fin 7,
      minor D8 ⟨0, by omega⟩ ⟨4, by omega⟩ i j = false →
      minor (matAbeta F b) ⟨0, by omega⟩ ⟨4, by omega⟩ i j = F.zero := by
    intro i j hd
    unfold minor at hd ⊢
    have h0 := (matAbeta_doubly_stochastic F b
      (lt_trans F (div_pos F (rfInt_pos F 59 (by omega)) h100) hb_lo)
      (lt_trans F hb_hi (by
        apply mul_lt_cancel_pos_left F h5
        rw [div_mul_cancel F (Ne.symm h5.2), mul_one]
        apply lt_of_sub_pos F
        have h53 : rfInt F 5 = F.add (rfInt F 3) (rfInt F 2) := rfInt_add F 3 2
        rw [h53, F.add_comm (rfInt F 3) (rfInt F 2), add_sub_cancel]; exact rfInt_pos F 2 (by omega)))).2
    exact (h0 _ _).2 hd
  have hperm_minor64 :
      F.mul (rfInt F 64) (permanent F 7 (minor (matAbeta F b) ⟨0, by omega⟩ ⟨4, by omega⟩)) =
      eval1 F b [0, 8, -4, -14, 9, 5, -5, 1] := by
    rw [permanent_eq_permPruned F (minor D8 ⟨0, by omega⟩ ⟨4, by omega⟩) _ hminor_supp]
    -- Lazy kernel WHNF reduction of permPruned on minor D8 0 4 gives the UNIQUE matching product!
    have hred_m : ∀ (a0 b0 c0 d0 z0 h0 : R),
        permPruned F 7 (minor D8 ⟨0, by omega⟩ ⟨4, by omega⟩)
          (minor (matFace F a0 b0 c0 d0 z0 h0) ⟨0, by omega⟩ ⟨4, by omega⟩) =
        (F.add F.zero (F.mul (rfSub F F.one a0) (F.add F.zero (F.mul (rfSub F F.one b0)
          (F.add F.zero (F.mul (rfSub F F.one (F.add a0 b0)) (F.add F.zero (F.mul (rfSub F F.one z0)
          (F.add F.zero (F.mul (rfSub F F.one h0) (F.add F.zero (F.mul c0
          (F.add F.zero (F.mul (rfSub F F.one d0) F.one)))))))))))))) := fun _ _ _ _ _ _ => rfl
    unfold matAbeta
    rw [hred_m]
    simp only [F.zero_add, mul_one]
    -- The 7 factors are: (1 - b/2), (1 - b/2), (1 - b), (1 - (1-b)/2) = (1+b)/2, (1+b)/2, b/2, (1 - b/2)
    have h2_1mb2 : F.mul (rfInt F 2) (rfSub F F.one (rfDiv F b (rfInt F 2))) = rfSub F (rfInt F 2) b := by
      rw [mul_sub, mul_one, div_mul_cancel F h20]
    have h2_1pb2 : F.mul (rfInt F 2) (rfSub F F.one (rfDiv F (rfSub F F.one b) (rfInt F 2))) = F.add F.one b := by
      rw [mul_sub, mul_one, div_mul_cancel F h20, sub_two_one_sub]
    have h2_b2 : F.mul (rfInt F 2) (rfDiv F b (rfInt F 2)) = b := div_mul_cancel F h20
    have hbb : F.add (rfDiv F b (rfInt F 2)) (rfDiv F b (rfInt F 2)) = b := by
      have : F.add (rfDiv F b (rfInt F 2)) (rfDiv F b (rfInt F 2)) = F.mul (rfInt F 2) (rfDiv F b (rfInt F 2)) := by
        have h2eq : rfInt F 2 = F.add F.one F.one := by simp [rfInt, rfNat, F.zero_add]
        rw [h2eq, right_distrib, F.one_mul]
      rw [this, h2_b2]
    rw [hbb]
    have h64_26 : rfInt F 64 = F.mul (rfInt F 2) (F.mul (rfInt F 2) (F.mul (rfInt F 2)
        (F.mul (rfInt F 2) (F.mul (rfInt F 2) (rfInt F 2))))) := by
      simp only [← rfInt_mul]; rfl
    rw [h64_26]
    -- Absorb the six factors of 2 into the six half-entries
    have hdist6 : ∀ a1 a2 a3 a4 a5 a6 a7 : R,
        F.mul (F.mul (rfInt F 2) (F.mul (rfInt F 2) (F.mul (rfInt F 2)
          (F.mul (rfInt F 2) (F.mul (rfInt F 2) (rfInt F 2))))))
          (F.mul a1 (F.mul a2 (F.mul a3 (F.mul a4 (F.mul a5 (F.mul a6 a7)))))) =
        F.mul (F.mul (rfInt F 2) a1) (F.mul (F.mul (rfInt F 2) a2)
          (F.mul a3 (F.mul (F.mul (rfInt F 2) a4) (F.mul (F.mul (rfInt F 2) a5)
            (F.mul (F.mul (rfInt F 2) a6) (F.mul (rfInt F 2) a7)))))) := by
      intro a1 a2 a3 a4 a5 a6 a7
      rw [mul_interchange]; congr 1
      rw [mul_interchange]; congr 1
      rw [mul_swap2 F _ a3]; congr 1
      rw [mul_interchange]; congr 1
      rw [mul_interchange]; congr 1
      exact mul_interchange F _ _ _ _
    rw [hdist6, h2_1mb2, h2_1pb2, h2_b2]
    have htrim :
        p1Trim (p1Mul [2, -1] (p1Mul [2, -1] (p1Mul [1, -1] (p1Mul [1, 1] (p1Mul [1, 1] (p1Mul [0, 1] [2, -1])))))) =
        p1Trim [0, 8, -4, -14, 9, 5, -5, 1] := rfl
    have hev := eval1_eq_of_trim F b _ _ htrim
    simp only [eval1_mul] at hev
    have h2mb : eval1 F b [2, -1] = rfSub F (rfInt F 2) b := eval1_two_sub F b
    have h1mb : eval1 F b [1, -1] = rfSub F F.one b := eval1_one_sub F b
    have h1pb : eval1 F b [1, 1] = F.add F.one b := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
    have hb1' : eval1 F b [0, 1] = b := by simp [eval1, rfInt, rfNat, F.zero_add, mul_zero, add_zero, mul_one]
    rw [h2mb, h1mb, h1pb, hb1'] at hev
    exact hev
  -- Now prove 96040000 * (per(minor) - per(A_b)) > 0 using exact Poly1 Bernstein identity!
  apply lt_of_sub_pos F
  apply mul_lt_cancel_pos_left F (rfInt_pos F 96040000 (by omega))
  rw [mul_zero, mul_sub]
  have h960 : rfInt F 96040000 = F.mul (rfInt F 1500625) (rfInt F 64) := rfInt_mul F 1500625 64
  rw [h960, F.mul_assoc, F.mul_assoc, hperm_minor64, perm_matAbeta, C111_mul64, ← mul_sub]
  have htrim :
      p1Trim (p1Scale 1500625 (p1Sub [0, 8, -4, -14, 9, 5, -5, 1] q8Poly64)) =
      p1Trim (p1Add
        (p1Mul gPoly [6717500, -2861250, -3981250, 5359375, -1500625])
        (p1Add
          (p1Add (p1Scale 1043508 (p1Pow [60, -100] 2))
                 (p1Scale 1865540 (p1Mul [-59, 100] [60, -100])))
          (p1Scale 818800 (p1Pow [-59, 100] 2)))) := rfl
  have hev := eval1_eq_of_trim F b _ _ htrim
  rw [eval1_scale, eval1_sub, eval1_add, eval1_mul, hgb, zero_mul, F.zero_add,
      eval1_add, eval1_add, eval1_scale, eval1_pow, eval1_scale, eval1_mul, eval1_scale, eval1_pow] at hev
  rw [hev]
  let s := rfSub F (F.mul (rfInt F 100) b) (rfInt F 59)
  have hs_pos : rfLt F F.zero s := by
    apply sub_pos_of_lt F
    have := mul_lt_mul_of_pos_left F h100 hb_lo
    rw [div_mul_cancel F (Ne.symm h100.2)] at this; exact this
  have hs_lt1 : rfLt F s F.one := by
    apply lt_of_sub_pos F
    have h60 : rfSub F F.one s = rfSub F (rfInt F 60) (F.mul (rfInt F 100) b) := by
      unfold s rfSub
      rw [neg_add, neg_neg, F.add_comm (F.neg (F.mul (rfInt F 100) b)), ← F.add_assoc]
      have h159 : F.add F.one (rfInt F 59) = rfInt F 60 := by rw [F.add_comm]; rfl
      rw [h159]
    rw [h60]
    apply sub_pos_of_lt F
    have := mul_lt_mul_of_pos_left F h100 hb_hi
    have h100_hi : F.mul (rfInt F 100) (rfDiv F (rfInt F 3) (rfInt F 5)) = rfInt F 60 := by
      have h100_5 : rfInt F 100 = F.mul (rfInt F 20) (rfInt F 5) := rfInt_mul F 20 5
      rw [h100_5, F.mul_assoc, div_mul_cancel F (Ne.symm h5.2), ← rfInt_mul]; rfl
    rw [h100_hi] at this; exact this
  have hs_ev : eval1 F b [-59, 100] = s := by
    simp only [eval1, mul_zero, add_zero, rfInt_neg]; unfold s rfSub; rw [F.add_comm, F.mul_comm]
  have homs_ev : eval1 F b [60, -100] = rfSub F F.one s := by
    simp only [eval1, mul_zero, add_zero, rfInt_neg, mul_neg]
    unfold s rfSub
    rw [neg_add, neg_neg, F.add_comm (F.neg (F.mul (rfInt F 100) b)), ← F.add_assoc]
    have h159 : F.add F.one (rfInt F 59) = rfInt F 60 := by rw [F.add_comm]; rfl
    rw [h159, F.mul_comm]
  rw [hs_ev, homs_ev]
  have hp1 := mul_pos F (rfInt_pos F 1043508 (by omega)) (rfPow_pos F (sub_pos_of_lt F hs_lt1) 2)
  have hp2 := mul_pos F (rfInt_pos F 1865540 (by omega)) (mul_pos F hs_pos (sub_pos_of_lt F hs_lt1))
  have hp3 := mul_pos F (rfInt_pos F 818800 (by omega)) (rfPow_pos F hs_pos 2)
  exact add_pos_of_pos_of_nonneg F (add_pos_of_pos_of_nonneg F hp1 hp2.1) hp3.1

/-- Global minimization and uniqueness of `A_β` over the entire closed face `Ω_8(Z_8)`. -/
private theorem matAbeta_unique_min (b : R)
    (hb_lo : rfLt F (rfDiv F (rfInt F 59) (rfInt F 100)) b)
    (hb_hi : rfLt F b (rfDiv F (rfInt F 3) (rfInt F 5)))
    (hgb : eval1 F b gPoly = F.zero)
    (M : Fin 8 → Fin 8 → R) (hds : IsDoublyStochastic F 8 M) (hsupp : SupportContained F 8 M Z8) :
    F.le (permanent F 8 (matAbeta F b)) (permanent F 8 M) ∧
    (permanent F 8 M = permanent F 8 (matAbeta F b) → ∀ i j, M i j = matAbeta F b i j) := by
  have hparam := face_param F M hds hsupp
  dsimp only at hparam
  let a := M ⟨0, by omega⟩ ⟨0, by omega⟩
  let b' := M ⟨0, by omega⟩ ⟨1, by omega⟩
  let z := M ⟨0, by omega⟩ ⟨2, by omega⟩
  let h := M ⟨0, by omega⟩ ⟨3, by omega⟩
  let c := M ⟨3, by omega⟩ ⟨4, by omega⟩
  let d := M ⟨3, by omega⟩ ⟨5, by omega⟩
  let t := F.add a b'
  change F.le F.zero a ∧ F.le F.zero b' ∧ F.le F.zero c ∧ F.le F.zero d ∧
    F.le F.zero z ∧ F.le F.zero h ∧
    F.add c d = t ∧ F.add z h = rfSub F F.one t ∧
    F.le F.zero t ∧ F.le t F.one ∧
    (∀ i j, M i j = matFace F a b' c d z h i j) at hparam
  rcases hparam with ⟨ha0, hb0, hc0, hd0, hz0, hh0, hcd, hzh, ht0, ht1, hMeq⟩
  have hMfun : M = matFace F a b' c d z h := by funext i j; exact hMeq i j
  rw [hMfun, perm_matFace F a b' c d z h hcd hzh, perm_matAbeta F b]
  have h50 := rfInt_pos F 50 (by omega)
  have hC_lt := C111_beta_lt_inv50 F b hb_lo hb_hi hgb
  -- Case 1: t = 0 -> P8(0, 0, 0, w) = 1 - 3w >= 1/4 > 1/50 > C111(b)
  by_cases ht_z : t = F.zero
  · have ha_z : a = F.zero := (eq_zero_of_add_nonneg_eq_zero F ha0 hb0 ht_z).1
    have hb_z : b' = F.zero := (eq_zero_of_add_nonneg_eq_zero F ha0 hb0 ht_z).2
    have hcd_z : F.add c d = F.zero := hcd.trans ht_z
    have hc_z : c = F.zero := (eq_zero_of_add_nonneg_eq_zero F hc0 hd0 hcd_z).1
    have hzh_1 : F.add z h = F.one := by rw [hzh, ht_z, sub_zero]
    have hw_le : F.le (F.mul z h) (rfDiv F F.one (rfInt F 4)) := by
      have h1 := (pair_prod_le_sq_div4 F z h).1
      rw [hzh_1, F.one_mul] at h1; exact h1
    have hP0 : P8 F t (F.mul a b') (F.mul c d) (F.mul z h) =
        rfSub F F.one (F.mul (rfInt F 3) (F.mul z h)) := by
      rw [ht_z, ha_z, hc_z, zero_mul, zero_mul]
      unfold P8 bundleF bundleG
      simp only [sub_zero, sub_self, zero_mul, mul_zero, F.zero_add, add_zero, F.one_mul]
      have h3 : rfInt F 3 = F.add F.one (rfInt F 2) := by
        rw [F.add_comm]; rfl
      rw [h3]
    have h4ge : F.le F.one (F.mul (rfInt F 4) (P8 F t (F.mul a b') (F.mul c d) (F.mul z h))) := by
      rw [hP0, mul_sub, mul_one]
      have h3le : F.le (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul z h))) (rfInt F 3) := by
        rw [← F.mul_assoc, F.mul_comm (rfInt F 4) (rfInt F 3), F.mul_assoc]
        have := mul_le_mul_of_nonneg_left F (rfInt_pos F 4 (by omega)).1 hw_le
        rw [div_mul_cancel F (Ne.symm (rfInt_pos F 4 (by omega)).2)] at this
        have := mul_le_mul_of_nonneg_left F (rfInt_pos F 3 (by omega)).1 this
        rw [mul_one] at this; exact this
      apply le_of_sub_nonneg F
      have hsub : rfSub F (rfSub F (rfInt F 4) (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul z h)))) F.one =
          rfSub F (rfInt F 3) (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul z h))) := by
        have h43 : rfInt F 4 = F.add (rfInt F 3) F.one := rfl
        exact sub_sub_eq_of_add F h43
      rw [hsub]; exact sub_nonneg_of_le F h3le
    have hstrict : rfLt F (cornerC F true true true b) (P8 F t (F.mul a b') (F.mul c d) (F.mul z h)) := by
      apply mul_lt_cancel_pos_left F h50
      apply lt_trans F hC_lt
      apply mul_lt_cancel_pos_left F (rfInt_pos F 4 (by omega))
      rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 4) (rfInt F 50), F.mul_assoc]
      have := mul_le_mul_of_nonneg_left F h50.1 h4ge; rw [mul_one] at this
      have h4_50 : rfLt F (rfInt F 4) (rfInt F 50) := by
        apply lt_of_sub_pos F
        have : rfInt F 50 = F.add (rfInt F 4) (rfInt F 46) := rfInt_add F 4 46
        rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 46 (by omega)
      exact lt_of_lt_of_le F h4_50 this
    exact ⟨hstrict.1, fun heq => False.elim (hstrict.2 heq.symm)⟩
  -- Case 2: t = 1 -> P8(1, u, v, 0) = (1 - 3u)(1 - 3v) >= 1/16 > 1/50 > C111(b)
  · by_cases ht_1 : t = F.one
    · have hzh_z : F.add z h = F.zero := by rw [hzh, ht_1, sub_self]
      have hz_z : z = F.zero := (eq_zero_of_add_nonneg_eq_zero F hz0 hh0 hzh_z).1
      have hu_le : F.le (F.mul a b') (rfDiv F F.one (rfInt F 4)) := by
        have h1 := (pair_prod_le_sq_div4 F a b').1
        change F.le (F.mul a b') (rfDiv F (F.mul t t) (rfInt F 4)) at h1
        rw [ht_1, F.one_mul] at h1; exact h1
      have hv_le : F.le (F.mul c d) (rfDiv F F.one (rfInt F 4)) := by
        have h1 := (pair_prod_le_sq_div4 F c d).1
        rw [hcd, ht_1, F.one_mul] at h1; exact h1
      have hP1 : P8 F t (F.mul a b') (F.mul c d) (F.mul z h) =
          F.mul (rfSub F F.one (F.mul (rfInt F 3) (F.mul a b')))
                (rfSub F F.one (F.mul (rfInt F 3) (F.mul c d))) := by
        rw [ht_1, hz_z, zero_mul]
        unfold P8 bundleF bundleG
        simp only [sub_self, mul_zero, F.zero_add, add_zero, sub_zero, F.one_mul, mul_one]
        have h3 : rfInt F 3 = F.add F.one (rfInt F 2) := by rw [F.add_comm]; rfl
        rw [h3]
      have h4u : F.le F.one (F.mul (rfInt F 4) (rfSub F F.one (F.mul (rfInt F 3) (F.mul a b')))) := by
        rw [mul_sub, mul_one]
        have h3le : F.le (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul a b'))) (rfInt F 3) := by
          rw [← F.mul_assoc, F.mul_comm (rfInt F 4) (rfInt F 3), F.mul_assoc]
          have := mul_le_mul_of_nonneg_left F (rfInt_pos F 4 (by omega)).1 hu_le
          rw [div_mul_cancel F (Ne.symm (rfInt_pos F 4 (by omega)).2)] at this
          have := mul_le_mul_of_nonneg_left F (rfInt_pos F 3 (by omega)).1 this
          rw [mul_one] at this; exact this
        apply le_of_sub_nonneg F
        have hsub : rfSub F (rfSub F (rfInt F 4) (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul a b')))) F.one =
            rfSub F (rfInt F 3) (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul a b'))) := by
          have h43 : rfInt F 4 = F.add (rfInt F 3) F.one := rfl
          exact sub_sub_eq_of_add F h43
        rw [hsub]; exact sub_nonneg_of_le F h3le
      have h4v : F.le F.one (F.mul (rfInt F 4) (rfSub F F.one (F.mul (rfInt F 3) (F.mul c d)))) := by
        rw [mul_sub, mul_one]
        have h3le : F.le (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul c d))) (rfInt F 3) := by
          rw [← F.mul_assoc, F.mul_comm (rfInt F 4) (rfInt F 3), F.mul_assoc]
          have := mul_le_mul_of_nonneg_left F (rfInt_pos F 4 (by omega)).1 hv_le
          rw [div_mul_cancel F (Ne.symm (rfInt_pos F 4 (by omega)).2)] at this
          have := mul_le_mul_of_nonneg_left F (rfInt_pos F 3 (by omega)).1 this
          rw [mul_one] at this; exact this
        apply le_of_sub_nonneg F
        have hsub : rfSub F (rfSub F (rfInt F 4) (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul c d)))) F.one =
            rfSub F (rfInt F 3) (F.mul (rfInt F 4) (F.mul (rfInt F 3) (F.mul c d))) := by
          have h43 : rfInt F 4 = F.add (rfInt F 3) F.one := rfl
          exact sub_sub_eq_of_add F h43
        rw [hsub]; exact sub_nonneg_of_le F h3le
      have h16ge : F.le F.one (F.mul (rfInt F 16) (P8 F t (F.mul a b') (F.mul c d) (F.mul z h))) := by
        rw [hP1]
        have h16_44 : rfInt F 16 = F.mul (rfInt F 4) (rfInt F 4) := rfInt_mul F 4 4
        rw [h16_44, mul_interchange]
        have hstep := F.le_trans _ _ _
          (mul_le_mul_of_nonneg_right F (zero_le_one F) h4u)
          (mul_le_mul_of_nonneg_left F (F.le_trans _ _ _ (zero_le_one F) h4u) h4v)
        rw [F.one_mul] at hstep; exact hstep
      have hstrict : rfLt F (cornerC F true true true b) (P8 F t (F.mul a b') (F.mul c d) (F.mul z h)) := by
        apply mul_lt_cancel_pos_left F h50
        apply lt_trans F hC_lt
        apply mul_lt_cancel_pos_left F (rfInt_pos F 16 (by omega))
        rw [mul_one, ← F.mul_assoc, F.mul_comm (rfInt F 16) (rfInt F 50), F.mul_assoc]
        have := mul_le_mul_of_nonneg_left F h50.1 h16ge; rw [mul_one] at this
        have h16_50 : rfLt F (rfInt F 16) (rfInt F 50) := by
          apply lt_of_sub_pos F
          have : rfInt F 50 = F.add (rfInt F 16) (rfInt F 34) := rfInt_add F 16 34
          rw [this, F.add_comm, add_sub_cancel]; exact rfInt_pos F 34 (by omega)
        exact lt_of_lt_of_le F h16_50 this
      exact ⟨hstrict.1, fun heq => False.elim (hstrict.2 heq.symm)⟩
    -- Case 3: 0 < t < 1 -> full multiaffine convex combination!
    · have ht_pos : rfLt F F.zero t := ⟨ht0, fun e => ht_z e.symm⟩
      have homt_pos : rfLt F F.zero (rfSub F F.one t) := sub_pos_of_lt F ⟨ht1, ht_1⟩
      have h4 := rfInt_pos F 4 (by omega)
      let denT := rfDiv F (F.mul t t) (rfInt F 4)
      let denO := rfDiv F (F.mul (rfSub F F.one t) (rfSub F F.one t)) (rfInt F 4)
      have hdenT_pos : rfLt F F.zero denT := div_pos F (mul_pos F ht_pos ht_pos) h4
      have hdenO_pos : rfLt F F.zero denO := div_pos F (mul_pos F homt_pos homt_pos) h4
      let U := rfDiv F (F.mul a b') denT
      let V := rfDiv F (F.mul c d) denT
      let W := rfDiv F (F.mul z h) denO
      have hU_eq : F.mul U denT = F.mul a b' := mul_div_cancel F (Ne.symm hdenT_pos.2)
      have hV_eq : F.mul V denT = F.mul c d := mul_div_cancel F (Ne.symm hdenT_pos.2)
      have hW_eq : F.mul W denO = F.mul z h := mul_div_cancel F (Ne.symm hdenO_pos.2)
      have hU0 : F.le F.zero U := div_nonneg F (F.mul_nonneg a b' ha0 hb0) hdenT_pos
      have hV0 : F.le F.zero V := div_nonneg F (F.mul_nonneg c d hc0 hd0) hdenT_pos
      have hW0 : F.le F.zero W := div_nonneg F (F.mul_nonneg z h hz0 hh0) hdenO_pos
      have hU1 : F.le U F.one := by
        apply mul_le_cancel_pos_left F hdenT_pos
        rw [F.mul_comm denT U, hU_eq, mul_one]
        exact (pair_prod_le_sq_div4 F a b').1
      have hV1 : F.le V F.one := by
        apply mul_le_cancel_pos_left F hdenT_pos
        rw [F.mul_comm denT V, hV_eq, mul_one]
        have := (pair_prod_le_sq_div4 F c d).1; rw [hcd] at this; exact this
      have hW1 : F.le W F.one := by
        apply mul_le_cancel_pos_left F hdenO_pos
        rw [F.mul_comm denO W, hW_eq, mul_one]
        have := (pair_prod_le_sq_div4 F z h).1; rw [hzh] at this; exact this
      have hma := P8_multiaffine F t U V W
      dsimp only at hma
      rw [hU_eq, hV_eq, hW_eq] at hma
      rw [hma]
      -- Define the 8 nonnegative weights summing to 1 and compare each corner against m = C111(b)
      let m := cornerC F true true true b
      let u0 := rfSub F F.one U
      let v0 := rfSub F F.one V
      let w0 := rfSub F F.one W
      have hu0_nn : F.le F.zero u0 := sub_nonneg_of_le F hU1
      have hv0_nn : F.le F.zero v0 := sub_nonneg_of_le F hV1
      have hw0_nn : F.le F.zero w0 := sub_nonneg_of_le F hW1
      have hw_sum :
          F.add
            (F.add (F.add (F.mul u0 (F.mul v0 w0)) (F.mul u0 (F.mul v0 W)))
                   (F.add (F.mul u0 (F.mul V  w0)) (F.mul u0 (F.mul V  W))))
            (F.add (F.add (F.mul U  (F.mul v0 w0)) (F.mul U  (F.mul v0 W)))
                   (F.add (F.mul U  (F.mul V  w0)) (F.mul U  (F.mul V  W)))) = F.one := by
        have hstep : ∀ x y : R, F.add (F.mul x w0) (F.mul x W) = x := fun x _ => by
          rw [← F.left_distrib, sub_add_cancel, mul_one]
        have hv_s : F.add v0 V = F.one := sub_add_cancel F F.one V
        have hu_s : F.add u0 U = F.one := sub_add_cancel F F.one U
        have h1 : ∀ p q : R, F.add (F.mul p (F.mul q w0)) (F.mul p (F.mul q W)) = F.mul p q := fun p q => by
          rw [← F.left_distrib, ← F.left_distrib, sub_add_cancel, mul_one]
        rw [h1, h1, h1, h1]
        have h2 : ∀ p : R, F.add (F.mul p v0) (F.mul p V) = p := fun p => by
          rw [← F.left_distrib, hv_s, mul_one]
        rw [h2, h2, hu_s]
      have hgt_m : ∀ (i j k : Bool), ¬ (i = true ∧ j = true ∧ k = true) → rfLt F m (cornerC F i j k t) := by
        intro i j k hnot
        apply mul_lt_cancel_pos_left F h50
        exact lt_trans F hC_lt (corner_gt_inv50 F i j k hnot t ht0 ht1)
      have h111 := C111_min_beta F t b ht0 ht1 hb_lo hb_hi hgb
      -- Rewrite sum - m = sum_w * (C_ijk - m)
      have hdiff_eq :
          rfSub F
            (F.add
              (F.add (F.add (F.mul (F.mul u0 (F.mul v0 w0)) (cornerC F false false false t))
                            (F.mul (F.mul u0 (F.mul v0 W))  (cornerC F false false true  t)))
                     (F.add (F.mul (F.mul u0 (F.mul V  w0)) (cornerC F false true  false t))
                            (F.mul (F.mul u0 (F.mul V  W))  (cornerC F false true  true  t))))
              (F.add (F.add (F.mul (F.mul U  (F.mul v0 w0)) (cornerC F true  false false t))
                            (F.mul (F.mul U  (F.mul v0 W))  (cornerC F true  false true  t)))
                     (F.add (F.mul (F.mul U  (F.mul V  w0)) (cornerC F true  true  false t))
                            (F.mul (F.mul U  (F.mul V  W))  (cornerC F true  true  true  t))))) m =
          F.add
            (F.add (F.add (F.mul (F.mul u0 (F.mul v0 w0)) (rfSub F (cornerC F false false false t) m))
                          (F.mul (F.mul u0 (F.mul v0 W))  (rfSub F (cornerC F false false true  t) m)))
                   (F.add (F.mul (F.mul u0 (F.mul V  w0)) (rfSub F (cornerC F false true  false t) m))
                          (F.mul (F.mul u0 (F.mul V  W))  (rfSub F (cornerC F false true  true  t) m))))
            (F.add (F.add (F.mul (F.mul U  (F.mul v0 w0)) (rfSub F (cornerC F true  false false t) m))
                          (F.mul (F.mul U  (F.mul v0 W))  (rfSub F (cornerC F true  false true  t) m)))
                   (F.add (F.mul (F.mul U  (F.mul V  w0)) (rfSub F (cornerC F true  true  false t) m))
                          (F.mul (F.mul U  (F.mul V  W))  (rfSub F (cornerC F true  true  true  t) m)))) := by
        have hm1 : m = F.mul F.one m := (F.one_mul m).symm
        conv => lhs; rw [hm1, ← hw_sum]
        simp only [mul_sub, right_distrib]
        have hsub_add : ∀ x1 x2 y1 y2 : R,
            rfSub F (F.add x1 x2) (F.add y1 y2) = F.add (rfSub F x1 y1) (rfSub F x2 y2) := fun x1 x2 y1 y2 => by
          unfold rfSub; rw [neg_add, F.add_assoc, ← F.add_assoc x2 (F.neg y1),
            F.add_comm x2 (F.neg y1), F.add_assoc (F.neg y1) x2, ← F.add_assoc]
        simp only [hsub_add]
      have ht000 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hu0_nn (F.mul_nonneg _ _ hv0_nn hw0_nn)) (sub_nonneg_of_le F (hgt_m false false false (by decide)).1)
      have ht001 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hu0_nn (F.mul_nonneg _ _ hv0_nn hW0))    (sub_nonneg_of_le F (hgt_m false false true  (by decide)).1)
      have ht010 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hu0_nn (F.mul_nonneg _ _ hV0    hw0_nn)) (sub_nonneg_of_le F (hgt_m false true  false (by decide)).1)
      have ht011 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hu0_nn (F.mul_nonneg _ _ hV0    hW0))    (sub_nonneg_of_le F (hgt_m false true  true  (by decide)).1)
      have ht100 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hU0    (F.mul_nonneg _ _ hv0_nn hw0_nn)) (sub_nonneg_of_le F (hgt_m true  false false (by decide)).1)
      have ht101 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hU0    (F.mul_nonneg _ _ hv0_nn hW0))    (sub_nonneg_of_le F (hgt_m true  false true  (by decide)).1)
      have ht110 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hU0    (F.mul_nonneg _ _ hV0    hw0_nn)) (sub_nonneg_of_le F (hgt_m true  true  false (by decide)).1)
      have ht111 := F.mul_nonneg _ _ (F.mul_nonneg _ _ hU0    (F.mul_nonneg _ _ hV0    hW0))    (sub_nonneg_of_le F h111.1)
      constructor
      · apply le_of_sub_nonneg F
        rw [hdiff_eq]
        exact add_nonneg F (add_nonneg F (add_nonneg F ht000 ht001) (add_nonneg F ht010 ht011))
                           (add_nonneg F (add_nonneg F ht100 ht101) (add_nonneg F ht110 ht111))
      · intro heq
        have hzero := hdiff_eq.symm.trans ((congrArg (fun x => rfSub F x m) heq).trans (sub_self F m))
        obtain ⟨hL, hR⟩ := eq_zero_of_add_nonneg_eq_zero F
          (add_nonneg F (add_nonneg F ht000 ht001) (add_nonneg F ht010 ht011))
          (add_nonneg F (add_nonneg F ht100 ht101) (add_nonneg F ht110 ht111)) hzero
        obtain ⟨h00, h01⟩ := eq_zero_of_add_nonneg_eq_zero F (add_nonneg F ht000 ht001) (add_nonneg F ht010 ht011) hL
        obtain ⟨h10, h11⟩ := eq_zero_of_add_nonneg_eq_zero F (add_nonneg F ht100 ht101) (add_nonneg F ht110 ht111) hR
        obtain ⟨hz000, hz001⟩ := eq_zero_of_add_nonneg_eq_zero F ht000 ht001 h00
        obtain ⟨hz010, hz011⟩ := eq_zero_of_add_nonneg_eq_zero F ht010 ht011 h01
        obtain ⟨hz100, hz101⟩ := eq_zero_of_add_nonneg_eq_zero F ht100 ht101 h10
        obtain ⟨hz110, hz111⟩ := eq_zero_of_add_nonneg_eq_zero F ht110 ht111 h11
        -- Every non-(1,1,1) weight must be 0 since C_ijk - m > 0
        have hw000 : F.mul u0 (F.mul v0 w0) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz000).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m false false false (by decide))).2)
        have hw001 : F.mul u0 (F.mul v0 W) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz001).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m false false true (by decide))).2)
        have hw010 : F.mul u0 (F.mul V w0) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz010).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m false true false (by decide))).2)
        have hw011 : F.mul u0 (F.mul V W) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz011).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m false true true (by decide))).2)
        have hw100 : F.mul U (F.mul v0 w0) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz100).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m true false false (by decide))).2)
        have hw101 : F.mul U (F.mul v0 W) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz101).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m true false true (by decide))).2)
        have hw110 : F.mul U (F.mul V w0) = F.zero :=
          (eq_zero_of_mul_eq_zero F hz110).resolve_right (Ne.symm (sub_pos_of_lt F (hgt_m true true false (by decide))).2)
        simp only [hw000, hw001, hw010, hw011, hw100, hw101, hw110, F.zero_add] at hw_sum
        -- hw_sum : U * (V * W) = 1, and hz111 : (U*(V*W)) * (C111 t - m) = 0 -> C111 t = m -> t = b!
        rw [hw_sum, F.one_mul] at hz111
        have htb : t = b := h111.2 (eq_of_sub_eq_zero F hz111)
        -- From U*(V*W) = 1 and U,V,W ∈ [0,1], deduce U = 1, V = 1, W = 1!
        have hVW_le1 : F.le (F.mul V W) F.one :=
          F.le_trans _ _ _ (mul_le_mul_of_nonneg_left F hV0 hW1) (by rw [mul_one]; exact hV1)
        have hU_eq1 : U = F.one := F.le_antisymm U F.one hU1
          (by rw [← hw_sum]; have := mul_le_mul_of_nonneg_left F hU0 hVW_le1; rw [mul_one] at this; exact this)
        rw [hU_eq1, F.one_mul] at hw_sum
        have hV_eq1 : V = F.one := F.le_antisymm V F.one hV1
          (by rw [← hw_sum]; have := mul_le_mul_of_nonneg_left F hV0 hW1; rw [mul_one] at this; exact this)
        rw [hV_eq1, F.one_mul] at hw_sum
        have hW_eq1 : W = F.one := hw_sum
        rw [hU_eq1, F.one_mul] at hU_eq
        rw [hV_eq1, F.one_mul] at hV_eq
        rw [hW_eq1, F.one_mul] at hW_eq
        have hab_eq : a = b' := (pair_prod_le_sq_div4 F a b').2 hU_eq.symm
        have hcd_eq : c = d := (pair_prod_le_sq_div4 F c d).2 (by rw [hcd]; exact hV_eq.symm)
        have hzh_eq : z = h := (pair_prod_le_sq_div4 F z h).2 (by rw [hzh]; exact hW_eq.symm)
        obtain ⟨ha_v, hb_v⟩ := eq_half_of_add_and_eq F htb hab_eq
        obtain ⟨hc_v, hd_v⟩ := eq_half_of_add_and_eq F (hcd.trans htb) hcd_eq
        obtain ⟨hz_v, hh_v⟩ := eq_half_of_add_and_eq F (by rw [hzh, htb]) hzh_eq
        intro i j
        unfold matAbeta
        rw [ha_v, hb_v, hc_v, hd_v, hz_v, hh_v]

end PermanentAndFace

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
  intro R F
  obtain ⟨b, hb_lo, hb_hi, hgb⟩ := exists_beta F
  have h100 := rfInt_pos F 100 (by omega)
  have h5 := rfInt_pos F 5 (by omega)
  have hb0 : rfLt F F.zero b := lt_trans F (div_pos F (rfInt_pos F 59 (by omega)) h100) hb_lo
  have hb1 : rfLt F b F.one := lt_trans F hb_hi (by
    apply mul_lt_cancel_pos_left F h5
    rw [div_mul_cancel F (Ne.symm h5.2), mul_one]
    apply lt_of_sub_pos F
    have h53 : rfInt F 5 = F.add (rfInt F 3) (rfInt F 2) := rfInt_add F 3 2
    rw [h53, F.add_comm (rfInt F 3) (rfInt F 2), add_sub_cancel]; exact rfInt_pos F 2 (by omega))
  obtain ⟨hds, hsupp⟩ := matAbeta_doubly_stochastic F b hb0 hb1
  exact ⟨Z8, D8, matAbeta F b, ⟨0, by omega⟩, ⟨4, by omega⟩,
    fun _ _ => rfl,
    D8_nearly_decomposable,
    hds,
    hsupp,
    matAbeta_unique_min F b hb_lo hb_hi hgb,
    rfl,
    cofactor_gt_perm F b hb_lo hb_hi hgb,
    D8_not_tie_point⟩

end ForeggerSinkhornTiePoint
