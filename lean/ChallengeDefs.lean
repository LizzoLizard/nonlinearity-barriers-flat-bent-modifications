/-
  ChallengeDefs.lean: trusted definitions used in the statements of `Challenge.lean`.

  Zero imports (Lean 4.15.0 core only). Together with `Challenge.lean`, this file is the
  entire trusted specification: a reader only needs to verify that these definitions mean
  what they say.
-/

namespace FlatBentRigidityChallenge

/-- Boolean vectors `F_2^n`, as functions `Fin n → Bool`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- The zero vector in `F_2^n`. -/
def zeroVec (n : Nat) : Vec n := fun _ => false

/-- Prepend a coordinate. -/
def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => Fin.cases b v i

/-- First coordinate of a vector in `F_2^(n+1)`. -/
def headVec {n : Nat} (v : Vec (n + 1)) : Bool := v ⟨0, Nat.zero_lt_succ n⟩

/-- Drop the first coordinate. -/
def tailVec {n : Nat} (v : Vec (n + 1)) : Vec n := fun i => v i.succ

/-- Transport a vector across an index equality. -/
def castVec {n m : Nat} (h : n = m) (v : Vec n) : Vec m :=
  fun i => v ⟨i.val, h ▸ i.isLt⟩

/-- Concatenate vectors in `F_2^k` and `F_2^l`. -/
def appendVec {k l : Nat} (u : Vec k) (v : Vec l) : Vec (k + l) :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

/-- Coordinatewise XOR in `F_2^n`. -/
def xorVec {n : Nat} (x y : Vec n) : Vec n := fun i => xor (x i) (y i)

/-- Sign encoding: `false ↦ +1`, `true ↦ -1`. -/
def sign (b : Bool) : Int := if b then -1 else 1

/-- Inner product `x · y` modulo 2. -/
def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, x, y => xor (headVec x && headVec y) (dot (tailVec x) (tailVec y))

/-- Sum of an integer-valued function over all `2^n` vectors of `F_2^n`. -/
def sumVecs : {n : Nat} → (Vec n → Int) → Int
  | 0, F => F (zeroVec 0)
  | _ + 1, F => sumVecs (fun v => F (consVec false v)) + sumVecs (fun v => F (consVec true v))

/-- Walsh–Hadamard transform `W_F(a) = ∑_x F(x) (-1)^(a · x)`. -/
def walsh {n : Nat} (F : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun x => F x * sign (dot a x))

/-- Walsh–Hadamard transform of a Boolean function: `W_f(a) = ∑_x (-1)^(f(x) + a · x)`. -/
def walshBool {n : Nat} (f : Vec n → Bool) (a : Vec n) : Int :=
  walsh (fun x => sign (f x)) a

/-- Hamming distance `|{x : f(x) ≠ g(x)}|`. -/
def hammingDist {n : Nat} (f g : Vec n → Bool) : Int :=
  sumVecs (fun x => if f x != g x then 1 else 0)

/-- The affine function `x ↦ (a · x) ⊕ c`. -/
def affine {n : Nat} (a : Vec n) (c : Bool) : Vec n → Bool :=
  fun x => xor (dot a x) c

/-- `f` is balanced (`W_f(0) = 0`). -/
def isBalanced (n : Nat) (f : Vec n → Bool) : Prop :=
  walshBool f (zeroVec n) = 0

/-- `b : F_2^(2m) → F_2` is bent (`W_b(a)^2 = 2^(2m)` for all `a`). -/
def isBent (m : Nat) (b : Vec (2 * m) → Bool) : Prop :=
  ∀ a : Vec (2 * m), walshBool b a * walshBool b a = (2 : Int) ^ (2 * m)

/-- `nl(f) ≥ d`: `f` has Hamming distance at least `d` from every affine function. -/
def hasNonlinearityAtLeast (n : Nat) (f : Vec n → Bool) (d : Int) : Prop :=
  ∀ (a : Vec n) (c : Bool), d ≤ hammingDist f (affine a c)

/-- An invertible affine transformation `T(x) = lin(x) ⊕ shift` on `F_2^n`. -/
structure AffineEquiv (n : Nat) where
  lin       : Vec n → Vec n
  linInv    : Vec n → Vec n
  lin_xor   : ∀ x y, lin (xorVec x y) = xorVec (lin x) (lin y)
  left_inv  : ∀ x, linInv (lin x) = x
  right_inv : ∀ x, lin (linInv x) = x
  shift     : Vec n

/-- Application of an affine equivalence `T(x) = lin(x) ⊕ shift`. -/
def AffineEquiv.apply {n : Nat} (T : AffineEquiv n) (x : Vec n) : Vec n :=
  xorVec (T.lin x) T.shift

/-- Dual sign `s_b(a) ∈ {-1, +1}` of a bent function `b : F_2^(2m) → F_2`. -/
def bentSign {m : Nat} (b : Vec (2 * m) → Bool) (a : Vec (2 * m)) : Int :=
  if 0 ≤ walshBool b a then 1 else -1

/-- Integer absolute value. -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

/-- `β : F_2^(m + d) → F_2` is `m`-plateaued (`W_β(a) ∈ {0, ±2^m}` for all `a`),
    with no subspace assumption on `supp(W_β)`. -/
def isMPlateauedD (m d : Nat) (β : Vec (m + d) → Bool) : Prop :=
  ∀ a : Vec (m + d),
    walshBool β a = 0 ∨ walshBool β a = (2 : Int) ^ m ∨ walshBool β a = -((2 : Int) ^ m)

end FlatBentRigidityChallenge
