/-
  D3BentConeOneThird.lean
  =======================
  Complete, standalone, zero-Mathlib Lean 4.15.0 formalization closing the
  **d = 3 Bent-Cone Theorem for ALL bent functions b : F_2^6 → F_2 (ARBITRARY algebraic degree,
  ZERO Rothaus classification!) and ALL ε ∈ [1/3, 1] (`S ≤ 3 * E`)**:

    `bent_cone_d3_all_eps_ge_one_third`:
      For EVERY bent b : F_2^6 → F_2 with W_b(0) = 8, EVERY q : F_2^6 → Int supported on B_+
      with q ≥ 0, ∑ q = S, and s_b(a) W_q(a) ≥ -E for all a ≠ 0:
      whenever `S ≤ 3 * E` and `E ≤ S` (i.e. `ε ∈ [1/3, 1]`, tightening the previous
      all-d threshold `3/7 ≈ 0.4286` down to `1/3 ≈ 0.3333`!):
        `8 * ∑_{u} q(u)^2 ≤ S^2 + 7 * E^2`.

  Combines our all-degree non-flat Top-3 closure (`bent_cone_d3_case1_nonflat_top3`, valid
  for ALL `0 ≤ E ≤ S`) with a completely algebraic 2-flat + convexity closure of the
  Top-3 flat-triple case using exact factored certificates `(3E - S)(7E + S) ≥ 0`,
  `(S - E)(3E - S) ≥ 0`, and `(3E - S)(3S + 4E) + E(S + E) ≥ 0`.

  Zero external imports, zero custom axioms, zero unchecked reductions.
  All public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace D3BentConeOneThird

open Classical

/-! ## Section 1: Vectors over F_2, Casts, Splits, Summation, and Walsh Transform -/

abbrev Vec (n : Nat) := Fin n → Bool

def zeroVec (n : Nat) : Vec n := fun _ => false

def basisVec {n : Nat} (k : Fin n) : Vec n := fun i => decide (i = k)

def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => Fin.cases b v i

def headVec {n : Nat} (v : Vec (n + 1)) : Bool := v ⟨0, Nat.zero_lt_succ n⟩

def tailVec {n : Nat} (v : Vec (n + 1)) : Vec n := fun i => v i.succ

@[simp] theorem headVec_cons {n : Nat} (b : Bool) (v : Vec n) :
    headVec (consVec b v) = b := rfl

@[simp] theorem tailVec_cons {n : Nat} (b : Bool) (v : Vec n) :
    tailVec (consVec b v) = v := by
  funext i; rfl

theorem consVec_eta {n : Nat} (v : Vec (n + 1)) :
    consVec (headVec v) (tailVec v) = v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

def castVec {n m : Nat} (h : n = m) (v : Vec n) : Vec m :=
  fun i => v ⟨i.val, h ▸ i.isLt⟩

@[simp] theorem castVec_rfl {n : Nat} (v : Vec n) : castVec rfl v = v := rfl

theorem castVec_castVec {a b c : Nat} (h1 : a = b) (h2 : b = c) (v : Vec a) :
    castVec h2 (castVec h1 v) = castVec (h1.trans h2) v := by
  subst h1; subst h2; rfl

def appendVec {k l : Nat} (u : Vec k) (v : Vec l) : Vec (k + l) :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

def splitLeft {k l : Nat} (w : Vec (k + l)) : Vec k :=
  fun i => w ⟨i.val, by omega⟩

def splitRight {k l : Nat} (w : Vec (k + l)) : Vec l :=
  fun i => w ⟨k + i.val, by omega⟩

@[simp] theorem splitLeft_append {k l : Nat} (u : Vec k) (v : Vec l) :
    splitLeft (appendVec u v) = u := by
  funext i; simp [splitLeft, appendVec, i.isLt]

@[simp] theorem splitRight_append {k l : Nat} (u : Vec k) (v : Vec l) :
    splitRight (appendVec u v) = v := by
  funext i
  have h : ¬ (k + i.val < k) := by omega
  simp only [splitRight, appendVec, h, dite_false]
  congr 1; apply Fin.ext; dsimp; omega

theorem appendVec_eta {k l : Nat} (w : Vec (k + l)) :
    appendVec (splitLeft w) (splitRight w) = w := by
  funext i
  simp only [appendVec, splitLeft, splitRight]
  split
  · rfl
  · rename_i h
    congr 1; apply Fin.ext; dsimp; omega

def xorVec {n : Nat} (x y : Vec n) : Vec n := fun i => xor (x i) (y i)

theorem xorVec_comm {n : Nat} (x y : Vec n) : xorVec x y = xorVec y x := by
  funext i; simp only [xorVec]; cases x i <;> cases y i <;> rfl

theorem xorVec_assoc {n : Nat} (x y z : Vec n) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; simp only [xorVec]; cases x i <;> cases y i <;> cases z i <;> rfl

theorem xorVec_self {n : Nat} (x : Vec n) : xorVec x x = zeroVec n := by
  funext i; simp only [xorVec, zeroVec]; cases x i <;> rfl

theorem xorVec_zero_left {n : Nat} (x : Vec n) : xorVec (zeroVec n) x = x := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_zero_right {n : Nat} (x : Vec n) : xorVec x (zeroVec n) = x := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_involutive {n : Nat} (a x : Vec n) : xorVec a (xorVec a x) = x := by
  rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]

theorem xorVec_cons {n : Nat} (b1 b2 : Bool) (x y : Vec n) :
    xorVec (consVec b1 x) (consVec b2 y) = consVec (xor b1 b2) (xorVec x y) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem xorVec_append {k l : Nat} (u1 u2 : Vec k) (v1 v2 : Vec l) :
    xorVec (appendVec u1 v1) (appendVec u2 v2) = appendVec (xorVec u1 u2) (xorVec v1 v2) := by
  funext i
  simp only [xorVec, appendVec]
  split <;> rfl

theorem appendVec_zero {k l : Nat} :
    appendVec (zeroVec k) (zeroVec l) = zeroVec (k + l) := by
  funext i
  simp only [appendVec, zeroVec]
  split <;> rfl

def sign (b : Bool) : Int := if b then -1 else 1

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> rfl

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> rfl

def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, x, y => xor (headVec x && headVec y) (dot (tailVec x) (tailVec y))

theorem dot_comm : {n : Nat} → (x y : Vec n) → dot x y = dot y x
  | 0, _, _ => rfl
  | _ + 1, x, y => by
    simp only [dot, Bool.and_comm]
    rw [dot_comm (tailVec x) (tailVec y)]

theorem dot_zero_left : {n : Nat} → (y : Vec n) → dot (zeroVec n) y = false
  | 0, _ => rfl
  | n + 1, y => by
    have h1 : headVec (zeroVec (n + 1)) = false := rfl
    have h2 : tailVec (zeroVec (n + 1)) = zeroVec n := rfl
    simp only [dot, h1, h2, Bool.false_and, Bool.false_xor]
    exact dot_zero_left (tailVec y)

theorem dot_zero_right {n : Nat} (x : Vec n) : dot x (zeroVec n) = false := by
  rw [dot_comm]; exact dot_zero_left x

theorem dot_xor_left : {n : Nat} → (x y z : Vec n) →
    dot (xorVec x y) z = xor (dot x z) (dot y z)
  | 0, _, _, _ => rfl
  | _ + 1, x, y, z => by
    have hh : headVec (xorVec x y) = xor (headVec x) (headVec y) := rfl
    have ht : tailVec (xorVec x y) = xorVec (tailVec x) (tailVec y) := rfl
    simp only [dot, hh, ht, dot_xor_left (tailVec x) (tailVec y) (tailVec z)]
    cases headVec x <;> cases headVec y <;> cases headVec z <;>
      cases dot (tailVec x) (tailVec z) <;> cases dot (tailVec y) (tailVec z) <;> rfl

theorem dot_xor_right {n : Nat} (x y z : Vec n) :
    dot x (xorVec y z) = xor (dot x y) (dot x z) := by
  rw [dot_comm, dot_xor_left, dot_comm y x, dot_comm z x]

theorem dot_cast {n m : Nat} (h : n = m) (x y : Vec n) :
    dot (castVec h x) (castVec h y) = dot x y := by
  subst h; rfl

theorem dot_append : {k l : Nat} → (a1 : Vec k) → (a2 : Vec l) → (x1 : Vec k) → (x2 : Vec l) →
    dot (appendVec a1 a2) (appendVec x1 x2) = xor (dot a1 x1) (dot a2 x2)
  | 0, l, a1, a2, x1, x2 => by
    have h0 : 0 + l = l := Nat.zero_add l
    have ha : castVec h0 (appendVec a1 a2) = a2 := by
      funext i; simp [castVec, appendVec]
    have hx : castVec h0 (appendVec x1 x2) = x2 := by
      funext i; simp [castVec, appendVec]
    rw [← dot_cast h0, ha, hx]; simp [dot]
  | k + 1, l, a1, a2, x1, x2 => by
    have hkl : (k + 1) + l = (k + l) + 1 := Nat.succ_add k l
    have hc : ∀ (u : Vec (k + 1)) (v : Vec l),
        castVec hkl (appendVec u v) = consVec (headVec u) (appendVec (tailVec u) v) := by
      intro u v; funext i
      cases i using Fin.cases with
      | zero => simp [castVec, appendVec, consVec, headVec]
      | succ j =>
        simp only [castVec, appendVec, consVec, tailVec, Fin.cases_succ, Fin.val_succ]
        by_cases h : j.val < k
        · have h' : j.val + 1 < k + 1 := by omega
          simp [h, h']
        · have h' : ¬ (j.val + 1 < k + 1) := by omega
          simp only [h, h', dite_false]
          congr 1; apply Fin.ext; dsimp; omega
    rw [← dot_cast hkl, hc a1 a2, hc x1 x2]
    simp only [dot, headVec_cons, tailVec_cons]
    rw [dot_append (tailVec a1) a2 (tailVec x1) x2]
    cases (headVec a1 && headVec x1) <;> cases dot (tailVec a1) (tailVec x1) <;>
      cases dot a2 x2 <;> rfl

theorem dot_basis_left : {n : Nat} → (k : Fin n) → (x : Vec n) →
    dot (basisVec k) x = x k
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, x => by
    cases k using Fin.cases with
    | zero =>
      have h1 : headVec (basisVec (0 : Fin (n + 1))) = true := rfl
      have h2 : tailVec (basisVec (0 : Fin (n + 1))) = zeroVec n := by
        funext i
        show decide (i.succ = (0 : Fin (n + 1))) = false
        have hne : i.succ ≠ (0 : Fin (n + 1)) := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        simp [hne]
      simp only [dot, h1, h2, Bool.true_and, dot_zero_left, Bool.xor_false]
      rfl
    | succ j =>
      have h1 : headVec (basisVec j.succ) = false := by
        show decide ((0 : Fin (n + 1)) = j.succ) = false
        have hne : (0 : Fin (n + 1)) ≠ j.succ := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        simp [hne]
      have h2 : tailVec (basisVec j.succ) = basisVec j := by
        funext i; simp [tailVec, basisVec, Fin.succ_inj]
      simp only [dot, h1, h2, Bool.false_and, Bool.false_xor]
      exact dot_basis_left j (tailVec x)

/-! ### Summation over `Vec n` -/

def sumVecs : {n : Nat} → (Vec n → Int) → Int
  | 0, F => F (zeroVec 0)
  | _ + 1, F => sumVecs (fun v => F (consVec false v)) + sumVecs (fun v => F (consVec true v))

theorem sumVecs_congr : {n : Nat} → {F G : Vec n → Int} → (∀ x, F x = G x) →
    sumVecs F = sumVecs G
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [sumVecs]
    rw [sumVecs_congr (fun v => h (consVec false v)),
        sumVecs_congr (fun v => h (consVec true v))]

theorem sumVecs_zero : {n : Nat} → sumVecs (fun _ : Vec n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [sumVecs, sumVecs_zero]; rfl

theorem sumVecs_const : {n : Nat} → (c : Int) →
    sumVecs (fun _ : Vec n => c) = (2 : Int) ^ n * c
  | 0, c => by simp [sumVecs]
  | n + 1, c => by
    simp only [sumVecs, sumVecs_const]
    rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm (2 : Int) c, ← Int.mul_assoc]
    omega

theorem sumVecs_add : {n : Nat} → (F G : Vec n → Int) →
    sumVecs (fun x => F x + G x) = sumVecs F + sumVecs G
  | 0, _, _ => rfl
  | _ + 1, F, G => by
    simp only [sumVecs]
    rw [sumVecs_add (fun v => F (consVec false v)) (fun v => G (consVec false v)),
        sumVecs_add (fun v => F (consVec true v)) (fun v => G (consVec true v))]
    omega

theorem sumVecs_sub : {n : Nat} → (F G : Vec n → Int) →
    sumVecs (fun x => F x - G x) = sumVecs F - sumVecs G
  | 0, _, _ => rfl
  | _ + 1, F, G => by
    simp only [sumVecs]
    rw [sumVecs_sub (fun v => F (consVec false v)) (fun v => G (consVec false v)),
        sumVecs_sub (fun v => F (consVec true v)) (fun v => G (consVec true v))]
    omega

theorem sumVecs_neg : {n : Nat} → (F : Vec n → Int) →
    sumVecs (fun x => -F x) = -sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by
    simp only [sumVecs]
    rw [sumVecs_neg (fun v => F (consVec false v)),
        sumVecs_neg (fun v => F (consVec true v))]
    omega

theorem sumVecs_mul_left : {n : Nat} → (c : Int) → (F : Vec n → Int) →
    sumVecs (fun x => c * F x) = c * sumVecs F
  | 0, _, _ => rfl
  | _ + 1, c, F => by
    simp only [sumVecs]
    rw [sumVecs_mul_left c (fun v => F (consVec false v)),
        sumVecs_mul_left c (fun v => F (consVec true v)),
        Int.mul_add]

theorem sumVecs_mul_right {n : Nat} (F : Vec n → Int) (c : Int) :
    sumVecs (fun x => F x * c) = sumVecs F * c := by
  have h : sumVecs (fun x => F x * c) = sumVecs (fun x => c * F x) :=
    sumVecs_congr (fun x => Int.mul_comm (F x) c)
  rw [h, sumVecs_mul_left, Int.mul_comm]

theorem sumVecs_mono : {n : Nat} → {F G : Vec n → Int} → (∀ x, F x ≤ G x) →
    sumVecs F ≤ sumVecs G
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [sumVecs]
    exact Int.add_le_add
      (sumVecs_mono (fun v => h (consVec false v)))
      (sumVecs_mono (fun v => h (consVec true v)))

theorem sumVecs_nonneg {n : Nat} {F : Vec n → Int} (h : ∀ x, 0 ≤ F x) :
    0 ≤ sumVecs F := by
  rw [← sumVecs_zero (n := n)]
  exact sumVecs_mono h

theorem sumVecs_swap : {n m : Nat} → (F : Vec n → Vec m → Int) →
    sumVecs (fun x => sumVecs (fun y => F x y)) = sumVecs (fun y => sumVecs (fun x => F x y))
  | 0, _, F => by
    simp only [sumVecs]
  | n + 1, m, F => by
    simp only [sumVecs]
    rw [sumVecs_swap (fun x y => F (consVec false x) y),
        sumVecs_swap (fun x y => F (consVec true x) y),
        ← sumVecs_add]

theorem sumVecs_cast {n m : Nat} (h : n = m) (F : Vec m → Int) :
    sumVecs (fun x : Vec n => F (castVec h x)) = sumVecs F := by
  subst h; rfl

theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ k ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem int_pow_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem sumVecs_append : {k l : Nat} → (F : Vec (k + l) → Int) →
    sumVecs F = sumVecs (fun u : Vec k => sumVecs (fun v : Vec l => F (appendVec u v)))
  | 0, l, F => by
    have h0 : 0 + l = l := Nat.zero_add l
    simp only [sumVecs]
    rw [← sumVecs_cast h0.symm F]
    apply sumVecs_congr; intro v
    congr 1
  | k + 1, l, F => by
    have hkl : (k + 1) + l = (k + l) + 1 := Nat.succ_add k l
    have hstep : ∀ (b : Bool) (u : Vec k) (v : Vec l),
        castVec hkl.symm (consVec b (appendVec u v)) = appendVec (consVec b u) v := by
      intro b u v; funext i
      show consVec b (appendVec u v) ⟨i.val, _⟩ = appendVec (consVec b u) v i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        simp [consVec, appendVec]
      | succ j =>
        have hsucc : (⟨Nat.succ j, hkl ▸ hiv⟩ : Fin ((k + l) + 1)) = (⟨j, by omega⟩ : Fin (k + l)).succ := rfl
        rw [hsucc]
        simp only [consVec, Fin.cases_succ, appendVec]
        by_cases h : j < k
        · have h1 : Nat.succ j < k + 1 := by omega
          simp only [h, h1, dite_true]
          have hsucc2 : (⟨Nat.succ j, h1⟩ : Fin (k + 1)) = (⟨j, h⟩ : Fin k).succ := rfl
          rw [hsucc2, Fin.cases_succ]
        · have h1 : ¬ (Nat.succ j < k + 1) := by omega
          simp only [h, h1, dite_false]
          congr 1; apply Fin.ext; dsimp; omega
    rw [← sumVecs_cast hkl.symm F]
    simp only [sumVecs]
    rw [sumVecs_append (fun w : Vec (k + l) => F (castVec hkl.symm (consVec false w))),
        sumVecs_append (fun w : Vec (k + l) => F (castVec hkl.symm (consVec true w)))]
    congr 1
    · apply sumVecs_congr; intro u; apply sumVecs_congr; intro v; rw [hstep]
    · apply sumVecs_congr; intro u; apply sumVecs_congr; intro v; rw [hstep]

theorem sumVecs_xor_shift : {n : Nat} → (a : Vec n) → (F : Vec n → Int) →
    sumVecs (fun x => F (xorVec a x)) = sumVecs F
  | 0, a, F => by
    simp only [sumVecs]
    congr 1; funext i; exact Fin.elim0 i
  | n + 1, a, F => by
    simp only [sumVecs]
    have h1 : ∀ (b : Bool) (v : Vec n),
        xorVec a (consVec b v) = consVec (xor (headVec a) b) (xorVec (tailVec a) v) := by
      intro b v
      conv => lhs; rw [← consVec_eta a]
      exact xorVec_cons (headVec a) b (tailVec a) v
    have hf : sumVecs (fun v => F (xorVec a (consVec false v))) =
        sumVecs (fun v => F (consVec (xor (headVec a) false) (xorVec (tailVec a) v))) :=
      sumVecs_congr (fun v => by rw [h1 false v])
    have ht : sumVecs (fun v => F (xorVec a (consVec true v))) =
        sumVecs (fun v => F (consVec (xor (headVec a) true) (xorVec (tailVec a) v))) :=
      sumVecs_congr (fun v => by rw [h1 true v])
    rw [hf, ht,
        sumVecs_xor_shift (tailVec a) (fun v => F (consVec (xor (headVec a) false) v)),
        sumVecs_xor_shift (tailVec a) (fun v => F (consVec (xor (headVec a) true) v))]
    cases headVec a
    · rfl
    · exact Int.add_comm _ _

theorem sumVecs_ite_eq : {n : Nat} → (a : Vec n) → (F : Vec n → Int) →
    sumVecs (fun x => if x = a then F x else 0) = F a
  | 0, a, F => by
    simp only [sumVecs]
    have h : zeroVec 0 = a := by funext i; exact Fin.elim0 i
    rw [if_pos h, h]
  | n + 1, a, F => by
    simp only [sumVecs]
    have hne : ∀ b : Bool, b ≠ headVec a → ∀ v : Vec n, consVec b v ≠ a := by
      intro b hb v heq; apply hb; rw [← heq]; rfl
    have heq : ∀ v : Vec n, (consVec (headVec a) v = a) ↔ (v = tailVec a) := by
      intro v; constructor
      · intro h; rw [← h]; rfl
      · intro h; rw [h, consVec_eta]
    cases ha : headVec a
    · have hfalse : sumVecs (fun v : Vec n => if consVec false v = a then F (consVec false v) else 0) =
          sumVecs (fun v : Vec n => if v = tailVec a then F (consVec false v) else 0) := by
        apply sumVecs_congr; intro v
        have hv : (consVec false v = a) ↔ (v = tailVec a) := by rw [← ha]; exact heq v
        by_cases h : v = tailVec a
        · rw [if_pos (hv.mpr h), if_pos h]
        · rw [if_neg (fun hc => h (hv.mp hc)), if_neg h]
      have htrue : sumVecs (fun v : Vec n => if consVec true v = a then F (consVec true v) else 0) = 0 := by
        have hz : sumVecs (fun v : Vec n => if consVec true v = a then F (consVec true v) else 0) =
            sumVecs (fun _ : Vec n => (0 : Int)) :=
          sumVecs_congr (fun v => if_neg (hne true (by rw [ha]; decide) v))
        rw [hz, sumVecs_zero]
      rw [hfalse, htrue, Int.add_zero, sumVecs_ite_eq (tailVec a) (fun v => F (consVec false v))]
      rw [← ha, consVec_eta]
    · have hfalse : sumVecs (fun v : Vec n => if consVec false v = a then F (consVec false v) else 0) = 0 := by
        have hz : sumVecs (fun v : Vec n => if consVec false v = a then F (consVec false v) else 0) =
            sumVecs (fun _ : Vec n => (0 : Int)) :=
          sumVecs_congr (fun v => if_neg (hne false (by rw [ha]; decide) v))
        rw [hz, sumVecs_zero]
      have htrue : sumVecs (fun v : Vec n => if consVec true v = a then F (consVec true v) else 0) =
          sumVecs (fun v : Vec n => if v = tailVec a then F (consVec true v) else 0) := by
        apply sumVecs_congr; intro v
        have hv : (consVec true v = a) ↔ (v = tailVec a) := by rw [← ha]; exact heq v
        by_cases h : v = tailVec a
        · rw [if_pos (hv.mpr h), if_pos h]
        · rw [if_neg (fun hc => h (hv.mp hc)), if_neg h]
      rw [hfalse, htrue, Int.zero_add, sumVecs_ite_eq (tailVec a) (fun v => F (consVec true v))]
      rw [← ha, consVec_eta]

/-- Any bijection on `Vec n` preserves `sumVecs`. -/
theorem sumVecs_bijection {n : Nat} (T Tinv : Vec n → Vec n)
    (hL : ∀ x, Tinv (T x) = x) (hR : ∀ y, T (Tinv y) = y)
    (F : Vec n → Int) :
    sumVecs (fun x => F (T x)) = sumVecs F := by
  have h1 : sumVecs (fun x => F (T x)) =
      sumVecs (fun x => sumVecs (fun y => if y = T x then F y else 0)) := by
    apply sumVecs_congr; intro x
    rw [sumVecs_ite_eq (T x) F]
  rw [h1, sumVecs_swap]
  apply sumVecs_congr; intro y
  have h2 : sumVecs (fun x => if y = T x then F y else 0) =
      sumVecs (fun x => if x = Tinv y then F y else 0) := by
    apply sumVecs_congr; intro x
    have hiff : (y = T x) ↔ (x = Tinv y) := by
      constructor
      · intro h; rw [h, hL]
      · intro h; rw [h, hR]
    by_cases hx : x = Tinv y
    · rw [if_pos (hiff.mpr hx), if_pos hx]
    · rw [if_neg (fun hc => hx (hiff.mp hc)), if_neg hx]
  rw [h2, sumVecs_ite_eq (Tinv y) (fun _ => F y)]

/-- Character orthogonality on `Vec n`. -/
theorem sumVecs_sign_dot : {n : Nat} → (a : Vec n) →
    sumVecs (fun x => sign (dot a x)) = if a = zeroVec n then (2 : Int) ^ n else 0
  | 0, a => by
    have ha : a = zeroVec 0 := by funext i; exact Fin.elim0 i
    simp [sumVecs, dot, ha]
  | n + 1, a => by
    simp only [sumVecs]
    have hd : ∀ (b : Bool) (v : Vec n),
        sign (dot a (consVec b v)) = sign (headVec a && b) * sign (dot (tailVec a) v) := by
      intro b v
      simp only [dot, headVec_cons, tailVec_cons, sign_xor]
    rw [sumVecs_congr (fun v => hd false v),
        sumVecs_congr (fun v => hd true v),
        sumVecs_mul_left, sumVecs_mul_left, sumVecs_sign_dot (tailVec a)]
    cases ha : headVec a
    · simp only [Bool.false_and, sign_false, Int.one_mul]
      by_cases ht : tailVec a = zeroVec n
      · have haz : a = zeroVec (n + 1) := by
          rw [← consVec_eta a, ha, ht]; funext i; cases i using Fin.cases <;> rfl
        rw [if_pos ht, if_pos haz, Int.pow_succ]; omega
      · have hanz : a ≠ zeroVec (n + 1) := by
          intro h; apply ht; rw [h]; rfl
        rw [if_neg ht, if_neg hanz]; rfl
    · have hanz : a ≠ zeroVec (n + 1) := by
        intro h; have : headVec a = false := by rw [h]; rfl
        rw [ha] at this; cases this
      simp only [Bool.true_and, Bool.and_false, sign_false, sign_true, if_neg hanz]
      omega

theorem sumVecs_sign_dot_ne {n : Nat} {a : Vec n} (hne : a ≠ zeroVec n) :
    sumVecs (fun x => sign (dot a x)) = 0 := by
  rw [sumVecs_sign_dot, if_neg hne]

/-! ### Walsh Transform, Parseval, and Poisson Summation -/

def walsh {n : Nat} (F : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun x => F x * sign (dot a x))

def walshBool {n : Nat} (f : Vec n → Bool) (a : Vec n) : Int :=
  walsh (fun x => sign (f x)) a

def hammingWeight {n : Nat} (f : Vec n → Bool) : Int :=
  sumVecs (fun x => if f x then 1 else 0)

def hammingDist {n : Nat} (f g : Vec n → Bool) : Int :=
  sumVecs (fun x => if f x != g x then 1 else 0)

def affine {n : Nat} (a : Vec n) (c : Bool) : Vec n → Bool :=
  fun x => xor (dot a x) c

def isBalanced (n : Nat) (f : Vec n → Bool) : Prop :=
  walshBool f (zeroVec n) = 0

def isBent (m : Nat) (b : Vec (2 * m) → Bool) : Prop :=
  ∀ a : Vec (2 * m), walshBool b a * walshBool b a = (2 : Int) ^ (2 * m)

def hasNonlinearityAtLeast (n : Nat) (f : Vec n → Bool) (d : Int) : Prop :=
  ∀ (a : Vec n) (c : Bool), d ≤ hammingDist f (affine a c)

theorem walshBool_eq_sub_dist {n : Nat} (f : Vec n → Bool) (a : Vec n) :
    walshBool f a = (2 : Int) ^ n - 2 * hammingDist f (affine a false) := by
  unfold walshBool walsh hammingDist affine
  have h : (2 : Int) ^ n - 2 * sumVecs (fun x => if f x != xor (dot a x) false then 1 else 0) =
      sumVecs (fun x => (1 : Int) - 2 * (if f x != xor (dot a x) false then 1 else 0)) := by
    rw [sumVecs_sub, sumVecs_const, Int.mul_one, sumVecs_mul_left]
  rw [h]
  apply sumVecs_congr; intro x; dsimp only
  cases f x <;> cases dot a x <;> decide

theorem walshBool_eq_sub_dist_true {n : Nat} (f : Vec n → Bool) (a : Vec n) :
    -walshBool f a = (2 : Int) ^ n - 2 * hammingDist f (affine a true) := by
  unfold walshBool walsh hammingDist affine
  rw [← sumVecs_neg]
  have h : (2 : Int) ^ n - 2 * sumVecs (fun x => if f x != xor (dot a x) true then 1 else 0) =
      sumVecs (fun x => (1 : Int) - 2 * (if f x != xor (dot a x) true then 1 else 0)) := by
    rw [sumVecs_sub, sumVecs_const, Int.mul_one, sumVecs_mul_left]
  rw [h]
  apply sumVecs_congr; intro x; dsimp only
  cases f x <;> cases dot a x <;> decide

theorem walshBool_zero_eq_sub_weight {n : Nat} (f : Vec n → Bool) :
    walshBool f (zeroVec n) = (2 : Int) ^ n - 2 * hammingWeight f := by
  rw [walshBool_eq_sub_dist]
  congr 1; congr 1
  unfold hammingDist hammingWeight affine
  apply sumVecs_congr; intro x
  rw [dot_zero_left]
  cases f x <;> rfl

theorem abs_walshBool_le_of_nl {n : Nat} (f : Vec n → Bool) (d M : Int)
    (hnl : hasNonlinearityAtLeast n f d) (hM : (2 : Int) ^ n - 2 * d = M) :
    ∀ a : Vec n, -M ≤ walshBool f a ∧ walshBool f a ≤ M := by
  intro a
  have h0 := hnl a false
  have h1 := hnl a true
  have hw0 := walshBool_eq_sub_dist f a
  have hw1 := walshBool_eq_sub_dist_true f a
  omega

/-- Four divides every Walsh coefficient of a balanced Boolean function (for `n ≥ 2`). -/
theorem four_dvd_walshBool_of_balanced {n : Nat} (hn : 2 ≤ n) (f : Vec n → Bool)
    (hbal : isBalanced n f) (a : Vec n) : (4 : Int) ∣ walshBool f a := by
  have hdecomp : walshBool f a =
      walshBool f (zeroVec n) -
      2 * sumVecs (fun x => if dot a x then (1 : Int) else 0) +
      4 * sumVecs (fun x => if f x && dot a x then (1 : Int) else 0) := by
    unfold walshBool walsh
    rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_sub, ← sumVecs_add]
    apply sumVecs_congr; intro x; dsimp only
    rw [dot_zero_left]
    cases f x <;> cases dot a x <;> decide
  rw [hdecomp, hbal, Int.zero_sub]
  have hdot_sum : 2 * sumVecs (fun x => if dot a x then (1 : Int) else 0) =
      (2 : Int) ^ n - sumVecs (fun x => sign (dot a x)) := by
    have h1 : (2 : Int) ^ n - sumVecs (fun x => sign (dot a x)) =
        sumVecs (fun x => 1 - sign (dot a x)) := by
      rw [sumVecs_sub, sumVecs_const, Int.mul_one]
    rw [h1, ← sumVecs_mul_left]
    apply sumVecs_congr; intro x; dsimp only
    cases dot a x <;> decide
  rw [hdot_sum, sumVecs_sign_dot]
  have h4_pow : (4 : Int) ∣ (2 : Int) ^ n := by
    have he : n = (n - 2) + 2 := by omega
    rw [he, int_pow_add]
    exact ⟨(2 : Int) ^ (n - 2), by rw [Int.mul_comm]; rfl⟩
  by_cases ha : a = zeroVec n
  · rw [if_pos ha]
    exact ⟨sumVecs (fun x => if f x && dot a x then (1 : Int) else 0), by omega⟩
  · rw [if_neg ha, Int.sub_zero]
    obtain ⟨q, hq⟩ := h4_pow
    exact ⟨-q + sumVecs (fun x => if f x && dot a x then (1 : Int) else 0), by omega⟩

/-- General Parseval identity for `F : Vec n → Int`. -/
theorem parseval_int {n : Nat} (F : Vec n → Int) :
    sumVecs (fun a => walsh F a * walsh F a) = (2 : Int) ^ n * sumVecs (fun x => F x * F x) := by
  have h1 : sumVecs (fun a => walsh F a * walsh F a) =
      sumVecs (fun a => sumVecs (fun x => sumVecs (fun y => F x * F y * sign (dot a (xorVec x y))))) := by
    apply sumVecs_congr; intro a
    unfold walsh
    rw [← sumVecs_mul_right]
    apply sumVecs_congr; intro x
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro y
    rw [dot_xor_right, sign_xor]
    rw [Int.mul_assoc, ← Int.mul_assoc (sign (dot a x)), Int.mul_comm (sign (dot a x)) (F y),
        Int.mul_assoc (F y), ← Int.mul_assoc (F x)]
  rw [h1, sumVecs_swap]
  have h2 : sumVecs (fun x => sumVecs (fun a => sumVecs (fun y => F x * F y * sign (dot a (xorVec x y))))) =
      sumVecs (fun x => sumVecs (fun y => F x * F y * sumVecs (fun a => sign (dot (xorVec x y) a)))) := by
    apply sumVecs_congr; intro x
    rw [sumVecs_swap]
    apply sumVecs_congr; intro y
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro a
    rw [dot_comm]
  rw [h2, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x
  have h3 : sumVecs (fun y => F x * F y * sumVecs (fun a => sign (dot (xorVec x y) a))) =
      sumVecs (fun y => if y = x then (2 : Int) ^ n * (F x * F y) else 0) := by
    apply sumVecs_congr; intro y
    rw [sumVecs_sign_dot]
    by_cases hy : y = x
    · have hz : xorVec x y = zeroVec n := by rw [hy, xorVec_self]
      rw [if_pos hz, if_pos hy, Int.mul_comm]
    · have hnz : xorVec x y ≠ zeroVec n := by
        intro hc; apply hy
        have h' := congrArg (xorVec x) hc
        rw [xorVec_involutive, xorVec_zero_right] at h'
        exact h'
      rw [if_neg hnz, if_neg hy, Int.mul_zero]
  rw [h3, sumVecs_ite_eq x (fun y => (2 : Int) ^ n * (F x * F y))]

theorem parseval_bool {n : Nat} (f : Vec n → Bool) :
    sumVecs (fun a => walshBool f a * walshBool f a) = (2 : Int) ^ (2 * n) := by
  unfold walshBool
  rw [parseval_int]
  have hsq : sumVecs (fun x : Vec n => sign (f x) * sign (f x)) = (2 : Int) ^ n := by
    have hc : sumVecs (fun x : Vec n => sign (f x) * sign (f x)) = sumVecs (fun _ : Vec n => (1 : Int)) :=
      sumVecs_congr (fun x => sign_sq (f x))
    rw [hc, sumVecs_const, Int.mul_one]
  rw [hsq, ← int_pow_add]
  congr 1; omega

theorem parseval_sub_bool {n : Nat} (f g : Vec n → Bool) :
    sumVecs (fun a => (walshBool f a - walshBool g a) * (walshBool f a - walshBool g a)) =
    (2 : Int) ^ n * (4 * hammingDist f g) := by
  have hw : ∀ a : Vec n, walshBool f a - walshBool g a = walsh (fun x => sign (f x) - sign (g x)) a := by
    intro a; unfold walshBool walsh
    rw [← sumVecs_sub]
    apply sumVecs_congr; intro x
    rw [Int.sub_mul]
  rw [sumVecs_congr (fun a => by rw [hw a]), parseval_int]
  congr 1
  unfold hammingDist
  rw [← sumVecs_mul_left]
  apply sumVecs_congr; intro x
  cases f x <;> cases g x <;> decide

/-- Exact Poisson Summation on any coordinate flat `{appendVec (zeroVec k) y | y : Vec l}`! -/
theorem poisson_flat {k l : Nat} (F : Vec (k + l) → Int) (a1 : Vec k) (a2 : Vec l) :
    sumVecs (fun c1 : Vec k => walsh F (appendVec (xorVec a1 c1) a2)) =
    (2 : Int) ^ k * walsh (fun y : Vec l => F (appendVec (zeroVec k) y)) a2 := by
  unfold walsh
  have h1 : sumVecs (fun c1 : Vec k => sumVecs (fun x : Vec (k + l) => F x * sign (dot (appendVec (xorVec a1 c1) a2) x))) =
      sumVecs (fun c1 : Vec k => sumVecs (fun u : Vec k => sumVecs (fun v : Vec l =>
        (F (appendVec u v) * sign (dot a2 v)) * sign (dot (xorVec a1 c1) u)))) := by
    apply sumVecs_congr; intro c1
    rw [sumVecs_append]
    apply sumVecs_congr; intro u
    apply sumVecs_congr; intro v
    rw [dot_append, sign_xor, Int.mul_comm (sign (dot (xorVec a1 c1) u)), ← Int.mul_assoc]
  rw [h1, sumVecs_swap]
  have h2 : sumVecs (fun u : Vec k => sumVecs (fun c1 : Vec k => sumVecs (fun v : Vec l =>
        (F (appendVec u v) * sign (dot a2 v)) * sign (dot (xorVec a1 c1) u)))) =
      sumVecs (fun u : Vec k => sumVecs (fun v : Vec l =>
        (F (appendVec u v) * sign (dot a2 v)) * sumVecs (fun c1 : Vec k => sign (dot (xorVec a1 c1) u)))) := by
    apply sumVecs_congr; intro u
    rw [sumVecs_swap]
    apply sumVecs_congr; intro v
    rw [← sumVecs_mul_left]
  rw [h2]
  have h3 : sumVecs (fun u : Vec k => sumVecs (fun v : Vec l =>
        (F (appendVec u v) * sign (dot a2 v)) * sumVecs (fun c1 : Vec k => sign (dot (xorVec a1 c1) u)))) =
      sumVecs (fun u : Vec k => if u = zeroVec k then
        (2 : Int) ^ k * sumVecs (fun v : Vec l => F (appendVec u v) * sign (dot a2 v)) else 0) := by
    apply sumVecs_congr; intro u
    have hc : sumVecs (fun c1 : Vec k => sign (dot (xorVec a1 c1) u)) =
        sumVecs (fun c1 : Vec k => sign (dot u c1)) := by
      have hcomm : sumVecs (fun c1 : Vec k => sign (dot (xorVec a1 c1) u)) =
          sumVecs (fun c1 : Vec k => sign (dot u (xorVec a1 c1))) :=
        sumVecs_congr (fun c1 => by rw [dot_comm])
      rw [hcomm, sumVecs_xor_shift a1 (fun c1 => sign (dot u c1))]
    rw [hc, sumVecs_sign_dot]
    by_cases hu : u = zeroVec k
    · rw [if_pos hu, if_pos hu, sumVecs_mul_right, Int.mul_comm]
    · rw [if_neg hu, if_neg hu]
      have hz : sumVecs (fun v : Vec l => F (appendVec u v) * sign (dot a2 v) * 0) =
          sumVecs (fun _ : Vec l => (0 : Int)) :=
        sumVecs_congr (fun v => Int.mul_zero _)
      rw [hz, sumVecs_zero]
  rw [h3, sumVecs_ite_eq (zeroVec k) (fun u => (2 : Int) ^ k * sumVecs (fun v : Vec l => F (appendVec u v) * sign (dot a2 v)))]

/-! ## Section 2: Full Affine Invariance (Arbitrary Affine Flats `V`) -/

/-- An invertible affine map `T(x) = lin(x) ⊕ shift` on `F_2^n`. -/
structure AffineEquiv (n : Nat) where
  lin       : Vec n → Vec n
  linInv    : Vec n → Vec n
  lin_xor   : ∀ x y, lin (xorVec x y) = xorVec (lin x) (lin y)
  left_inv  : ∀ x, linInv (lin x) = x
  right_inv : ∀ x, lin (linInv x) = x
  shift     : Vec n

def AffineEquiv.apply {n : Nat} (T : AffineEquiv n) (x : Vec n) : Vec n :=
  xorVec (T.lin x) T.shift

def AffineEquiv.applyInv {n : Nat} (T : AffineEquiv n) (y : Vec n) : Vec n :=
  T.linInv (xorVec y T.shift)

theorem AffineEquiv.apply_left_inv {n : Nat} (T : AffineEquiv n) (x : Vec n) :
    T.applyInv (T.apply x) = x := by
  unfold apply applyInv
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right, T.left_inv]

theorem AffineEquiv.apply_right_inv {n : Nat} (T : AffineEquiv n) (y : Vec n) :
    T.apply (T.applyInv y) = y := by
  unfold apply applyInv
  rw [T.right_inv, xorVec_assoc, xorVec_self, xorVec_zero_right]

theorem AffineEquiv.lin_zero {n : Nat} (T : AffineEquiv n) :
    T.lin (zeroVec n) = zeroVec n := by
  have h := T.lin_xor (zeroVec n) (zeroVec n)
  rw [xorVec_self, xorVec_self] at h
  exact h

/-- Transpose of `T.lin`: `dot a (T.lin x) = dot (T.linT a) x`. -/
def AffineEquiv.linT {n : Nat} (T : AffineEquiv n) (a : Vec n) : Vec n :=
  fun i => dot a (T.lin (basisVec i))

/-- Inverse transpose: `dot a (T.linInv x) = dot (T.linTInv a) x`. -/
def AffineEquiv.linTInv {n : Nat} (T : AffineEquiv n) (a : Vec n) : Vec n :=
  fun i => dot a (T.linInv (basisVec i))

theorem vec_decomp_basis : {n : Nat} → (F : Vec n → Bool) →
    (∀ x y, F (xorVec x y) = xor (F x) (F y)) →
    ∀ x : Vec n, F x = dot (fun i => F (basisVec i)) x
  | 0, F, hxor, x => by
    have h0 : F (zeroVec 0) = false := by
      have h := hxor (zeroVec 0) (zeroVec 0)
      rw [xorVec_self] at h
      cases hF : F (zeroVec 0) <;> simp [hF] at h <;> rfl
    have hx : x = zeroVec 0 := by funext i; exact Fin.elim0 i
    rw [hx, h0]; rfl
  | n + 1, F, hxor, x => by
    let F' : Vec n → Bool := fun v => F (consVec false v)
    have hxor' : ∀ u v : Vec n, F' (xorVec u v) = xor (F' u) (F' v) := by
      intro u v
      show F (consVec false (xorVec u v)) = xor (F (consVec false u)) (F (consVec false v))
      have hc : consVec false (xorVec u v) = xorVec (consVec false u) (consVec false v) := by
        rw [xorVec_cons]; rfl
      rw [hc, hxor]
    have hx_split : x = xorVec (if headVec x then basisVec (0 : Fin (n + 1)) else zeroVec (n + 1))
        (consVec false (tailVec x)) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [xorVec, consVec, Fin.cases_zero, basisVec, zeroVec]
        cases hx0 : headVec x <;> simp [headVec] at hx0 ⊢ <;> exact hx0
      | succ j =>
        have hne : j.succ ≠ (0 : Fin (n + 1)) := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        simp only [xorVec, consVec, Fin.cases_succ, tailVec]
        cases headVec x
        · simp [zeroVec]
        · simp [basisVec, hne]
    have hF0 : F (zeroVec (n + 1)) = false := by
      have h := hxor (zeroVec (n + 1)) (zeroVec (n + 1))
      rw [xorVec_self] at h
      cases hF : F (zeroVec (n + 1)) <;> simp [hF] at h <;> rfl
    conv => lhs; rw [hx_split]
    rw [hxor]
    have htail : F (consVec false (tailVec x)) = dot (fun j : Fin n => F (basisVec j.succ)) (tailVec x) := by
      have ih := vec_decomp_basis F' hxor' (tailVec x)
      have hb : (fun j : Fin n => F' (basisVec j)) = (fun j : Fin n => F (basisVec j.succ)) := by
        funext j
        show F (consVec false (basisVec j)) = F (basisVec j.succ)
        congr 1; funext i
        cases i using Fin.cases with
        | zero =>
          have hne : (0 : Fin (n + 1)) ≠ j.succ := by
            intro h; have hv := congrArg Fin.val h; simp at hv
          simp [consVec, basisVec, hne]
        | succ k => simp [consVec, basisVec, Fin.succ_inj]
      rw [hb] at ih
      exact ih
    rw [htail]
    simp only [dot]
    have hhead : headVec (fun i : Fin (n + 1) => F (basisVec i)) = F (basisVec (0 : Fin (n + 1))) := rfl
    have htailv : tailVec (fun i : Fin (n + 1) => F (basisVec i)) = (fun j : Fin n => F (basisVec j.succ)) := rfl
    rw [hhead, htailv]
    cases headVec x
    · simp [hF0]
    · simp

theorem AffineEquiv.dot_lin {n : Nat} (T : AffineEquiv n) (a x : Vec n) :
    dot a (T.lin x) = dot (T.linT a) x := by
  apply vec_decomp_basis (fun v => dot a (T.lin v))
  intro u v
  rw [T.lin_xor, dot_xor_right]

theorem AffineEquiv.linInv_xor {n : Nat} (T : AffineEquiv n) (x y : Vec n) :
    T.linInv (xorVec x y) = xorVec (T.linInv x) (T.linInv y) := by
  have h := congrArg T.linInv (T.lin_xor (T.linInv x) (T.linInv y))
  rw [T.left_inv, T.right_inv, T.right_inv] at h
  exact h.symm

theorem AffineEquiv.dot_linInv {n : Nat} (T : AffineEquiv n) (a x : Vec n) :
    dot a (T.linInv x) = dot (T.linTInv a) x := by
  apply vec_decomp_basis (fun v => dot a (T.linInv v))
  intro u v
  rw [T.linInv_xor, dot_xor_right]

theorem AffineEquiv.linT_left_inv {n : Nat} (T : AffineEquiv n) (a : Vec n) :
    T.linTInv (T.linT a) = a := by
  funext i
  rw [← dot_basis_left i (T.linTInv (T.linT a)), dot_comm, ← T.dot_linInv, ← T.dot_lin,
      T.right_inv, dot_comm, dot_basis_left]

theorem AffineEquiv.linT_right_inv {n : Nat} (T : AffineEquiv n) (a : Vec n) :
    T.linT (T.linTInv a) = a := by
  funext i
  rw [← dot_basis_left i (T.linT (T.linTInv a)), dot_comm, ← T.dot_lin, ← T.dot_linInv,
      T.left_inv, dot_comm, dot_basis_left]

/-- Exact Walsh spectrum identity under any invertible affine change of variables `f ∘ T`. -/
theorem walshBool_comp_affine {n : Nat} (T : AffineEquiv n) (f : Vec n → Bool) (a : Vec n) :
    walshBool (fun x => f (T.apply x)) a =
    sign (dot (T.linTInv a) T.shift) * walshBool f (T.linTInv a) := by
  unfold walshBool walsh
  rw [← sumVecs_mul_left]
  have h1 : sumVecs (fun x => sign (f (T.apply x)) * sign (dot a x)) =
      sumVecs (fun x => sign (dot (T.linTInv a) T.shift) *
        (sign (f (T.apply x)) * sign (dot (T.linTInv a) (T.apply x)))) := by
    apply sumVecs_congr; intro x
    unfold AffineEquiv.apply
    have hdot : dot (T.linTInv a) (T.lin x) = dot a x := by
      rw [T.dot_lin, T.linT_right_inv]
    rw [dot_xor_right, hdot, sign_xor]
    rw [← Int.mul_assoc, Int.mul_comm (sign (dot (T.linTInv a) T.shift)) (sign (f (xorVec (T.lin x) T.shift))),
        Int.mul_assoc, ← Int.mul_assoc (sign (dot (T.linTInv a) T.shift)),
        Int.mul_comm (sign (dot (T.linTInv a) T.shift)) (sign (dot a x)),
        Int.mul_assoc, sign_sq, Int.mul_one]
  rw [h1]
  exact sumVecs_bijection T.apply T.applyInv T.apply_left_inv T.apply_right_inv
    (fun y => sign (dot (T.linTInv a) T.shift) * (sign (f y) * sign (dot (T.linTInv a) y)))

theorem isBalanced_comp_affine {n : Nat} (T : AffineEquiv n) (f : Vec n → Bool)
    (hbal : isBalanced n f) : isBalanced n (fun x => f (T.apply x)) := by
  unfold isBalanced at *
  rw [walshBool_comp_affine]
  have hz : T.linTInv (zeroVec n) = zeroVec n := by
    funext i; simp [AffineEquiv.linTInv, dot_zero_left, zeroVec]
  rw [hz, hbal, Int.mul_zero]

theorem isBent_comp_affine {m : Nat} (T : AffineEquiv (2 * m)) (b : Vec (2 * m) → Bool)
    (hbent : isBent m b) : isBent m (fun x => b (T.apply x)) := by
  intro a
  rw [walshBool_comp_affine]
  have hsq : (sign (dot (T.linTInv a) T.shift) * walshBool b (T.linTInv a)) *
      (sign (dot (T.linTInv a) T.shift) * walshBool b (T.linTInv a)) =
      (sign (dot (T.linTInv a) T.shift) * sign (dot (T.linTInv a) T.shift)) *
      (walshBool b (T.linTInv a) * walshBool b (T.linTInv a)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (walshBool b (T.linTInv a)),
        Int.mul_comm (walshBool b (T.linTInv a)), Int.mul_assoc, ← Int.mul_assoc]
  rw [hsq, sign_sq, Int.one_mul, hbent]

theorem walshBool_bound_comp_affine {n : Nat} (T : AffineEquiv n) (f : Vec n → Bool) (M : Int)
    (hbd : ∀ a, -M ≤ walshBool f a ∧ walshBool f a ≤ M) :
    ∀ a, -M ≤ walshBool (fun x => f (T.apply x)) a ∧ walshBool (fun x => f (T.apply x)) a ≤ M := by
  intro a
  rw [walshBool_comp_affine]
  have hb := hbd (T.linTInv a)
  cases dot (T.linTInv a) T.shift <;> simp [sign] <;> omega

/-! ## Section 3: Universal Bent-Dual & Coordinate-Flat Slice Lemmas -/

/-- Dual sign `s_b(a) ∈ {-1, +1}` of a bent function `b : Vec (2*m) → Bool`. -/
def bentSign {m : Nat} (b : Vec (2 * m) → Bool) (a : Vec (2 * m)) : Int :=
  if 0 ≤ walshBool b a then 1 else -1

theorem bentSign_val {m : Nat} {b : Vec (2 * m) → Bool} (hb : isBent m b) (a : Vec (2 * m)) :
    walshBool b a = (2 : Int) ^ m * bentSign b a := by
  have hsq := hb a
  have h2m : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
    rw [← int_pow_add]; congr 1; omega
  rw [h2m] at hsq
  have hdiff : (walshBool b a - (2 : Int) ^ m) * (walshBool b a + (2 : Int) ^ m) = 0 := by
    have hmul : (walshBool b a - (2 : Int) ^ m) * (walshBool b a + (2 : Int) ^ m) =
        walshBool b a * walshBool b a - (2 : Int) ^ m * (2 : Int) ^ m := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm ((2 : Int) ^ m) (walshBool b a)]
      omega
    rw [hmul, hsq]; omega
  have hpos := int_pow_pos m
  have hor : walshBool b a = (2 : Int) ^ m ∨ walshBool b a = -((2 : Int) ^ m) := by
    rcases Int.mul_eq_zero.mp hdiff with h1 | h2
    · left; omega
    · right; omega
  unfold bentSign
  rcases hor with hp | hm
  · rw [hp, if_pos (by omega), Int.mul_one]
  · rw [hm, if_neg (by omega)]; omega

theorem bentSign_cases {m : Nat} (b : Vec (2 * m) → Bool) (a : Vec (2 * m)) :
    bentSign b a = 1 ∨ bentSign b a = -1 := by
  unfold bentSign
  by_cases h : 0 ≤ walshBool b a
  · left; rw [if_pos h]
  · right; rw [if_neg h]

theorem bent_not {m : Nat} {b : Vec (2 * m) → Bool} (hb : isBent m b) :
    isBent m (fun x => !b x) := by
  intro a
  have hw : walshBool (fun x => !b x) a = -walshBool b a := by
    unfold walshBool walsh
    rw [← sumVecs_neg]
    apply sumVecs_congr; intro x; dsimp only
    rw [sign_not, Int.neg_mul]
  rw [hw, Int.neg_mul_neg]
  exact hb a

theorem walshBool_cast {n m : Nat} (h : n = m) (f : Vec m → Bool) (a : Vec n) :
    walshBool (fun x : Vec n => f (castVec h x)) a = walshBool f (castVec h a) := by
  subst h; rfl

/-- If `F : Vec n → Int` takes values in `{-1, +1}` and `sumVecs F < 2^n`, then `∃ x, F x = -1`. -/
theorem exists_neg_one_of_sum_lt {n : Nat} {F : Vec n → Int}
    (hpm : ∀ x, F x = 1 ∨ F x = -1) (hlt : sumVecs F < (2 : Int) ^ n) :
    ∃ x : Vec n, F x = -1 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x, F x = 1 := by
    intro x
    rcases hpm x with h1 | hm1
    · exact h1
    · exact False.elim (hno ⟨x, hm1⟩)
  have hsum : sumVecs F = (2 : Int) ^ n := by
    rw [sumVecs_congr hall, sumVecs_const, Int.mul_one]
  omega

/-- If `F : Vec n → Int` takes values in `{-1, +1}` and `-(2^n) < sumVecs F`, then `∃ x, F x = 1`. -/
theorem exists_pos_one_of_sum_gt {n : Nat} {F : Vec n → Int}
    (hpm : ∀ x, F x = 1 ∨ F x = -1) (hgt : -((2 : Int) ^ n) < sumVecs F) :
    ∃ x : Vec n, F x = 1 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x, F x = -1 := by
    intro x
    rcases hpm x with h1 | hm1
    · exact False.elim (hno ⟨x, h1⟩)
    · exact hm1
  have hsum : sumVecs F = -((2 : Int) ^ n) := by
    rw [sumVecs_congr hall, sumVecs_const]; omega
  omega

/-- If `F : Vec n → Int` takes values in `{-1, +1}`, then `-(2^n) ≤ sumVecs F ≤ 2^n`. -/
theorem sumVecs_pm_bounds {n : Nat} {F : Vec n → Int}
    (hpm : ∀ x, F x = 1 ∨ F x = -1) :
    -((2 : Int) ^ n) ≤ sumVecs F ∧ sumVecs F ≤ (2 : Int) ^ n := by
  constructor
  · have hlo : sumVecs (fun _ : Vec n => (-1 : Int)) ≤ sumVecs F :=
      sumVecs_mono (fun x => by rcases hpm x with h | h <;> omega)
    rw [sumVecs_const] at hlo; omega
  · have hhi : sumVecs F ≤ sumVecs (fun _ : Vec n => (1 : Int)) :=
      sumVecs_mono (fun x => by rcases hpm x with h | h <;> omega)
    rw [sumVecs_const] at hhi; omega

/-- If `β : Vec n → Bool` satisfies `walshBool β (zeroVec n) = 2^n`, then `β x = false` everywhere. -/
theorem bool_false_of_walsh_zero_eq_pow {n : Nat} {β : Vec n → Bool}
    (h : walshBool β (zeroVec n) = (2 : Int) ^ n) : ∀ x : Vec n, β x = false := by
  intro x
  apply Classical.byContradiction
  intro hne
  have htrue : β x = true := by cases hbx : β x <;> simp_all
  have hlt : sumVecs (fun y : Vec n => sign (β y)) < (2 : Int) ^ n := by
    have hsplit : sumVecs (fun y : Vec n => (1 : Int) - sign (β y)) =
        (2 : Int) ^ n - sumVecs (fun y : Vec n => sign (β y)) := by
      rw [sumVecs_sub, sumVecs_const, Int.mul_one]
    have hge2 : (2 : Int) ≤ sumVecs (fun y : Vec n => (1 : Int) - sign (β y)) := by
      have hpoint : ∀ y : Vec n, (if y = x then (2 : Int) else 0) ≤ 1 - sign (β y) := by
        intro y
        by_cases hy : y = x
        · rw [if_pos hy, hy, htrue]; decide
        · rw [if_neg hy]; cases β y <;> decide
      have hm := sumVecs_mono hpoint
      rw [sumVecs_ite_eq x (fun _ => (2 : Int))] at hm
      exact hm
    omega
  have hw : walshBool β (zeroVec n) = sumVecs (fun y : Vec n => sign (β y)) := by
    unfold walshBool walsh
    apply sumVecs_congr; intro y
    rw [dot_zero_left, sign_false, Int.mul_one]
  omega

/-- Poisson summation specialized to a bent function `b` on `Vec (k + l)` with `k + l = 2*m`. -/
theorem poisson_bent_flat {m k l : Nat} (hkl : k + l = 2 * m)
    {b : Vec (2 * m) → Bool} (hb : isBent m b) (a2 : Vec l) :
    (2 : Int) ^ m * sumVecs (fun c1 : Vec k => bentSign b (castVec hkl (appendVec c1 a2))) =
    (2 : Int) ^ k * walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 := by
  let b' : Vec (k + l) → Bool := fun x => b (castVec hkl x)
  have hp := poisson_flat (fun x : Vec (k + l) => sign (b' x)) (zeroVec k) a2
  have hL : sumVecs (fun c1 : Vec k => walsh (fun x : Vec (k + l) => sign (b' x)) (appendVec (xorVec (zeroVec k) c1) a2)) =
      (2 : Int) ^ m * sumVecs (fun c1 : Vec k => bentSign b (castVec hkl (appendVec c1 a2))) := by
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro c1
    rw [xorVec_zero_left]
    change walshBool (fun x : Vec (k + l) => b (castVec hkl x)) (appendVec c1 a2) = _
    rw [walshBool_cast hkl b (appendVec c1 a2)]
    exact bentSign_val hb (castVec hkl (appendVec c1 a2))
  rw [hL] at hp
  exact hp

/-- Bent-slice Walsh bound: for `k ≤ m` and `k + l = 2*m`, `|W_β(a2)| ≤ 2^m`. -/
theorem bent_slice_walsh_le {m k l : Nat} (hkl : k + l = 2 * m)
    {b : Vec (2 * m) → Bool} (hb : isBent m b) (a2 : Vec l) :
    -((2 : Int) ^ m) ≤ walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 ∧
    walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 ≤ (2 : Int) ^ m := by
  have hp := poisson_bent_flat hkl hb a2
  have hpm := sumVecs_pm_bounds (F := fun c1 : Vec k => bentSign b (castVec hkl (appendVec c1 a2)))
    (fun c1 => bentSign_cases b _)
  have hpos_m := int_pow_pos m
  have hpos_k := int_pow_pos k
  have hmul_lo : (2 : Int) ^ m * -((2 : Int) ^ k) ≤ (2 : Int) ^ k *
      walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 := by
    rw [← hp]
    exact Int.mul_le_mul_of_nonneg_left hpm.1 (by omega)
  have hmul_hi : (2 : Int) ^ k *
      walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 ≤
      (2 : Int) ^ m * (2 : Int) ^ k := by
    rw [← hp]
    exact Int.mul_le_mul_of_nonneg_left hpm.2 (by omega)
  constructor
  · have h1 : (2 : Int) ^ k * -((2 : Int) ^ m) ≤ (2 : Int) ^ k *
        walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 := by
      have heq : (2 : Int) ^ k * -((2 : Int) ^ m) = (2 : Int) ^ m * -((2 : Int) ^ k) := by
        rw [Int.mul_neg, Int.mul_neg, Int.mul_comm]
      rw [heq]; exact hmul_lo
    exact Int.le_of_mul_le_mul_left h1 hpos_k
  · have h1 : (2 : Int) ^ k *
        walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 ≤
        (2 : Int) ^ k * (2 : Int) ^ m := by
      rw [Int.mul_comm ((2 : Int) ^ k) ((2 : Int) ^ m)]; exact hmul_hi
    exact Int.le_of_mul_le_mul_left h1 hpos_k

/-- If `|W_β(a2)| < 2^m`, then `bentSign b` attains BOTH `+1` and `-1` on the dual coset `(*, a2)`. -/
theorem bent_slice_both_signs {m k l : Nat} (hkl : k + l = 2 * m)
    {b : Vec (2 * m) → Bool} (hb : isBent m b) (a2 : Vec l)
    (hlo : -((2 : Int) ^ m) < walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2)
    (hhi : walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 < (2 : Int) ^ m) :
    (∃ c1 : Vec k, bentSign b (castVec hkl (appendVec c1 a2)) = 1) ∧
    (∃ c1 : Vec k, bentSign b (castVec hkl (appendVec c1 a2)) = -1) := by
  have hp := poisson_bent_flat hkl hb a2
  have hpos_m := int_pow_pos m
  have hpos_k := int_pow_pos k
  constructor
  · apply exists_pos_one_of_sum_gt (fun c1 => bentSign_cases b _)
    have h1 : (2 : Int) ^ m * -((2 : Int) ^ k) <
        (2 : Int) ^ m * sumVecs (fun c1 : Vec k => bentSign b (castVec hkl (appendVec c1 a2))) := by
      rw [hp]
      have h2 : (2 : Int) ^ k * -((2 : Int) ^ m) < (2 : Int) ^ k *
          walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 :=
        Int.mul_lt_mul_of_pos_left hlo hpos_k
      have heq : (2 : Int) ^ m * -((2 : Int) ^ k) = (2 : Int) ^ k * -((2 : Int) ^ m) := by
        rw [Int.mul_neg, Int.mul_neg, Int.mul_comm]
      rw [heq]; exact h2
    exact Int.lt_of_mul_lt_mul_left h1 (by omega)
  · apply exists_neg_one_of_sum_lt (fun c1 => bentSign_cases b _)
    have h1 : (2 : Int) ^ m * sumVecs (fun c1 : Vec k => bentSign b (castVec hkl (appendVec c1 a2))) <
        (2 : Int) ^ m * (2 : Int) ^ k := by
      rw [hp]
      have h2 : (2 : Int) ^ k *
          walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 <
          (2 : Int) ^ k * (2 : Int) ^ m :=
        Int.mul_lt_mul_of_pos_left hhi hpos_k
      rw [Int.mul_comm ((2 : Int) ^ k) ((2 : Int) ^ m)] at h2
      exact h2
    exact Int.lt_of_mul_lt_mul_left h1 (by omega)

/-- Exact coset Walsh formula when `f` agrees with `b` outside the coordinate flat `u = 0`. -/
theorem flat_modification_walsh {m k l : Nat} (hkl : k + l = 2 * m)
    {b f : Vec (2 * m) → Bool} (hb : isBent m b)
    (hagree : ∀ (u : Vec k) (v : Vec l), u ≠ zeroVec k →
      f (castVec hkl (appendVec u v)) = b (castVec hkl (appendVec u v)))
    (c1 : Vec k) (a2 : Vec l) :
    walshBool f (castVec hkl (appendVec c1 a2)) =
    (2 : Int) ^ m * bentSign b (castVec hkl (appendVec c1 a2)) -
    (walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 -
     walshBool (fun y : Vec l => f (castVec hkl (appendVec (zeroVec k) y))) a2) := by
  have hdiff : walshBool b (castVec hkl (appendVec c1 a2)) - walshBool f (castVec hkl (appendVec c1 a2)) =
      walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) a2 -
      walshBool (fun y : Vec l => f (castVec hkl (appendVec (zeroVec k) y))) a2 := by
    rw [← walshBool_cast hkl b (appendVec c1 a2), ← walshBool_cast hkl f (appendVec c1 a2)]
    unfold walshBool walsh
    rw [← sumVecs_sub, ← sumVecs_sub, sumVecs_append]
    have hinner : sumVecs (fun u : Vec k => sumVecs (fun v : Vec l =>
        sign (b (castVec hkl (appendVec u v))) * sign (dot (appendVec c1 a2) (appendVec u v)) -
        sign (f (castVec hkl (appendVec u v))) * sign (dot (appendVec c1 a2) (appendVec u v)))) =
        sumVecs (fun u : Vec k => if u = zeroVec k then
          sumVecs (fun v : Vec l =>
            sign (b (castVec hkl (appendVec u v))) * sign (dot a2 v) -
            sign (f (castVec hkl (appendVec u v))) * sign (dot a2 v)) else 0) := by
      apply sumVecs_congr; intro u
      by_cases hu : u = zeroVec k
      · rw [if_pos hu]
        apply sumVecs_congr; intro v
        rw [hu, dot_append, dot_zero_right, Bool.false_xor]
      · rw [if_neg hu]
        have hz : sumVecs (fun v : Vec l =>
            sign (b (castVec hkl (appendVec u v))) * sign (dot (appendVec c1 a2) (appendVec u v)) -
            sign (f (castVec hkl (appendVec u v))) * sign (dot (appendVec c1 a2) (appendVec u v))) =
            sumVecs (fun _ : Vec l => (0 : Int)) := by
          apply sumVecs_congr; intro v
          rw [hagree u v hu]; omega
        rw [hz, sumVecs_zero]
    rw [hinner, sumVecs_ite_eq (zeroVec k)]
  rw [bentSign_val hb (castVec hkl (appendVec c1 a2))] at hdiff
  omega

/-- If `f` is balanced, agrees with bent `b` (`W_b(0) = 2^m`) outside the coordinate flat `u = 0`,
    and `|W_f(a)| < 2^(m+1)` everywhere, then:
    1. `W_β(0) = 2^m`, and
    2. `W_g(0) = 0` (`g = f|_V` is forced balanced on `V`!). -/
theorem flat_forces_slice_weight_and_balanced {m k l : Nat} (hkl : k + l = 2 * m)
    {b f : Vec (2 * m) → Bool} (hb : isBent m b) (hb0 : walshBool b (zeroVec (2 * m)) = (2 : Int) ^ m)
    (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec k) (v : Vec l), u ≠ zeroVec k →
      f (castVec hkl (appendVec u v)) = b (castVec hkl (appendVec u v)))
    (hlt : ∀ a : Vec (2 * m), -((2 : Int) ^ (m + 1)) < walshBool f a ∧ walshBool f a < (2 : Int) ^ (m + 1)) :
    walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) (zeroVec l) = (2 : Int) ^ m ∧
    isBalanced l (fun y : Vec l => f (castVec hkl (appendVec (zeroVec k) y))) := by
  have h0cast : castVec hkl (appendVec (zeroVec k) (zeroVec l)) = zeroVec (2 * m) := by
    funext i; simp [castVec, appendVec_zero, zeroVec]
  -- At (0, 0): W_f(0) = 0 and W_b(0) = 2^m => W_β(0) - W_g(0) = 2^m!
  have h0eq := flat_modification_walsh hkl hb hagree (zeroVec k) (zeroVec l)
  rw [h0cast, hbal] at h0eq
  have hsb0 : bentSign b (zeroVec (2 * m)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by have := int_pow_pos m; omega)]
  rw [hsb0, Int.mul_one] at h0eq
  -- So W_β(0) - W_g(0) = 2^m!
  -- Now for EVERY c1 : Vec k, W_f(c1, 0) = 2^m * sb(c1, 0) - 2^m!
  -- If sb(c1, 0) = -1, then W_f(c1, 0) = -2^(m+1), contradicting hlt!
  have hall_pos : ∀ c1 : Vec k, bentSign b (castVec hkl (appendVec c1 (zeroVec l))) = 1 := by
    intro c1
    rcases bentSign_cases b (castVec hkl (appendVec c1 (zeroVec l))) with h1 | hm1
    · exact h1
    · have hc := flat_modification_walsh hkl hb hagree c1 (zeroVec l)
      rw [hm1] at hc
      have hcap := hlt (castVec hkl (appendVec c1 (zeroVec l)))
      have hp2 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
      omega
  have hp := poisson_bent_flat hkl hb (zeroVec l)
  rw [sumVecs_congr hall_pos, sumVecs_const, Int.mul_one] at hp
  have hpos_k := int_pow_pos k
  have hβ0 : walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) (zeroVec l) = (2 : Int) ^ m := by
    have h1 : (2 : Int) ^ k * walshBool (fun y : Vec l => b (castVec hkl (appendVec (zeroVec k) y))) (zeroVec l) =
        (2 : Int) ^ k * (2 : Int) ^ m := by
      rw [← hp, Int.mul_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) h1
  exact ⟨hβ0, by unfold isBalanced; omega⟩



/-! ## Part I: Universal All-`d` Fourier `L₁` Bound & Subspace `(m+d)`-Flat Rigidity -/

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_eq_of_nonneg {x : Int} (h : 0 ≤ x) : absInt x = x := by
  unfold absInt; rw [if_pos h]

theorem absInt_eq_of_nonpos {x : Int} (h : x ≤ 0) : absInt x = -x := by
  unfold absInt; by_cases h0 : 0 ≤ x
  · rw [if_pos h0]; omega
  · rw [if_neg h0]

theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by
  unfold absInt; split <;> split <;> omega

theorem le_absInt (x : Int) : x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem neg_le_absInt (x : Int) : -x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem mul_le_mul_absInt {a b M : Int} (ha : -M ≤ a ∧ a ≤ M) :
    a * b ≤ M * absInt b := by
  unfold absInt
  split
  · have h : 0 ≤ (M - a) * b := Int.mul_nonneg (by omega) (by assumption)
    rw [Int.sub_mul] at h; omega
  · have h : 0 ≤ (M + a) * (-b) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.add_mul, Int.mul_neg a b] at h; omega

theorem mul_absInt_eq_sq (x : Int) : absInt x * absInt x = x * x := by
  unfold absInt; split
  · rfl
  · exact Int.neg_mul_neg x x

theorem sq_le_mul_absInt {x B : Int} (hx : -B ≤ x ∧ x ≤ B) :
    x * x ≤ B * absInt x := by
  rw [← mul_absInt_eq_sq]
  have h1 : absInt x ≤ B := by unfold absInt; split <;> omega
  have h2 : 0 ≤ absInt x := absInt_nonneg x
  have h3 : 0 ≤ (B - absInt x) * absInt x := Int.mul_nonneg (by omega) h2
  rw [Int.sub_mul] at h3; omega

/-! ### Integer Range Summation & Exact Quadratic Majorization for All `d ≥ 1` -/

def sumRange : Int → Nat → (Int → Int) → Int
  | _, 0, _ => 0
  | a, n + 1, f => f a + sumRange (a + 1) n f


/-- Exact Walsh inversion on `Vec n`: `∑_a W_F(a) * (-1)^(a · u) = 2^n * F(u)`. -/
theorem walsh_involution {n : Nat} (F : Vec n → Int) (u : Vec n) :
    sumVecs (fun a : Vec n => walsh F a * sign (dot a u)) = (2 : Int) ^ n * F u := by
  unfold walsh
  have h1 : sumVecs (fun a : Vec n => sumVecs (fun x => F x * sign (dot a x)) * sign (dot a u)) =
      sumVecs (fun a : Vec n => sumVecs (fun x => F x * (sign (dot a x) * sign (dot a u)))) := by
    apply sumVecs_congr; intro a
    rw [← sumVecs_mul_right]
    apply sumVecs_congr; intro x; rw [Int.mul_assoc]
  rw [h1, sumVecs_swap]
  have h2 : sumVecs (fun x : Vec n => sumVecs (fun a : Vec n => F x * (sign (dot a x) * sign (dot a u)))) =
      sumVecs (fun x : Vec n => if x = u then (2 : Int) ^ n * F x else 0) := by
    apply sumVecs_congr; intro x
    rw [sumVecs_mul_left]
    have hdot : sumVecs (fun a : Vec n => sign (dot a x) * sign (dot a u)) =
        sumVecs (fun a : Vec n => sign (dot (xorVec x u) a)) := by
      apply sumVecs_congr; intro a
      rw [← sign_xor, ← dot_xor_right, dot_comm]
    rw [hdot, sumVecs_sign_dot (xorVec x u)]
    by_cases hx : x = u
    · have hxu : xorVec x u = zeroVec n := by rw [hx, xorVec_self]
      rw [if_pos hxu, if_pos hx, Int.mul_comm]
    · have hxu : xorVec x u ≠ zeroVec n := by
        intro h; apply hx
        have := congrArg (xorVec x) h
        rw [xorVec_involutive, xorVec_zero_right] at this
        exact this.symm
      rw [if_neg hxu, if_neg hx, Int.mul_zero]
  rw [h2, sumVecs_ite_eq u]

/-- Bent-dual Walsh identity: `∑_a s_b(a) * (-1)^(a · u) = 2^d * sign(b u)`. -/
theorem bentSign_walsh {d : Nat} {b : Vec (2 * d) → Bool} (hb : isBent d b) (u : Vec (2 * d)) :
    sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u)) = (2 : Int) ^ d * sign (b u) := by
  have hpos := int_pow_pos d
  have hinv := walsh_involution (fun x : Vec (2 * d) => sign (b x)) u
  have hL : (2 : Int) ^ d * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u)) =
      sumVecs (fun a : Vec (2 * d) => walshBool b a * sign (dot a u)) := by
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro a
    rw [bentSign_val hb a, Int.mul_assoc]
  have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
    have he : 2 * d = d + d := by omega
    rw [he, int_pow_add]
  have heq : (2 : Int) ^ d * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u)) =
      (2 : Int) ^ d * ((2 : Int) ^ d * sign (b u)) := by
    rw [hL]
    change sumVecs (fun a : Vec (2 * d) => walsh (fun x => sign (b x)) a * sign (dot a u)) = _
    rw [hinv, h2d, Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_left (by omega) heq

/-- Existence of a global maximizer of any `F : Vec n → Int`. -/
theorem exists_argmax_vec : {n : Nat} → (F : Vec n → Int) → ∃ u0 : Vec n, ∀ u : Vec n, F u ≤ F u0
  | 0, F => ⟨zeroVec 0, fun u => by
      have hu : u = zeroVec 0 := by funext i; exact Fin.elim0 i
      rw [hu]; omega⟩
  | n + 1, F => by
    obtain ⟨uF, huF⟩ := exists_argmax_vec (fun v : Vec n => F (consVec false v))
    obtain ⟨uT, huT⟩ := exists_argmax_vec (fun v : Vec n => F (consVec true v))
    by_cases h : F (consVec false uF) ≥ F (consVec true uT)
    · refine ⟨consVec false uF, fun u => ?_⟩
      rw [← consVec_eta u]
      cases headVec u
      · exact huF (tailVec u)
      · have ht := huT (tailVec u); omega
    · refine ⟨consVec true uT, fun u => ?_⟩
      rw [← consVec_eta u]
      cases headVec u
      · have hf := huF (tailVec u); omega
      · exact huT (tailVec u)

/-- Existence of a maximizer over any nonempty predicate `P : Vec n → Prop`. -/
theorem exists_argmax_vec_pred {n : Nat} (F : Vec n → Int) (P : Vec n → Prop)
    (hne : ∃ w : Vec n, P w) :
    ∃ u0 : Vec n, P u0 ∧ ∀ u : Vec n, P u → F u ≤ F u0 := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨umin, hmin⟩ := exists_argmax_vec (fun u => -F u)
  let floorVal : Int := F umin - 1
  obtain ⟨u0, hu0⟩ := exists_argmax_vec (fun u => if P u then F u else floorVal)
  have hP0 : P u0 := by
    apply Classical.byContradiction; intro hno
    have h1 := hu0 w
    rw [if_pos hw, if_neg hno] at h1
    have h2 := hmin w
    dsimp [floorVal] at h1
    omega
  refine ⟨u0, hP0, fun u hu => ?_⟩
  have h1 := hu0 u
  rw [if_pos hu, if_pos hP0] at h1
  exact h1

/-- Bent-Cone inner product identity:
    if `q` is supported on `B_+ = {u : b u = false}` with `∑ q = S`, then
    `∑_a s_b(a) * W_q(a) = 2^d * S`. -/
theorem bent_cone_dual_sum {d : Nat} {b : Vec (2 * d) → Bool} (hb : isBent d b)
    {q : Vec (2 * d) → Int} {S : Int}
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S) :
    sumVecs (fun a : Vec (2 * d) => bentSign b a * walsh q a) = (2 : Int) ^ d * S := by
  unfold walsh
  have h1 : sumVecs (fun a : Vec (2 * d) => bentSign b a * sumVecs (fun u => q u * sign (dot a u))) =
      sumVecs (fun a : Vec (2 * d) => sumVecs (fun u => q u * (bentSign b a * sign (dot a u)))) := by
    apply sumVecs_congr; intro a
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro u
    rw [Int.mul_left_comm]
  rw [h1, sumVecs_swap]
  have h2 : sumVecs (fun u : Vec (2 * d) => sumVecs (fun a : Vec (2 * d) => q u * (bentSign b a * sign (dot a u)))) =
      sumVecs (fun u : Vec (2 * d) => (2 : Int) ^ d * q u) := by
    apply sumVecs_congr; intro u
    rw [sumVecs_mul_left, bentSign_walsh hb u]
    cases hbu : b u
    · rw [sign_false, Int.mul_one, Int.mul_comm]
    · rw [hsupp u hbu, Int.zero_mul, Int.mul_zero]
  rw [h2, sumVecs_mul_left, hsum]

/-- Bent-Cone shifted dual upper bound:
    for ANY `q ≥ 0` with `∑ q = S` and ANY shift `v : Vec (2*d)`,
    `∑_a (-1)^(a · v) * s_b(a) * W_q(a) ≤ 2^d * S`. -/
theorem bent_cone_shifted_dual_le {d : Nat} {b : Vec (2 * d) → Bool} (hb : isBent d b)
    {q : Vec (2 * d) → Int} {S : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u) (hsum : sumVecs q = S) (v : Vec (2 * d)) :
    sumVecs (fun a : Vec (2 * d) => sign (dot a v) * (bentSign b a * walsh q a)) ≤ (2 : Int) ^ d * S := by
  unfold walsh
  have h1 : sumVecs (fun a : Vec (2 * d) => sign (dot a v) * (bentSign b a * sumVecs (fun u => q u * sign (dot a u)))) =
      sumVecs (fun a : Vec (2 * d) => sumVecs (fun u => q u * (bentSign b a * sign (dot a (xorVec u v))))) := by
    apply sumVecs_congr; intro a
    rw [← sumVecs_mul_left, ← sumVecs_mul_left]
    apply sumVecs_congr; intro u
    rw [dot_xor_right, sign_xor]
    have h4 : ∀ x y z w : Int, x * (y * (z * w)) = z * (y * (w * x)) := fun x y z w => by
      rw [Int.mul_left_comm x y, Int.mul_left_comm x z, Int.mul_left_comm y z, Int.mul_comm x w]
    exact h4 (sign (dot a v)) (bentSign b a) (q u) (sign (dot a u))
  rw [h1, sumVecs_swap]
  have h2 : sumVecs (fun u : Vec (2 * d) => sumVecs (fun a : Vec (2 * d) => q u * (bentSign b a * sign (dot a (xorVec u v))))) ≤
      sumVecs (fun u : Vec (2 * d) => (2 : Int) ^ d * q u) := by
    apply sumVecs_mono; intro u
    rw [sumVecs_mul_left, bentSign_walsh hb (xorVec u v)]
    have hpos := int_pow_pos d
    have hqu := hnn u
    cases b (xorVec u v)
    · rw [sign_false, Int.mul_one, Int.mul_comm]; omega
    · rw [sign_true]
      have h3 : q u * ((2 : Int) ^ d * -1) = -((2 : Int) ^ d * q u) := by
        rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_comm]
      have h4 : 0 ≤ (2 : Int) ^ d * q u := Int.mul_nonneg (by omega) hqu
      omega
  rw [sumVecs_mul_left, hsum] at h2
  exact h2

/-- **THEOREM 4 (`bent_cone_pointwise_all_d` — All-`d` Bent-Cone Pointwise Bound):**
    For EVERY `d ≥ 1`, EVERY bent `b : Vec (2*d) → Bool` with `W_b(0) = 2^d`,
    and EVERY Bent-Cone vector `q ≥ 0` supported on `B_+` with `∑ q = S` and
    `s_b(a) * W_q(a) ≥ -E` for all `a ≠ 0`:
    `2^d * q u₀ ≤ S + (2^d - 1) * E` for every `u₀ ∈ B_+`! -/
theorem bent_cone_pointwise_all_d (d : Nat) (_hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a)
    (u0 : Vec (2 * d)) (hu0 : b u0 = false) :
    (2 : Int) ^ d * q u0 ≤ S + ((2 : Int) ^ d - 1) * E := by
  have hpos := int_pow_pos d
  have hsb0 : bentSign b (zeroVec (2 * d)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by omega)]
  have hnonneg : 0 ≤ sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u0)) * (bentSign b a * walsh q a + E)) := by
    apply sumVecs_nonneg; intro a
    by_cases ha : a = zeroVec (2 * d)
    · rw [ha, hsb0, dot_zero_left, sign_false]; simp
    · have hw : 0 ≤ 1 - bentSign b a * sign (dot a u0) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u0 <;> simp [sign]
      exact Int.mul_nonneg hw (by have := hcone a ha; omega)
  have hexp : sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u0)) * (bentSign b a * walsh q a + E)) =
      sumVecs (fun a : Vec (2 * d) => bentSign b a * walsh q a) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u0)) +
      (2 : Int) ^ (2 * d) * E -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u0)) := by
    rw [← sumVecs_mul_left, ← sumVecs_const (n := 2 * d) E, ← sumVecs_sub, ← sumVecs_add, ← sumVecs_sub]
    apply sumVecs_congr; intro a
    rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u0 <;> simp [sign] <;> omega
  rw [hexp, bent_cone_dual_sum hb hsupp hsum, walsh_involution q u0, bentSign_walsh hb u0, hu0, sign_false, Int.mul_one] at hnonneg
  have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
    have he : 2 * d = d + d := by omega
    rw [he, int_pow_add]
  rw [h2d] at hnonneg
  have hmul : (2 : Int) ^ d * ((2 : Int) ^ d * q u0) ≤ (2 : Int) ^ d * (S + ((2 : Int) ^ d - 1) * E) := by
    have h1 : (2 : Int) ^ d * (S + ((2 : Int) ^ d - 1) * E) =
        (2 : Int) ^ d * S + (2 : Int) ^ d * (2 : Int) ^ d * E - E * (2 : Int) ^ d := by
      rw [Int.mul_add, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ d) E]; omega
    have h2 : (2 : Int) ^ d * ((2 : Int) ^ d * q u0) = (2 : Int) ^ d * (2 : Int) ^ d * q u0 :=
      (Int.mul_assoc _ _ _).symm
    rw [h1, h2]; omega
  exact Int.le_of_mul_le_mul_left hmul hpos



/-! ## Part I: All-Rank Non-Subspace `m`-Plateaued `(m+2)`-Flat Rigidity -/

/-- A Boolean function `β : Vec (m + 2) → Bool` is `m`-plateaued if its Walsh transform
    takes values exclusively in `{0, +2^m, -2^m}` (no subspace or support-rank assumption). -/
def isMPlateaued (m : Nat) (β : Vec (m + 2) → Bool) : Prop :=
  ∀ a : Vec (m + 2),
    walshBool β a = 0 ∨ walshBool β a = (2 : Int) ^ m ∨ walshBool β a = -((2 : Int) ^ m)

/-- Normalized Walsh sign `σ_β(a) ∈ {-1, 0, +1}` of an `m`-plateaued function `β`. -/
def platSign (m : Nat) (β : Vec (m + 2) → Bool) (a : Vec (m + 2)) : Int :=
  if walshBool β a = (2 : Int) ^ m then 1
  else if walshBool β a = -((2 : Int) ^ m) then -1
  else 0

theorem platSign_mul {m : Nat} {β : Vec (m + 2) → Bool} (hβ : isMPlateaued m β) (a : Vec (m + 2)) :
    walshBool β a = (2 : Int) ^ m * platSign m β a := by
  have hpos := int_pow_pos m
  unfold platSign
  rcases hβ a with h0 | hp | hm
  · rw [if_neg (by omega), if_neg (by omega), Int.mul_zero]; exact h0
  · rw [if_pos hp, Int.mul_one]; exact hp
  · rw [if_neg (by omega), if_pos hm]; omega

theorem platSign_cases (m : Nat) (β : Vec (m + 2) → Bool) (a : Vec (m + 2)) :
    platSign m β a = 0 ∨ platSign m β a = 1 ∨ platSign m β a = -1 := by
  unfold platSign; split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

theorem platSign_ne_zero_iff {m : Nat} {β : Vec (m + 2) → Bool} (hβ : isMPlateaued m β) (a : Vec (m + 2)) :
    platSign m β a ≠ 0 ↔ walshBool β a ≠ 0 := by
  have hpos := int_pow_pos m
  rw [platSign_mul hβ a]
  rcases platSign_cases m β a with h | h | h <;> rw [h] <;> constructor <;> intro h' <;> omega

/-- Support size identity: for EVERY `m`-plateaued `β : Vec (m+2) → Bool` (ANY support rank!),
    `∑_a (platSign m β a)^2 = 16`. -/
theorem m_plateaued_support_size {m : Nat} {β : Vec (m + 2) → Bool} (hβ : isMPlateaued m β) :
    sumVecs (fun a : Vec (m + 2) => platSign m β a * platSign m β a) = 16 := by
  have hpos := int_pow_pos m
  have hp := parseval_bool β
  have hL : sumVecs (fun a : Vec (m + 2) => walshBool β a * walshBool β a) =
      ((2 : Int) ^ m * (2 : Int) ^ m) * sumVecs (fun a : Vec (m + 2) => platSign m β a * platSign m β a) := by
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro a
    rw [platSign_mul hβ a]
    have h4 : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
      rw [Int.mul_assoc, Int.mul_left_comm y x y, ← Int.mul_assoc]
    exact h4 ((2 : Int) ^ m) (platSign m β a)
  have hR : (2 : Int) ^ (2 * (m + 2)) = ((2 : Int) ^ m * (2 : Int) ^ m) * 16 := by
    have he : 2 * (m + 2) = (m + m) + 4 := by omega
    rw [he, int_pow_add, int_pow_add]
    have h16 : (2 : Int) ^ 4 = 16 := rfl
    rw [h16]
  rw [hL, hR] at hp
  have hpos2 : 0 < (2 : Int) ^ m * (2 : Int) ^ m := Int.mul_pos hpos hpos
  exact Int.eq_of_mul_eq_mul_left (by omega) hp

/-- Exact inverse Fourier identity for `platSign`:
    `∑_a platSign m β a * (-1)^(a · x) = 4 * sign (β x)` for ALL `x : Vec (m+2)`. -/
theorem platSign_walsh {m : Nat} {β : Vec (m + 2) → Bool} (hβ : isMPlateaued m β) (x : Vec (m + 2)) :
    sumVecs (fun a : Vec (m + 2) => platSign m β a * sign (dot a x)) = 4 * sign (β x) := by
  have hpos := int_pow_pos m
  have hinv := walsh_involution (fun y : Vec (m + 2) => sign (β y)) x
  have hL : (2 : Int) ^ m * sumVecs (fun a : Vec (m + 2) => platSign m β a * sign (dot a x)) =
      sumVecs (fun a : Vec (m + 2) => walshBool β a * sign (dot a x)) := by
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro a
    rw [platSign_mul hβ a, Int.mul_assoc]
  have hR : (2 : Int) ^ (m + 2) = (2 : Int) ^ m * 4 := by
    rw [int_pow_add]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4]
  have heq : (2 : Int) ^ m * sumVecs (fun a : Vec (m + 2) => platSign m β a * sign (dot a x)) =
      (2 : Int) ^ m * (4 * sign (β x)) := by
    rw [hL]
    change sumVecs (fun a : Vec (m + 2) => walsh (fun y => sign (β y)) a * sign (dot a x)) = _
    rw [hinv, hR, Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_left (by omega) heq

private theorem sumVecs_dvd_four {n : Nat} {F : Vec n → Int} (h : ∀ a : Vec n, (4 : Int) ∣ F a) :
    (4 : Int) ∣ sumVecs F := by
  induction n with
  | zero =>
    unfold sumVecs; exact h (zeroVec 0)
  | succ k ih =>
    unfold sumVecs
    have h1 := ih (F := fun v => F (consVec false v)) (fun v => h (consVec false v))
    have h2 := ih (F := fun v => F (consVec true v)) (fun v => h (consVec true v))
    obtain ⟨q1, hq1⟩ := h1
    obtain ⟨q2, hq2⟩ := h2
    exact ⟨q1 + q2, by omega⟩

private theorem sumVecs_dvd_two {n : Nat} {F : Vec n → Int} (h : ∀ a : Vec n, (2 : Int) ∣ F a) :
    (2 : Int) ∣ sumVecs F := by
  induction n with
  | zero =>
    unfold sumVecs; exact h (zeroVec 0)
  | succ k ih =>
    unfold sumVecs
    have h1 := ih (F := fun v => F (consVec false v)) (fun v => h (consVec false v))
    have h2 := ih (F := fun v => F (consVec true v)) (fun v => h (consVec true v))
    obtain ⟨q1, hq1⟩ := h1
    obtain ⟨q2, hq2⟩ := h2
    exact ⟨q1 + q2, by omega⟩

/-- **THEOREM 1 (`m_plateaued_sign_sum_mod4` — All-Rank Sign-Sum Congruence Mod 4):**
    For EVERY `m`, EVERY `m`-plateaued `β : Vec (m + 2) → Bool` (ANY support rank, ZERO subspace assumption!),
    and EVERY sign assignment `s : Vec (m + 2) → Int` supported on `supp(W_β)` with `s a ∈ {±1}` on `supp(W_β)`:
    the Fourier polynomial `G_s(x) = ∑_a s(a) * (-1)^(a · x)` is EITHER
    uniformly `≡ 0 (mod 4)` for all `x`, OR uniformly `≡ 2 (mod 4)` for all `x`! -/
theorem m_plateaued_sign_sum_mod4 (m : Nat) {β : Vec (m + 2) → Bool} (hβ : isMPlateaued m β)
    (s : Vec (m + 2) → Int)
    (hs_supp : ∀ a : Vec (m + 2), walshBool β a = 0 → s a = 0)
    (hs_pm : ∀ a : Vec (m + 2), walshBool β a ≠ 0 → s a = 1 ∨ s a = -1) :
    (∀ x : Vec (m + 2), (4 : Int) ∣ sumVecs (fun a : Vec (m + 2) => s a * sign (dot a x))) ∨
    (∀ x : Vec (m + 2), (4 : Int) ∣ (sumVecs (fun a : Vec (m + 2) => s a * sign (dot a x)) - 2)) := by
  have hdiff_even : ∀ a : Vec (m + 2), (2 : Int) ∣ (s a - platSign m β a) := by
    intro a
    by_cases h0 : walshBool β a = 0
    · have hsa := hs_supp a h0
      have hpa : platSign m β a = 0 := by
        apply Classical.byContradiction; intro hne
        exact ((platSign_ne_zero_iff hβ a).mp hne) h0
      rw [hsa, hpa]; exact ⟨0, by omega⟩
    · have hpa : platSign m β a = 1 ∨ platSign m β a = -1 := by
        rcases platSign_cases m β a with h | h | h
        · exfalso; exact ((platSign_ne_zero_iff hβ a).mpr h0) h
        · exact Or.inl h
        · exact Or.inr h
      rcases hs_pm a h0 with h1 | h1 <;> rcases hpa with h2 | h2 <;> rw [h1, h2]
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
      · exact ⟨0, by omega⟩
  have htot_even : (2 : Int) ∣ sumVecs (fun a : Vec (m + 2) => s a - platSign m β a) :=
    sumVecs_dvd_two hdiff_even
  obtain ⟨k, hk⟩ := htot_even
  have hcongr : ∀ x : Vec (m + 2),
      (4 : Int) ∣ (sumVecs (fun a : Vec (m + 2) => s a * sign (dot a x)) - 2 * k) := by
    intro x
    have h4x := platSign_walsh hβ x
    have h4div : (4 : Int) ∣ sumVecs (fun a : Vec (m + 2) => (s a - platSign m β a) * (sign (dot a x) - 1)) := by
      apply sumVecs_dvd_four; intro a
      obtain ⟨q, hq⟩ := hdiff_even a
      cases dot a x
      · rw [sign_false]; exact ⟨0, by omega⟩
      · rw [sign_true]; exact ⟨-q, by omega⟩
    have hexp : sumVecs (fun a : Vec (m + 2) => (s a - platSign m β a) * (sign (dot a x) - 1)) =
        sumVecs (fun a : Vec (m + 2) => s a * sign (dot a x)) -
        sumVecs (fun a : Vec (m + 2) => platSign m β a * sign (dot a x)) -
        sumVecs (fun a : Vec (m + 2) => s a - platSign m β a) := by
      rw [← sumVecs_sub, ← sumVecs_sub]
      apply sumVecs_congr; intro a
      cases dot a x <;> simp [sign] <;> omega
    rw [hexp, h4x, hk] at h4div
    obtain ⟨r, hr⟩ := h4div
    exact ⟨r + sign (β x), by omega⟩
  by_cases hke : k % 2 = 0
  · left; intro x
    obtain ⟨r, hr⟩ := hcongr x
    exact ⟨r + k / 2, by omega⟩
  · right; intro x
    obtain ⟨r, hr⟩ := hcongr x
    exact ⟨r + (k - 1) / 2, by omega⟩

private theorem mod4_zero_abs_quad (t : Int) (ht : (4 : Int) ∣ t) :
    4 * (absInt t + absInt (t - 4)) ≤ t * t - 4 * t + 16 := by
  obtain ⟨q, hq⟩ := ht
  subst hq
  have hsq : (4 * q) * (4 * q) = 16 * (q * q) := by
    rw [Int.mul_assoc, Int.mul_left_comm q 4 q, ← Int.mul_assoc]; rfl
  rw [hsq]
  have hq_ineq : absInt q + absInt (q - 1) ≤ q * q - q + 1 := by
    by_cases h0 : q ≤ 0
    · rw [absInt_eq_of_nonpos h0, absInt_eq_of_nonpos (by omega)]
      by_cases hq0 : q = 0
      · subst hq0; omega
      · have hnn : 0 ≤ (-q) * (-q - 1) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_sub, Int.neg_mul_neg, Int.mul_one] at hnn
        omega
    · by_cases h1 : q = 1
      · subst h1; unfold absInt; decide
      · rw [absInt_eq_of_nonneg (by omega), absInt_eq_of_nonneg (by omega)]
        have hnn : 0 ≤ (q - 2) * (q - 1) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one] at hnn
        omega
  have ha1 : absInt (4 * q) = 4 * absInt q := by unfold absInt; split <;> split <;> omega
  have ha2 : absInt (4 * q - 4) = 4 * absInt (q - 1) := by unfold absInt; split <;> split <;> omega
  rw [ha1, ha2]; omega

private theorem mod4_two_abs_quad (t : Int) (ht : (4 : Int) ∣ (t - 2)) :
    4 * (absInt (t + 2) + absInt (t - 2)) ≤ t * t + 12 := by
  obtain ⟨q, hq⟩ := ht
  have ht' : t = 4 * q + 2 := by omega
  subst ht'
  have hsq : (4 * q + 2) * (4 * q + 2) = 16 * (q * q) + 16 * q + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 4 q (4 * q),
        Int.mul_left_comm q 4 q, ← Int.mul_assoc 4 4 (q * q)]
    have h44 : (4 : Int) * 4 = 16 := rfl
    have h24 : (2 : Int) * (4 * q) = 8 * q := by rw [← Int.mul_assoc]; rfl
    have h42 : (4 * q) * 2 = 8 * q := by rw [Int.mul_comm, ← Int.mul_assoc]; rfl
    rw [h44, h24, h42]; omega
  rw [hsq]
  have hq_ineq : absInt (q + 1) + absInt q ≤ q * q + q + 1 := by
    by_cases h0 : 0 ≤ q
    · rw [absInt_eq_of_nonneg (by omega), absInt_eq_of_nonneg h0]
      by_cases hq0 : q = 0
      · subst hq0; omega
      · have hnn : 0 ≤ (q - 1) * q := Int.mul_nonneg (by omega) h0
        rw [Int.sub_mul, Int.one_mul] at hnn; omega
    · rw [absInt_eq_of_nonpos (by omega), absInt_eq_of_nonpos (by omega)]
      have hnn : 0 ≤ (-q - 1) * (-q - 2) := by
        by_cases hm1 : q = -1
        · subst hm1; decide
        · exact Int.mul_nonneg (by omega) (by omega)
      have hexp : (-q - 1) * (-q - 2) = q * q + 3 * q + 2 := by
        have e1 : -q - 1 = -(q + 1) := by omega
        have e2 : -q - 2 = -(q + 2) := by omega
        rw [e1, e2, Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_comm q 2]
        omega
      omega
  have ha1 : absInt (4 * q + 2 + 2) = 4 * absInt (q + 1) := by unfold absInt; split <;> split <;> omega
  have ha2 : absInt (4 * q + 2 - 2) = 4 * absInt q := by unfold absInt; split <;> split <;> omega
  rw [ha1, ha2]; omega

/-- **THEOREM 2 (`m_plateaued_all_rank_l1_bound` — Universal All-Rank `m`-Plateaued `L₁` Bound):**
    For EVERY `m ≥ 1`, EVERY `m`-plateaued `β : Vec (m + 2) → Bool` with `W_β(0) = 2^m`
    (ZERO subspace assumption, ANY support rank!), and EVERY balanced `p : Vec (m + 2) → Int`
    with `|p(x)| ≤ M` (`M ≥ 0`):
    `∑_{a ∈ supp(W_β) \ {0}} |W_p(a)| ≤ 14 * 2^m * M`! -/
theorem m_plateaued_all_rank_l1_bound (m : Nat) (_hm : 1 ≤ m)
    {β : Vec (m + 2) → Bool} (hβ : isMPlateaued m β) (hβ0 : walshBool β (zeroVec (m + 2)) = (2 : Int) ^ m)
    (p : Vec (m + 2) → Int) (M : Int) (hM : 0 ≤ M)
    (hp_bal : sumVecs p = 0)
    (hp_bd : ∀ x : Vec (m + 2), -M ≤ p x ∧ p x ≤ M) :
    sumVecs (fun a : Vec (m + 2) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walsh p a) else 0) ≤
      14 * (2 : Int) ^ m * M := by
  have hpos := int_pow_pos m
  let s : Vec (m + 2) → Int := fun a =>
    if walshBool β a = 0 then 0
    else if a = zeroVec (m + 2) then 1
    else if 0 ≤ walsh p a then 1 else -1
  have hs_supp : ∀ a, walshBool β a = 0 → s a = 0 := fun a h => by dsimp [s]; rw [if_pos h]
  have hs_pm : ∀ a, walshBool β a ≠ 0 → s a = 1 ∨ s a = -1 := by
    intro a h; dsimp [s]; rw [if_neg h]
    by_cases ha0 : a = zeroVec (m + 2)
    · rw [if_pos ha0]; exact Or.inl rfl
    · rw [if_neg ha0]; split
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hs0 : s (zeroVec (m + 2)) = 1 := by
    dsimp [s]; rw [if_neg (by omega), if_pos rfl]
  let G : Vec (m + 2) → Int := fun x => sumVecs (fun a : Vec (m + 2) => s a * sign (dot a x))
  have hL_eq : ∀ c : Int,
      sumVecs (fun a : Vec (m + 2) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walsh p a) else 0) =
      sumVecs (fun x : Vec (m + 2) => p x * (G x - c)) := by
    intro c
    have h1 : sumVecs (fun a : Vec (m + 2) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walsh p a) else 0) =
        sumVecs (fun a : Vec (m + 2) => s a * walsh p a) := by
      apply sumVecs_congr; intro a
      by_cases h0 : walshBool β a = 0
      · rw [if_neg (by intro hc; exact hc.1 h0), hs_supp a h0, Int.zero_mul]
      · by_cases ha0 : a = zeroVec (m + 2)
        · rw [if_neg (by intro hc; exact hc.2 ha0), ha0]
          have hwp0 : walsh p (zeroVec (m + 2)) = 0 := by
            unfold walsh
            rw [sumVecs_congr (fun x => by rw [dot_zero_left, sign_false, Int.mul_one]), hp_bal]
          rw [hwp0, Int.mul_zero]
        · rw [if_pos ⟨h0, ha0⟩]
          dsimp [s]; rw [if_neg h0, if_neg ha0]
          by_cases hnn : 0 ≤ walsh p a
          · rw [if_pos hnn, absInt_eq_of_nonneg hnn, Int.one_mul]
          · rw [if_neg hnn, absInt_eq_of_nonpos (by omega)]; omega
    rw [h1]
    have h2 : sumVecs (fun a : Vec (m + 2) => s a * walsh p a) =
        sumVecs (fun x : Vec (m + 2) => p x * G x) := by
      unfold walsh
      have h3 : sumVecs (fun a : Vec (m + 2) => s a * sumVecs (fun x => p x * sign (dot a x))) =
          sumVecs (fun a : Vec (m + 2) => sumVecs (fun x => p x * (s a * sign (dot a x)))) := by
        apply sumVecs_congr; intro a
        rw [← sumVecs_mul_left]
        apply sumVecs_congr; intro x; rw [Int.mul_left_comm]
      rw [h3, sumVecs_swap]
      apply sumVecs_congr; intro x
      rw [sumVecs_mul_left]
    rw [h2]
    have h3 : sumVecs (fun x : Vec (m + 2) => p x * (G x - c)) =
        sumVecs (fun x : Vec (m + 2) => p x * G x) - c * sumVecs p := by
      rw [← sumVecs_mul_left, ← sumVecs_sub]
      apply sumVecs_congr; intro x; rw [Int.mul_sub, Int.mul_comm c (p x)]
    rw [h3, hp_bal, Int.mul_zero, Int.sub_zero]
  have hL_le : ∀ c : Int,
      sumVecs (fun a : Vec (m + 2) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walsh p a) else 0) ≤
      M * sumVecs (fun x : Vec (m + 2) => absInt (G x - c)) := by
    intro c
    rw [hL_eq c, ← sumVecs_mul_left]
    apply sumVecs_mono; intro x
    exact mul_le_mul_absInt (hp_bd x)
  have hsumG : sumVecs G = (2 : Int) ^ (m + 2) := by
    change sumVecs (fun x : Vec (m + 2) => sumVecs (fun a : Vec (m + 2) => s a * sign (dot a x))) = _
    rw [sumVecs_swap]
    have h1 : sumVecs (fun a : Vec (m + 2) => sumVecs (fun x : Vec (m + 2) => s a * sign (dot a x))) =
        sumVecs (fun a : Vec (m + 2) => if a = zeroVec (m + 2) then s a * (2 : Int) ^ (m + 2) else 0) := by
      apply sumVecs_congr; intro a
      rw [sumVecs_mul_left, sumVecs_sign_dot a]
      split <;> simp
    rw [h1, sumVecs_ite_eq (zeroVec (m + 2)), hs0, Int.one_mul]
  have hsumG2 : sumVecs (fun x : Vec (m + 2) => G x * G x) = 16 * (2 : Int) ^ (m + 2) := by
    have hpG := parseval_int s
    have hG_eq : ∀ x : Vec (m + 2), G x = walsh s x := by
      intro x; unfold walsh; apply sumVecs_congr; intro a; rw [dot_comm]
    rw [sumVecs_congr (fun x => by rw [hG_eq x]), hpG]
    have hs_sq : sumVecs (fun a : Vec (m + 2) => s a * s a) =
        sumVecs (fun a : Vec (m + 2) => platSign m β a * platSign m β a) := by
      apply sumVecs_congr; intro a
      by_cases h0 : walshBool β a = 0
      · have hpa : platSign m β a = 0 := by
          apply Classical.byContradiction; intro hne
          exact ((platSign_ne_zero_iff hβ a).mp hne) h0
        rw [hs_supp a h0, hpa]
      · have hpa : platSign m β a = 1 ∨ platSign m β a = -1 := by
          rcases platSign_cases m β a with h | h | h
          · exfalso; exact ((platSign_ne_zero_iff hβ a).mpr h0) h
          · exact Or.inl h
          · exact Or.inr h
        rcases hs_pm a h0 with h1 | h1 <;> rcases hpa with h2 | h2 <;> rw [h1, h2] <;> decide
    rw [hs_sq, m_plateaued_support_size hβ, Int.mul_comm]
  have hm2 : (2 : Int) ^ (m + 2) = 4 * (2 : Int) ^ m := by
    rw [int_pow_add]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4, Int.mul_comm]
  have hex_c : ∃ c : Int, sumVecs (fun x : Vec (m + 2) => absInt (G x - c)) ≤ 14 * (2 : Int) ^ m := by
    rcases m_plateaued_sign_sum_mod4 m hβ s hs_supp hs_pm with h0 | h2
    · have hpt := sumVecs_mono (fun x => mod4_zero_abs_quad (G x) (h0 x))
      rw [sumVecs_mul_left, sumVecs_add, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_const] at hpt
      rw [hsumG2, hsumG, hm2] at hpt
      have hsub0 : sumVecs (fun x : Vec (m + 2) => absInt (G x - 0)) =
          sumVecs (fun x : Vec (m + 2) => absInt (G x)) := by
        apply sumVecs_congr; intro x; rw [Int.sub_zero]
      by_cases hle : sumVecs (fun x : Vec (m + 2) => absInt (G x)) ≤ 14 * (2 : Int) ^ m
      · exact ⟨0, by rw [hsub0]; exact hle⟩
      · exact ⟨4, by omega⟩
    · have hpt := sumVecs_mono (fun x => mod4_two_abs_quad (G x) (h2 x))
      rw [sumVecs_mul_left, sumVecs_add, sumVecs_add, sumVecs_const] at hpt
      rw [hsumG2, hm2] at hpt
      have hadd2 : sumVecs (fun x : Vec (m + 2) => absInt (G x - (-2))) =
          sumVecs (fun x : Vec (m + 2) => absInt (G x + 2)) := by
        apply sumVecs_congr; intro x
        have hsub : G x - (-2) = G x + 2 := by omega
        rw [hsub]
      by_cases hle : sumVecs (fun x : Vec (m + 2) => absInt (G x + 2)) ≤ 14 * (2 : Int) ^ m
      · exact ⟨-2, by rw [hadd2]; exact hle⟩
      · exact ⟨2, by omega⟩
  obtain ⟨c, hc⟩ := hex_c
  have h1 := hL_le c
  have h2 := Int.mul_le_mul_of_nonneg_left hc hM
  rw [Int.mul_comm M (14 * (2 : Int) ^ m)] at h2
  exact Int.le_trans h1 h2

private theorem walshBool_not_gen {n : Nat} (g : Vec n → Bool) (a : Vec n) :
    walshBool (fun x => !g x) a = -walshBool g a := by
  unfold walshBool walsh
  rw [← sumVecs_neg]
  apply sumVecs_congr; intro x; dsimp only; rw [sign_not, Int.neg_mul]

/-- Coordinate-form all-rank `m`-plateaued `(m+2)`-flat gap theorem. -/
theorem non_subspace_m_plateaued_coord_gap (m : Nat) (hm : 3 ≤ m)
    {b f : Vec (2 * m) → Bool} (hb : isBent m b)
    (hb0 : walshBool b (zeroVec (2 * m)) = (2 : Int) ^ m)
    (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
      f (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v)) =
      b (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v)))
    (hplat : isMPlateaued m (fun v : Vec (m + 2) =>
      b (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))))
    (Δ : Int) (hΔ : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    (2 : Int) ^ (2 * m) ≤ 7 * (2 : Int) ^ m * Δ + (2 * (2 : Int) ^ m - 8) * (Δ * Δ) := by
  have hkl : (m - 2) + (m + 2) = 2 * m := by omega
  have hpos := int_pow_pos m
  have h2m_ge8 : (8 : Int) ≤ (2 : Int) ^ m := by
    have he : m = (m - 3) + 3 := by omega
    rw [he, int_pow_add]; have hp := int_pow_pos (m - 3)
    have h8 : (2 : Int) ^ 3 = 8 := rfl; rw [h8]; omega
  have h2m_sq : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
    have he : 2 * m = m + m := by omega
    rw [he, int_pow_add]
  by_cases hbig : (2 : Int) ^ m ≤ Δ
  · have h1 : (2 : Int) ^ m * (2 : Int) ^ m ≤ (2 : Int) ^ m * Δ :=
      Int.mul_le_mul_of_nonneg_left hbig (by omega)
    have h2 : 0 ≤ (2 * (2 : Int) ^ m - 8) * (Δ * Δ) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hΔ hΔ)
    have hnn_g : 0 ≤ (2 : Int) ^ m * Δ := Int.mul_nonneg (by omega) hΔ
    rw [h2m_sq, Int.mul_assoc 7 ((2 : Int) ^ m) Δ]; omega
  · have hlt : ∀ a : Vec (2 * m), -((2 : Int) ^ (m + 1)) < walshBool f a ∧ walshBool f a < (2 : Int) ^ (m + 1) := by
      intro a; have hc := hcap a
      have hp1 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
      omega
    obtain ⟨hβ0, hg_bal⟩ := flat_forces_slice_weight_and_balanced hkl hb hb0 hbal hagree hlt
    let β : Vec (m + 2) → Bool := fun v => b (castVec hkl (appendVec (zeroVec (m - 2)) v))
    let g : Vec (m + 2) → Bool := fun v => f (castVec hkl (appendVec (zeroVec (m - 2)) v))
    change isMPlateaued m β at hplat
    change walshBool β (zeroVec (m + 2)) = (2 : Int) ^ m at hβ0
    have hl1 := m_plateaued_all_rank_l1_bound m (by omega) hplat hβ0 (fun v => sign (g v)) 1 (by omega)
      (by
        unfold isBalanced walshBool walsh at hg_bal
        rw [sumVecs_congr (fun v => by rw [dot_zero_left, sign_false, Int.mul_one])] at hg_bal
        exact hg_bal)
      (fun v => by cases hgv : g v <;> simp [sign, hgv])
    rw [Int.mul_one] at hl1
    -- For a ∈ supp(W_β) \ {0}, |W_g(a)| ≤ 2^m + Δ; for a ∉ supp(W_β), |W_g(a)| ≤ Δ.
    have hin_bd : ∀ a : Vec (m + 2), walshBool β a ≠ 0 →
        -((2 : Int) ^ m + Δ) ≤ walshBool g a ∧ walshBool g a ≤ (2 : Int) ^ m + Δ := by
      intro a hne
      have hsb_all : ∀ c1 : Vec (m - 2),
          bentSign b (castVec hkl (appendVec c1 a)) = platSign m β a := by
        intro c1
        have hp := poisson_bent_flat hkl hb a
        change (2 : Int) ^ m * sumVecs (fun u : Vec (m - 2) => bentSign b (castVec hkl (appendVec u a))) =
            (2 : Int) ^ (m - 2) * walshBool β a at hp
        rw [platSign_mul hplat a] at hp
        have hsum_eq : sumVecs (fun u : Vec (m - 2) => bentSign b (castVec hkl (appendVec u a))) =
            (2 : Int) ^ (m - 2) * platSign m β a := by
          have h1 : (2 : Int) ^ m * sumVecs (fun u : Vec (m - 2) => bentSign b (castVec hkl (appendVec u a))) =
              (2 : Int) ^ m * ((2 : Int) ^ (m - 2) * platSign m β a) := by
            rw [hp, Int.mul_left_comm]
          exact Int.eq_of_mul_eq_mul_left (by omega) h1
        have hps : platSign m β a = 1 ∨ platSign m β a = -1 := by
          rcases platSign_cases m β a with h | h | h
          · exfalso; exact ((platSign_ne_zero_iff hplat a).mpr hne) h
          · exact Or.inl h
          · exact Or.inr h
        rcases hps with h1 | hm1
        · rw [h1, Int.mul_one] at hsum_eq
          rw [h1]
          apply Classical.byContradiction; intro hne1
          have hneg1 : bentSign b (castVec hkl (appendVec c1 a)) = -1 := by
            rcases bentSign_cases b (castVec hkl (appendVec c1 a)) with h | h <;> omega
          have hle : sumVecs (fun u : Vec (m - 2) => bentSign b (castVec hkl (appendVec u a))) ≤
              sumVecs (fun u : Vec (m - 2) => if u = c1 then (-1 : Int) else 1) := by
            apply sumVecs_mono; intro u
            by_cases hu : u = c1
            · rw [if_pos hu, hu, hneg1]; omega
            · rw [if_neg hu]; rcases bentSign_cases b (castVec hkl (appendVec u a)) with h | h <;> omega
          have hrhs : sumVecs (fun u : Vec (m - 2) => if u = c1 then (-1 : Int) else 1) =
              (2 : Int) ^ (m - 2) - 2 := by
            have hdecomp : sumVecs (fun u : Vec (m - 2) => if u = c1 then (-1 : Int) else 1) =
                sumVecs (fun _ : Vec (m - 2) => (1 : Int)) +
                sumVecs (fun u : Vec (m - 2) => if u = c1 then (-2 : Int) else 0) := by
              rw [← sumVecs_add]; apply sumVecs_congr; intro u; split <;> omega
            rw [hdecomp, sumVecs_const, Int.mul_one, sumVecs_ite_eq c1]; omega
          omega
        · rw [hm1] at hsum_eq ⊢
          apply Classical.byContradiction; intro hnem1
          have hpos1 : bentSign b (castVec hkl (appendVec c1 a)) = 1 := by
            rcases bentSign_cases b (castVec hkl (appendVec c1 a)) with h | h <;> omega
          have hge : sumVecs (fun u : Vec (m - 2) => if u = c1 then (1 : Int) else -1) ≤
              sumVecs (fun u : Vec (m - 2) => bentSign b (castVec hkl (appendVec u a))) := by
            apply sumVecs_mono; intro u
            by_cases hu : u = c1
            · rw [if_pos hu, hu, hpos1]; omega
            · rw [if_neg hu]; rcases bentSign_cases b (castVec hkl (appendVec u a)) with h | h <;> omega
          have hlhs : sumVecs (fun u : Vec (m - 2) => if u = c1 then (1 : Int) else -1) =
              -((2 : Int) ^ (m - 2)) + 2 := by
            have hdecomp : sumVecs (fun u : Vec (m - 2) => if u = c1 then (1 : Int) else -1) =
                sumVecs (fun _ : Vec (m - 2) => (-1 : Int)) +
                sumVecs (fun u : Vec (m - 2) => if u = c1 then (2 : Int) else 0) := by
              rw [← sumVecs_add]; apply sumVecs_congr; intro u; split <;> omega
            rw [hdecomp, sumVecs_const, sumVecs_ite_eq c1]; omega
          omega
      have hfm := flat_modification_walsh hkl hb hagree (zeroVec (m - 2)) a
      change walshBool f (castVec hkl (appendVec (zeroVec (m - 2)) a)) =
          (2 : Int) ^ m * bentSign b (castVec hkl (appendVec (zeroVec (m - 2)) a)) - (walshBool β a - walshBool g a) at hfm
      rw [hsb_all (zeroVec (m - 2)), platSign_mul hplat a] at hfm
      have hc := hcap (castVec hkl (appendVec (zeroVec (m - 2)) a))
      omega
    have hout_bd : ∀ a : Vec (m + 2), walshBool β a = 0 →
        -Δ ≤ walshBool g a ∧ walshBool g a ≤ Δ := by
      intro a h0
      obtain ⟨⟨cP, hcP⟩, ⟨cM, hcM⟩⟩ := bent_slice_both_signs hkl hb a (by rw [h0]; omega) (by rw [h0]; omega)
      have hfmP := flat_modification_walsh hkl hb hagree cP a
      have hfmM := flat_modification_walsh hkl hb hagree cM a
      change walshBool f (castVec hkl (appendVec cP a)) =
          (2 : Int) ^ m * bentSign b (castVec hkl (appendVec cP a)) - (walshBool β a - walshBool g a) at hfmP
      change walshBool f (castVec hkl (appendVec cM a)) =
          (2 : Int) ^ m * bentSign b (castVec hkl (appendVec cM a)) - (walshBool β a - walshBool g a) at hfmM
      rw [hcP, h0, Int.mul_one, Int.zero_sub] at hfmP
      rw [hcM, h0, Int.zero_sub] at hfmM
      have hc1 := hcap (castVec hkl (appendVec cP a))
      have hc2 := hcap (castVec hkl (appendVec cM a))
      omega
    -- Parseval on g: 16 * 2^(2m) = ∑ W_g(a)^2 ≤ (2^m + Δ) * (14 * 2^m) + (4 * 2^m - 16) * Δ^2!
    have hpg := parseval_bool g
    have hg0 : walshBool g (zeroVec (m + 2)) = 0 := hg_bal
    have hpt : ∀ a : Vec (m + 2),
        walshBool g a * walshBool g a ≤
        ((2 : Int) ^ m + Δ) * (if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walshBool g a) else 0) +
        (if walshBool β a = 0 then Δ * Δ else 0) := by
      intro a
      by_cases h0 : walshBool β a = 0
      · rw [if_neg (by intro hc; exact hc.1 h0), Int.mul_zero, Int.zero_add, if_pos h0]
        have ho := hout_bd a h0
        have hnn : 0 ≤ (Δ - walshBool g a) * (Δ + walshBool g a) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walshBool g a) Δ] at hnn; omega
      · rw [if_neg h0, Int.add_zero]
        by_cases ha0 : a = zeroVec (m + 2)
        · rw [if_neg (by intro hc; exact hc.2 ha0), ha0, hg0]; omega
        · rw [if_pos ⟨h0, ha0⟩]
          exact sq_le_mul_absInt (hin_bd a h0)
    have hsum := sumVecs_mono hpt
    rw [hpg, sumVecs_add, sumVecs_mul_left] at hsum
    have hcnt0 : sumVecs (fun a : Vec (m + 2) => if walshBool β a = 0 then Δ * Δ else 0) =
        ((2 : Int) ^ (m + 2) - 16) * (Δ * Δ) := by
      have h1 : sumVecs (fun a : Vec (m + 2) => if walshBool β a = 0 then (1 : Int) else 0) =
          (2 : Int) ^ (m + 2) - 16 := by
        have htot : sumVecs (fun a : Vec (m + 2) => if walshBool β a = 0 then (1 : Int) else 0) +
            sumVecs (fun a : Vec (m + 2) => platSign m β a * platSign m β a) =
            sumVecs (fun _ : Vec (m + 2) => (1 : Int)) := by
          rw [← sumVecs_add]; apply sumVecs_congr; intro a
          by_cases h0 : walshBool β a = 0
          · have hpa : platSign m β a = 0 := by
              apply Classical.byContradiction; intro hne
              exact ((platSign_ne_zero_iff hplat a).mp hne) h0
            rw [if_pos h0, hpa]; decide
          · have hpa : platSign m β a = 1 ∨ platSign m β a = -1 := by
              rcases platSign_cases m β a with h | h | h
              · exfalso; exact ((platSign_ne_zero_iff hplat a).mpr h0) h
              · exact Or.inl h
              · exact Or.inr h
            rw [if_neg h0]; rcases hpa with h | h <;> rw [h] <;> decide
        rw [m_plateaued_support_size hplat, sumVecs_const, Int.mul_one] at htot
        omega
      have h2 : sumVecs (fun a : Vec (m + 2) => if walshBool β a = 0 then Δ * Δ else 0) =
          sumVecs (fun a : Vec (m + 2) => (Δ * Δ) * (if walshBool β a = 0 then (1 : Int) else 0)) := by
        apply sumVecs_congr; intro a; split <;> simp
      rw [h2, sumVecs_mul_left, h1, Int.mul_comm]
    rw [hcnt0] at hsum
    change sumVecs (fun a : Vec (m + 2) =>
          if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walshBool g a) else 0) ≤
        14 * (2 : Int) ^ m at hl1
    have hmul_l1 : ((2 : Int) ^ m + Δ) * sumVecs (fun a : Vec (m + 2) =>
          if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + 2) then absInt (walshBool g a) else 0) ≤
        ((2 : Int) ^ m + Δ) * (14 * (2 : Int) ^ m) :=
      Int.mul_le_mul_of_nonneg_left hl1 (by omega)
    have h2m2 : (2 : Int) ^ (m + 2) = 4 * (2 : Int) ^ m := by
      rw [int_pow_add]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4, Int.mul_comm]
    have h2m4 : (2 : Int) ^ (2 * (m + 2)) = 16 * (2 : Int) ^ (2 * m) := by
      have he : 2 * (m + 2) = 2 * m + 4 := by omega
      rw [he, int_pow_add]; have h16 : (2 : Int) ^ 4 = 16 := rfl; rw [h16, Int.mul_comm]
    rw [h2m4, h2m2] at hsum
    have hexp1 : ((2 : Int) ^ m + Δ) * (14 * (2 : Int) ^ m) =
        14 * (2 : Int) ^ (2 * m) + 14 * (2 : Int) ^ m * Δ := by
      rw [h2m_sq, Int.add_mul, Int.mul_left_comm ((2 : Int) ^ m) 14 ((2 : Int) ^ m),
          Int.mul_comm Δ (14 * (2 : Int) ^ m)]
    have hexp2 : (4 * (2 : Int) ^ m - 16) * (Δ * Δ) = 2 * ((2 * (2 : Int) ^ m - 8) * (Δ * Δ)) := by
      have h1 : 4 * (2 : Int) ^ m - 16 = 2 * (2 * (2 : Int) ^ m - 8) := by omega
      rw [h1, Int.mul_assoc]
    have h14 : 14 * (2 : Int) ^ m * Δ = 2 * (7 * (2 : Int) ^ m * Δ) := by
      rw [← Int.mul_assoc 2, ← Int.mul_assoc 2 7]; rfl
    rw [h2m_sq, h14] at hexp1
    rw [h2m_sq] at hsum ⊢
    rw [hexp1] at hmul_l1
    rw [hexp2] at hsum
    omega

/-- **THEOREM 3 (`non_subspace_m_plateaued_all_rank_gap` — Affine-Invariant All-Rank `m`-Plateaued `(m+2)`-Flat Gap):**
    For EVERY `m ≥ 3`, EVERY bent `b : Vec (2*m) → Bool`, EVERY affine `(m+2)`-flat `A` on which `b|_A` is
    `m`-plateaued (**ZERO** subspace assumption, **ANY** support rank!), and EVERY balanced `f` agreeing with `b`
    outside `A` with `|W_f(a)| ≤ 2^m + Δ` (`Δ ≥ 0`):
    `2^(2m) ≤ 7 * 2^m * Δ + (2 * 2^m - 8) * Δ^2`! -/
theorem non_subspace_m_plateaued_all_rank_gap (m : Nat) (hm : 3 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
      f (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))))
    (hplat : isMPlateaued m (fun v : Vec (m + 2) =>
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)))))
    (Δ : Int) (hΔ : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    (2 : Int) ^ (2 * m) ≤ 7 * (2 : Int) ^ m * Δ + (2 * (2 : Int) ^ m - 8) * (Δ * Δ) := by
  let b' := fun x => b (T.apply x)
  let f' := fun x => f (T.apply x)
  have hb' : isBent m b' := isBent_comp_affine T b hb
  have hbal' : isBalanced (2 * m) f' := isBalanced_comp_affine T f hbal
  have hcap' : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f' a ∧ walshBool f' a ≤ (2 : Int) ^ m + Δ :=
    walshBool_bound_comp_affine T f ((2 : Int) ^ m + Δ) hcap
  have hsb := bentSign_val hb' (zeroVec (2 * m))
  rcases bentSign_cases b' (zeroVec (2 * m)) with hp | hmn
  · rw [hp, Int.mul_one] at hsb
    exact non_subspace_m_plateaued_coord_gap m hm hb' hsb hbal' hagree hplat Δ hΔ hcap'
  · rw [hmn] at hsb
    have hnb0 : walshBool (fun x => !b' x) (zeroVec (2 * m)) = (2 : Int) ^ m := by
      have hw := walshBool_not_gen b' (zeroVec (2 * m)); omega
    have hnf_bal : isBalanced (2 * m) (fun x => !f' x) := by
      unfold isBalanced at hbal' ⊢; rw [walshBool_not_gen, hbal']; rfl
    have hnf_plat : isMPlateaued m (fun v : Vec (m + 2) =>
        !b' (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) := by
      intro a
      have hw := walshBool_not_gen (fun v : Vec (m + 2) =>
        b' (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a
      rw [hw]
      rcases hplat a with h0 | hp | hneg
      · left; dsimp only [b']; omega
      · right; right; dsimp only [b']; omega
      · right; left; dsimp only [b']; omega
    have hnf_cap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool (fun x => !f' x) a ∧
        walshBool (fun x => !f' x) a ≤ (2 : Int) ^ m + Δ := by
      intro a; have hw := walshBool_not_gen f' a; have hc := hcap' a; omega
    exact non_subspace_m_plateaued_coord_gap m hm (bent_not hb') hnb0 hnf_bal
      (fun u v hu => by dsimp only [b', f']; rw [hagree u v hu]) hnf_plat Δ hΔ hnf_cap

/-- Nonlinearity bridge for all-rank `m`-plateaued `(m+2)`-flats. -/
theorem non_subspace_m_plateaued_nl_le_of_gap (m : Nat) (hm : 3 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
      f (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))))
    (hplat : isMPlateaued m (fun v : Vec (m + 2) =>
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)))))
    (k : Int) (hk : 0 ≤ k)
    (hstrict : 7 * (2 : Int) ^ m * (4 * k) + (2 * (2 : Int) ^ m - 8) * ((4 * k) * (4 * k)) < (2 : Int) ^ (2 * m))
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - (2 * k + 2) := by
  apply Classical.byContradiction; intro hgt
  have hd_even : ∀ (a : Vec (2 * m)) (c : Bool),
      (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 2 * k ≤ hammingDist f (affine a c) := by
    intro a c; have hda := hnl a c
    obtain ⟨q, hq⟩ := four_dvd_walshBool_of_balanced (by omega : 2 ≤ 2 * m) f hbal a
    have h2m_4 : (4 : Int) ∣ (2 : Int) ^ (2 * m) := by
      have he : 2 * m = (2 * m - 2) + 2 := by omega
      rw [he, int_pow_add]; exact ⟨(2 : Int) ^ (2 * m - 2), by rw [Int.mul_comm]; rfl⟩
    have h2m_even : (2 : Int) ^ (2 * m) = 2 * (2 : Int) ^ (2 * m - 1) := by
      have he : 2 * m = (2 * m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    have hm1_even : (2 : Int) ∣ (2 : Int) ^ (m - 1) := by
      have he : m - 1 = (m - 2) + 1 := by omega
      rw [he, Int.pow_succ]; exact ⟨(2 : Int) ^ (m - 2), Int.mul_comm _ _⟩
    obtain ⟨r, hr⟩ := h2m_4; obtain ⟨s, hs⟩ := hm1_even
    cases c
    · have hw := walshBool_eq_sub_dist f a; omega
    · have hw := walshBool_eq_sub_dist_true f a; omega
  have hcap : ∀ a : Vec (2 * m),
      -((2 : Int) ^ m + 4 * k) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + 4 * k := by
    apply abs_walshBool_le_of_nl f ((2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 2 * k) _ hd_even
    have h1 : (2 : Int) ^ (2 * m) = 2 * (2 : Int) ^ (2 * m - 1) := by
      have he : 2 * m = (2 * m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    have h2 : (2 : Int) ^ m = 2 * (2 : Int) ^ (m - 1) := by
      have he : m = (m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    omega
  have hgap := non_subspace_m_plateaued_all_rank_gap m hm T b f hb hbal hagree hplat (4 * k) (by omega) hcap
  omega

/-- **THEOREM 4 (`non_subspace_m_plateaued_n16_nl_le_32634`):**
    On EVERY `m`-plateaued `10`-flat at `n = 16` (**ZERO** subspace assumption, ANY rank!):
    `nl(f) ≤ 32634` (`-6`, `Δ ≥ 12`)! -/
theorem non_subspace_m_plateaued_n16_nl_le_32634 (T : AffineEquiv 16) (b f : Vec 16 → Bool)
    (hb : isBent 8 b) (hbal : isBalanced 16 f)
    (hagree : ∀ (u : Vec 6) (v : Vec 10), u ≠ zeroVec 6 →
      f (T.apply (castVec (by decide : 6 + 10 = 16) (appendVec u v))) =
      b (T.apply (castVec (by decide : 6 + 10 = 16) (appendVec u v))))
    (hplat : isMPlateaued 8 (fun v : Vec 10 =>
      b (T.apply (castVec (by decide : 6 + 10 = 16) (appendVec (zeroVec 6) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast 16 f nl) :
    nl ≤ 32634 := by
  have h := non_subspace_m_plateaued_nl_le_of_gap 8 (by decide) T b f hb hbal hagree hplat 2 (by decide)
    (by
      have h8 : (2 : Int) ^ 8 = 256 := rfl
      have h16 : (2 : Int) ^ 16 = (2 : Int) ^ 8 * (2 : Int) ^ 8 := int_pow_add 2 8 8
      rw [h16, h8]; omega)
    nl hnl
  have h8 : (2 : Int) ^ 8 = 256 := rfl
  have h7 : (2 : Int) ^ 7 = 128 := rfl
  have h15 : (2 : Int) ^ 15 = (2 : Int) ^ 8 * (2 : Int) ^ 7 := int_pow_add 2 8 7
  rw [h15, h8, h7] at h; omega

/-- **THEOREM 5 (`non_subspace_m_plateaued_n20_nl_le_523764`):**
    On EVERY `m`-plateaued `12`-flat at `n = 20` (**ZERO** subspace assumption, ANY rank!):
    `nl(f) ≤ 523764` (`-12`, `Δ ≥ 24`)! -/
theorem non_subspace_m_plateaued_n20_nl_le_523764 (T : AffineEquiv 20) (b f : Vec 20 → Bool)
    (hb : isBent 10 b) (hbal : isBalanced 20 f)
    (hagree : ∀ (u : Vec 8) (v : Vec 12), u ≠ zeroVec 8 →
      f (T.apply (castVec (by decide : 8 + 12 = 20) (appendVec u v))) =
      b (T.apply (castVec (by decide : 8 + 12 = 20) (appendVec u v))))
    (hplat : isMPlateaued 10 (fun v : Vec 12 =>
      b (T.apply (castVec (by decide : 8 + 12 = 20) (appendVec (zeroVec 8) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast 20 f nl) :
    nl ≤ 523764 := by
  have h := non_subspace_m_plateaued_nl_le_of_gap 10 (by decide) T b f hb hbal hagree hplat 5 (by decide)
    (by
      have h5 : (2 : Int) ^ 5 = 32 := rfl
      have h10 : (2 : Int) ^ 10 = (2 : Int) ^ 5 * (2 : Int) ^ 5 := int_pow_add 2 5 5
      have h20 : (2 : Int) ^ 20 = (2 : Int) ^ 10 * (2 : Int) ^ 10 := int_pow_add 2 10 10
      rw [h20, h10, h5]; omega)
    nl hnl
  have h5 : (2 : Int) ^ 5 = 32 := rfl
  have h4 : (2 : Int) ^ 4 = 16 := rfl
  have h9 : (2 : Int) ^ 9 = (2 : Int) ^ 5 * (2 : Int) ^ 4 := int_pow_add 2 5 4
  have h10 : (2 : Int) ^ 10 = (2 : Int) ^ 5 * (2 : Int) ^ 5 := int_pow_add 2 5 5
  have h19 : (2 : Int) ^ 19 = (2 : Int) ^ 10 * (2 : Int) ^ 9 := int_pow_add 2 10 9
  rw [h19, h10, h9, h5, h4] at h; omega

/-- **THEOREM 6 (`non_subspace_m_plateaued_general_minus6_from16`):**
    For EVERY `m ≥ 8` (`n = 2*m ≥ 16`), EVERY bent `b : Vec (2*m) → Bool`, EVERY `m`-plateaued
    `(m+2)`-flat `A` (**ZERO** subspace assumption, **ANY** support rank!), and EVERY balanced `f`
    agreeing with `b` outside `A`: `nl(f) ≤ 2^(2m-1) - 2^(m-1) - 6`! -/
theorem non_subspace_m_plateaued_general_minus6_from16 (m : Nat) (hm : 8 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
      f (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))))
    (hplat : isMPlateaued m (fun v : Vec (m + 2) =>
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 6 := by
  apply non_subspace_m_plateaued_nl_le_of_gap m (by omega) T b f hb hbal hagree hplat 2 (by decide) _ nl hnl
  have hm8 : (256 : Int) ≤ (2 : Int) ^ m := by
    have he : m = (m - 8) + 8 := by omega
    rw [he, int_pow_add]; have hp := int_pow_pos (m - 8)
    have h256 : (2 : Int) ^ 8 = 256 := rfl; rw [h256]; omega
  have h2m : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
    have he : 2 * m = m + m := by omega
    rw [he, int_pow_add]
  rw [h2m]
  have hsq : (256 : Int) * (2 : Int) ^ m ≤ (2 : Int) ^ m * (2 : Int) ^ m :=
    Int.mul_le_mul_of_nonneg_right hm8 (by omega)
  omega


/-! ## Part II: Universal `d = 3` Non-Flat Triangle, Top-3 Non-Flat, and All-`d` `k`-Flat / `d`-Flat Bent-Cone Theorems -/

private theorem cubic_poly_nonneg_on_even4 (t : Int)
    (ht : t = -4 ∨ t = -2 ∨ t = 0 ∨ t = 2 ∨ t = 4) :
    0 ≤ t * t * t + 3 * (t * t) - 4 * t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sumVecs_pos_exists {n : Nat} {F : Vec n → Int} (h : 0 < sumVecs F) :
    ∃ x : Vec n, 0 < F x := by
  apply Classical.byContradiction; intro hno
  have hle : sumVecs F ≤ sumVecs (fun _ : Vec n => (0 : Int)) := by
    apply sumVecs_mono; intro x
    apply Classical.byContradiction; intro hgt
    exact hno ⟨x, by omega⟩
  rw [sumVecs_zero] at hle; omega

private theorem walsh_cube_sum {n : Nat} (F : Vec n → Int) :
    sumVecs (fun x : Vec n => walsh F x * walsh F x * walsh F x) =
      (2 : Int) ^ n * sumVecs (fun a : Vec n => sumVecs (fun b : Vec n => F a * F b * F (xorVec a b))) := by
  have h1 : sumVecs (fun x : Vec n => walsh F x * walsh F x * walsh F x) =
      sumVecs (fun x : Vec n =>
        sumVecs (fun a : Vec n => sumVecs (fun b : Vec n => sumVecs (fun c : Vec n =>
          F a * F b * F c * sign (dot (xorVec (xorVec a b) c) x))))) := by
    apply sumVecs_congr; intro x
    unfold walsh
    have hmul : ∀ (A B C : Vec n → Int),
        sumVecs A * sumVecs B * sumVecs C =
        sumVecs (fun a => sumVecs (fun b => sumVecs (fun c => A a * B b * C c))) := by
      intro A B C
      rw [← sumVecs_mul_right]
      have hAB : sumVecs (fun a => A a * sumVecs B) = sumVecs (fun a => sumVecs (fun b => A a * B b)) := by
        apply sumVecs_congr; intro a; rw [sumVecs_mul_left]
      rw [hAB, ← sumVecs_mul_right]
      apply sumVecs_congr; intro a
      rw [← sumVecs_mul_right]
      apply sumVecs_congr; intro b
      rw [sumVecs_mul_left]
    rw [hmul]
    apply sumVecs_congr; intro a; apply sumVecs_congr; intro b; apply sumVecs_congr; intro c
    rw [dot_xor_left, dot_xor_left, sign_xor, sign_xor, dot_comm x a, dot_comm x b, dot_comm x c]
    have h6 : ∀ p q r u v w : Int, (p * u) * (q * v) * (r * w) = p * q * r * (u * v * w) := by
      intro p q r u v w
      have h4 : (p * u) * (q * v) = (p * q) * (u * v) := by
        rw [Int.mul_assoc p u (q * v), Int.mul_left_comm u q v, ← Int.mul_assoc p q (u * v)]
      rw [h4, Int.mul_assoc (p * q) (u * v) (r * w), Int.mul_left_comm (u * v) r w,
          ← Int.mul_assoc (p * q) r ((u * v) * w)]
    exact h6 (F a) (F b) (F c) (sign (dot a x)) (sign (dot b x)) (sign (dot c x))
  rw [h1, sumVecs_swap]
  have h2 : sumVecs (fun a : Vec n => sumVecs (fun x : Vec n =>
        sumVecs (fun b : Vec n => sumVecs (fun c : Vec n =>
          F a * F b * F c * sign (dot (xorVec (xorVec a b) c) x))))) =
      sumVecs (fun a : Vec n => sumVecs (fun b : Vec n =>
        (2 : Int) ^ n * (F a * F b * F (xorVec a b)))) := by
    apply sumVecs_congr; intro a
    rw [sumVecs_swap]
    apply sumVecs_congr; intro b
    rw [sumVecs_swap]
    have h3 : sumVecs (fun c : Vec n => sumVecs (fun x : Vec n =>
          F a * F b * F c * sign (dot (xorVec (xorVec a b) c) x))) =
        sumVecs (fun c : Vec n => if c = xorVec a b then (2 : Int) ^ n * (F a * F b * F c) else 0) := by
      apply sumVecs_congr; intro c
      rw [sumVecs_mul_left, sumVecs_sign_dot (xorVec (xorVec a b) c)]
      by_cases hc : c = xorVec a b
      · have hz : xorVec (xorVec a b) c = zeroVec n := by rw [hc, xorVec_self]
        rw [if_pos hz, if_pos hc, Int.mul_comm]
      · have hnz : xorVec (xorVec a b) c ≠ zeroVec n := by
          intro h'; apply hc
          have := congrArg (xorVec (xorVec a b)) h'
          rw [xorVec_involutive, xorVec_zero_right] at this; exact this
        rw [if_neg hnz, if_neg hc, Int.mul_zero]
    rw [h3, sumVecs_ite_eq (xorVec a b)]
  rw [h2, ← sumVecs_mul_left]
  apply sumVecs_congr; intro a
  rw [sumVecs_mul_left]

/-- **THEOREM 7 (`bent_cone_d3_nonflat_triangle` — Universal `d = 3` Bent-Cone Non-Flat Triangle Bound):**
    For EVERY bent function `b : Vec 6 → Bool` (**ARBITRARY degree**: quadratic AND all cubic Rothaus classes!),
    with `W_b(0) = 8`, EVERY Bent-Cone vector `q ≥ 0` supported on `B_+` with `∑ q = S` and
    `s_b(a) * W_q(a) ≥ -E` for all `a ≠ 0`, and EVERY non-flat triangle `{u, v, w} ⊂ B_+`
    (`u, v, w` distinct with `u ⊕ v ⊕ w ∉ B_+`, i.e., `b (u ⊕ v ⊕ w) = true`):
    `8 * (q u + q v + q w) ≤ 2 * S + 6 * E`! -/
theorem bent_cone_d3_nonflat_triangle
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a)
    (u v w : Vec 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : b u = false) (hv : b v = false) (hw : b w = false)
    (hz : b (xorVec (xorVec u v) w) = true) :
    8 * (q u + q v + q w) ≤ 2 * S + 6 * E := by
  let α : Vec 6 := xorVec u v
  let β : Vec 6 := xorVec u w
  have hα0 : α ≠ zeroVec 6 := by
    intro h; apply huv
    have := congrArg (xorVec u) h; rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
  have hβ0 : β ≠ zeroVec 6 := by
    intro h; apply huw
    have := congrArg (xorVec u) h; rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
  have hαβ : α ≠ β := by
    intro h; apply hvw
    have := congrArg (xorVec u) h; rw [xorVec_involutive, xorVec_involutive] at this; exact this
  have hαβ0 : xorVec α β ≠ zeroVec 6 := by
    intro h; apply hαβ
    have := congrArg (xorVec α) h; rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
  have hsb0 : bentSign (m := 3) b (zeroVec 6) = 1 := by
    unfold bentSign; rw [hb0]; decide
  -- Indicator T(a) of {a ∈ (α, β)^⊥ : s_b(a) * (-1)^(a · u) = -1}
  let T : Vec 6 → Int := fun a =>
    if dot α a = false ∧ dot β a = false ∧ bentSign (m := 3) b a * sign (dot a u) = -1 then 1 else 0
  have hT0 : T (zeroVec 6) = 0 := by
    dsimp [T]; rw [dot_zero_right, dot_zero_right, hsb0, dot_zero_left, sign_false]; decide
  -- Exact sum ∑_a 1_{a ∈ (α, β)^⊥} * F(a) via (1 + (-1)^{α·a})(1 + (-1)^{β·a}) / 4
  have hV_sum : ∀ y : Vec 6,
      4 * sumVecs (fun a : Vec 6 =>
        if dot α a = false ∧ dot β a = false then bentSign (m := 3) b a * sign (dot a y) else 0) =
      8 * (sign (b y) + sign (b (xorVec y α)) + sign (b (xorVec y β)) + sign (b (xorVec y (xorVec α β)))) := by
    intro y
    have h1 : 4 * sumVecs (fun a : Vec 6 =>
          if dot α a = false ∧ dot β a = false then bentSign (m := 3) b a * sign (dot a y) else 0) =
        sumVecs (fun a : Vec 6 =>
          (1 + sign (dot α a)) * (1 + sign (dot β a)) * (bentSign (m := 3) b a * sign (dot a y))) := by
      rw [← sumVecs_mul_left]; apply sumVecs_congr; intro a
      cases dot α a <;> cases dot β a <;> simp [sign] <;> omega
    have h2 : sumVecs (fun a : Vec 6 =>
          (1 + sign (dot α a)) * (1 + sign (dot β a)) * (bentSign (m := 3) b a * sign (dot a y))) =
        sumVecs (fun a : Vec 6 => bentSign (m := 3) b a * sign (dot a y)) +
        sumVecs (fun a : Vec 6 => bentSign (m := 3) b a * sign (dot a (xorVec y α))) +
        sumVecs (fun a : Vec 6 => bentSign (m := 3) b a * sign (dot a (xorVec y β))) +
        sumVecs (fun a : Vec 6 => bentSign (m := 3) b a * sign (dot a (xorVec y (xorVec α β)))) := by
      rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
      apply sumVecs_congr; intro a
      have d1 : sign (dot a (xorVec y α)) = sign (dot a y) * sign (dot α a) := by
        rw [dot_xor_right, sign_xor, dot_comm a α]
      have d2 : sign (dot a (xorVec y β)) = sign (dot a y) * sign (dot β a) := by
        rw [dot_xor_right, sign_xor, dot_comm a β]
      have d3 : sign (dot a (xorVec y (xorVec α β))) = sign (dot a y) * sign (dot α a) * sign (dot β a) := by
        rw [dot_xor_right, dot_xor_right, sign_xor, sign_xor, dot_comm a α, dot_comm a β, Int.mul_assoc]
      rw [d1, d2, d3]
      rcases bentSign_cases (m := 3) b a with hs | hs <;> rw [hs] <;>
        cases dot α a <;> cases dot β a <;> cases dot a y <;> simp [sign]
    rw [h1, h2, bentSign_walsh hb y, bentSign_walsh hb (xorVec y α),
        bentSign_walsh hb (xorVec y β), bentSign_walsh hb (xorVec y (xorVec α β))]
    have h8 : (2 : Int) ^ 3 = 8 := rfl
    rw [h8]; omega
  -- Size of (α, β)^⊥ is 16, and ∑_a T(a) = 6!
  have hV_size : sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then (1 : Int) else 0) = 16 := by
    have h1 : 4 * sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then (1 : Int) else 0) =
        sumVecs (fun a : Vec 6 => (1 + sign (dot α a)) * (1 + sign (dot β a))) := by
      rw [← sumVecs_mul_left]; apply sumVecs_congr; intro a
      cases dot α a <;> cases dot β a <;> simp [sign]
    have h2 : sumVecs (fun a : Vec 6 => (1 + sign (dot α a)) * (1 + sign (dot β a))) =
        sumVecs (fun _ : Vec 6 => (1 : Int)) +
        sumVecs (fun a : Vec 6 => sign (dot α a)) +
        sumVecs (fun a : Vec 6 => sign (dot β a)) +
        sumVecs (fun a : Vec 6 => sign (dot (xorVec α β) a)) := by
      rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
      apply sumVecs_congr; intro a
      have hda : dot (xorVec α β) a = xor (dot α a) (dot β a) := dot_xor_left α β a
      rw [hda, sign_xor]
      cases dot α a <;> cases dot β a <;> simp [sign]
    rw [h2, sumVecs_const, Int.mul_one, sumVecs_sign_dot_ne hα0, sumVecs_sign_dot_ne hβ0,
        sumVecs_sign_dot_ne hαβ0] at h1
    have h64 : (2 : Int) ^ 6 = 64 := rfl
    rw [h64] at h1; omega
  have huα : xorVec u α = v := by dsimp [α]; rw [xorVec_involutive]
  have huβ : xorVec u β = w := by dsimp [β]; rw [xorVec_involutive]
  have huαβ : xorVec u (xorVec α β) = xorVec (xorVec u v) w := by
    dsimp [α, β]; funext i; unfold xorVec; cases u i <;> cases v i <;> cases w i <;> rfl
  have hT_wt : sumVecs T = 6 := by
    have h2T : 2 * sumVecs T =
        sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then (1 : Int) else 0) -
        sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then bentSign (m := 3) b a * sign (dot a u) else 0) := by
      rw [← sumVecs_mul_left, ← sumVecs_sub]; apply sumVecs_congr; intro a
      dsimp [T]
      by_cases hV : dot α a = false ∧ dot β a = false
      · rw [if_pos hV, if_pos hV]
        rcases bentSign_cases (m := 3) b a with hs | hs <;> rw [hs] <;> cases dot a u <;> simp [sign, hV]
      · rw [if_neg hV, if_neg hV, if_neg (by intro hc; exact hV ⟨hc.1, hc.2.1⟩)]; decide
    have hv0 := hV_sum u
    rw [huα, huβ, huαβ, hu, hv, hw, hz, sign_false, sign_true] at hv0
    omega
  -- Compute walsh T x on F0 = {0, α, β, α⊕β} (= 6) and outside F0 (∈ {-4, -2, 0, 2, 4})!
  have hWT_in : ∀ x : Vec 6, (x = zeroVec 6 ∨ x = α ∨ x = β ∨ x = xorVec α β) → walsh T x = 6 := by
    intro x hx
    have h1 : walsh T x = sumVecs T := by
      unfold walsh; apply sumVecs_congr; intro a
      dsimp [T]
      by_cases hT : dot α a = false ∧ dot β a = false ∧ bentSign (m := 3) b a * sign (dot a u) = -1
      · rw [if_pos hT, Int.one_mul]
        rcases hx with rfl | rfl | rfl | rfl
        · rw [dot_zero_left, sign_false]
        · rw [hT.1, sign_false]
        · rw [hT.2.1, sign_false]
        · have hda : dot (xorVec α β) a = xor (dot α a) (dot β a) := dot_xor_left α β a
          rw [hda, hT.1, hT.2.1]; decide
      · rw [if_neg hT, Int.zero_mul]
    rw [h1, hT_wt]
  have hWT_out : ∀ x : Vec 6, x ≠ zeroVec 6 → x ≠ α → x ≠ β → x ≠ xorVec α β →
      walsh T x = -4 ∨ walsh T x = -2 ∨ walsh T x = 0 ∨ walsh T x = 2 ∨ walsh T x = 4 := by
    intro x hx0 hxα hxβ hxαβ
    have hsum_V_x : sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then sign (dot a x) else 0) = 0 := by
      have h1 : 4 * sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then sign (dot a x) else 0) =
          sumVecs (fun a : Vec 6 => (1 + sign (dot α a)) * (1 + sign (dot β a)) * sign (dot a x)) := by
        rw [← sumVecs_mul_left]; apply sumVecs_congr; intro a
        cases dot α a <;> cases dot β a <;> simp [sign] <;> omega
      have h2 : sumVecs (fun a : Vec 6 => (1 + sign (dot α a)) * (1 + sign (dot β a)) * sign (dot a x)) =
          sumVecs (fun a : Vec 6 => sign (dot x a)) +
          sumVecs (fun a : Vec 6 => sign (dot (xorVec x α) a)) +
          sumVecs (fun a : Vec 6 => sign (dot (xorVec x β) a)) +
          sumVecs (fun a : Vec 6 => sign (dot (xorVec x (xorVec α β)) a)) := by
        rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
        apply sumVecs_congr; intro a
        have hd1 : dot (xorVec x α) a = xor (dot x a) (dot α a) := dot_xor_left x α a
        have hd2 : dot (xorVec x β) a = xor (dot x a) (dot β a) := dot_xor_left x β a
        have hd3 : dot (xorVec x (xorVec α β)) a = xor (dot x a) (xor (dot α a) (dot β a)) := by
          rw [dot_xor_left x (xorVec α β) a, dot_xor_left α β a]
        rw [hd1, hd2, hd3, sign_xor, sign_xor, sign_xor, sign_xor, dot_comm a x]
        cases dot α a <;> cases dot β a <;> cases dot x a <;> simp [sign]
      have hne1 : xorVec x α ≠ zeroVec 6 := by
        intro h; apply hxα; have := congrArg (xorVec x) h; rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
      have hne2 : xorVec x β ≠ zeroVec 6 := by
        intro h; apply hxβ; have := congrArg (xorVec x) h; rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
      have hne3 : xorVec x (xorVec α β) ≠ zeroVec 6 := by
        intro h; apply hxαβ; have := congrArg (xorVec x) h; rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
      rw [h2, sumVecs_sign_dot_ne hx0, sumVecs_sign_dot_ne hne1, sumVecs_sign_dot_ne hne2,
          sumVecs_sign_dot_ne hne3] at h1
      omega
    have h2W : 2 * walsh T x =
        sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then sign (dot a x) else 0) -
        sumVecs (fun a : Vec 6 => if dot α a = false ∧ dot β a = false then bentSign (m := 3) b a * sign (dot a (xorVec u x)) else 0) := by
      unfold walsh; rw [← sumVecs_mul_left, ← sumVecs_sub]
      apply sumVecs_congr; intro a; dsimp [T]
      rw [dot_xor_right, sign_xor]
      by_cases hV : dot α a = false ∧ dot β a = false
      · rw [if_pos hV, if_pos hV, dot_comm x a]
        rcases bentSign_cases (m := 3) b a with hs | hs <;> rw [hs] <;> cases dot a u <;> cases dot a x <;> simp [sign, hV]
      · rw [if_neg hV, if_neg hV, if_neg (by intro hc; exact hV ⟨hc.1, hc.2.1⟩)]; omega
    have hvy := hV_sum (xorVec u x)
    rw [hsum_V_x] at h2W
    cases hb1 : b (xorVec u x) <;> cases hb2 : b (xorVec (xorVec u x) α) <;>
      cases hb3 : b (xorVec (xorVec u x) β) <;> cases hb4 : b (xorVec (xorVec u x) (xorVec α β)) <;>
      rw [hb1, hb2, hb3, hb4] at hvy <;> simp only [sign_false, sign_true] at hvy <;> omega
  -- Sum W_T(x)^3 + 3*W_T(x)^2 - 4*W_T(x) over x ∉ F0!
  have hsum_W1 : sumVecs (fun x : Vec 6 => walsh T x) = 0 := by
    have hi := walsh_involution T (zeroVec 6)
    rw [sumVecs_congr (fun x => by rw [dot_zero_right, sign_false, Int.mul_one]), hT0, Int.mul_zero] at hi
    exact hi
  have hsum_W2 : sumVecs (fun x : Vec 6 => walsh T x * walsh T x) = 384 := by
    have hp := parseval_int T
    have hTsq : sumVecs (fun a : Vec 6 => T a * T a) = sumVecs T :=
      sumVecs_congr (fun a => by dsimp [T]; split <;> decide)
    rw [hT_wt] at hTsq
    have h64 : (2 : Int) ^ 6 = 64 := rfl
    rw [hp, hTsq, h64]; decide
  have hpt_cube : ∀ x : Vec 6,
      (if x = zeroVec 6 then (300 : Int) else 0) +
      (if x = α then (300 : Int) else 0) +
      (if x = β then (300 : Int) else 0) +
      (if x = xorVec α β then (300 : Int) else 0) ≤
      walsh T x * walsh T x * walsh T x + 3 * (walsh T x * walsh T x) - 4 * walsh T x := by
    intro x
    by_cases hx0 : x = zeroVec 6
    · subst hx0; rw [hWT_in (zeroVec 6) (Or.inl rfl)]
      rw [if_pos rfl, if_neg hα0.symm, if_neg hβ0.symm, if_neg hαβ0.symm]; decide
    · by_cases hxα : x = α
      · subst hxα; rw [hWT_in α (Or.inr (Or.inl rfl))]
        rw [if_neg hx0, if_pos rfl, if_neg hαβ, if_neg (by
          intro h; apply hβ0; have := congrArg (xorVec α) h; rw [xorVec_self, xorVec_involutive] at this; exact this.symm)]; decide
      · by_cases hxβ : x = β
        · subst hxβ; rw [hWT_in β (Or.inr (Or.inr (Or.inl rfl)))]
          rw [if_neg hx0, if_neg hxα, if_pos rfl, if_neg (by
            intro h; apply hα0; have := congrArg (xorVec β) h; rw [xorVec_self, xorVec_comm α β, xorVec_involutive] at this; exact this.symm)]; decide
        · by_cases hxαβ : x = xorVec α β
          · subst hxαβ; rw [hWT_in (xorVec α β) (Or.inr (Or.inr (Or.inr rfl)))]
            rw [if_neg hx0, if_neg hxα, if_neg hxβ, if_pos rfl]; decide
          · rw [if_neg hx0, if_neg hxα, if_neg hxβ, if_neg hxαβ]
            have hge := cubic_poly_nonneg_on_even4 (walsh T x) (hWT_out x hx0 hxα hxβ hxαβ)
            omega
  have hsum_c := sumVecs_mono hpt_cube
  rw [sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_ite_eq (zeroVec 6),
      sumVecs_ite_eq α, sumVecs_ite_eq β, sumVecs_ite_eq (xorVec α β),
      sumVecs_sub, sumVecs_add, sumVecs_mul_left, sumVecs_mul_left, hsum_W2, hsum_W1] at hsum_c
  -- So ∑_x W_T(x)^3 ≥ 1200 - 3*384 = 48 > 0!
  rw [walsh_cube_sum T] at hsum_c
  have h64 : (2 : Int) ^ 6 = 64 := rfl
  rw [h64] at hsum_c
  have hpos_tri : 0 < sumVecs (fun a : Vec 6 => sumVecs (fun b : Vec 6 => T a * T b * T (xorVec a b))) := by omega
  obtain ⟨a1, ha1_pos⟩ := sumVecs_pos_exists hpos_tri
  obtain ⟨a2, ha2_pos⟩ := sumVecs_pos_exists ha1_pos
  have hT_eq1 : ∀ a : Vec 6, T a = 1 →
      dot α a = false ∧ dot β a = false ∧ bentSign (m := 3) b a * sign (dot a u) = -1 ∧ a ≠ zeroVec 6 := by
    intro a h1
    have hne : a ≠ zeroVec 6 := by intro h0; rw [h0, hT0] at h1; omega
    dsimp [T] at h1
    by_cases hc : dot α a = false ∧ dot β a = false ∧ bentSign (m := 3) b a * sign (dot a u) = -1
    · exact ⟨hc.1, hc.2.1, hc.2.2, hne⟩
    · rw [if_neg hc] at h1; omega
  have hT01 : ∀ a : Vec 6, T a = 0 ∨ T a = 1 := fun a => by
    dsimp [T]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hTa1 : T a1 = 1 := by
    rcases hT01 a1 with h | h
    · rw [h] at ha2_pos; omega
    · exact h
  have hTa2 : T a2 = 1 := by
    rcases hT01 a2 with h | h
    · rw [h] at ha2_pos; simp at ha2_pos
    · exact h
  have hTa3 : T (xorVec a1 a2) = 1 := by
    rcases hT01 (xorVec a1 a2) with h | h
    · rw [h] at ha2_pos; simp at ha2_pos
    · exact h
  obtain ⟨h1α, h1β, h1s, h1ne0⟩ := hT_eq1 a1 hTa1
  obtain ⟨h2α, h2β, h2s, h2ne0⟩ := hT_eq1 a2 hTa2
  obtain ⟨h3α, h3β, h3s, h3ne0⟩ := hT_eq1 (xorVec a1 a2) hTa3
  -- Sum (s_b(a_j) * W_q(a_j) + E) ≥ 0 over a1, a2, a1⊕a2!
  have hc1 := hcone a1 h1ne0
  have hc2 := hcone a2 h2ne0
  have hc3 := hcone (xorVec a1 a2) h3ne0
  have htot : 0 ≤ (bentSign (m := 3) b a1 * walsh q a1 + bentSign (m := 3) b a2 * walsh q a2 +
      bentSign (m := 3) b (xorVec a1 a2) * walsh q (xorVec a1 a2)) + 3 * E := by omega
  have hlin : bentSign (m := 3) b a1 * walsh q a1 + bentSign (m := 3) b a2 * walsh q a2 +
      bentSign (m := 3) b (xorVec a1 a2) * walsh q (xorVec a1 a2) =
      sumVecs (fun x : Vec 6 => q x * (-(sign (dot a1 (xorVec x u)) + sign (dot a2 (xorVec x u)) +
        sign (dot (xorVec a1 a2) (xorVec x u))))) := by
    unfold walsh
    rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_add, ← sumVecs_add]
    apply sumVecs_congr; intro x
    have hsign_eq : ∀ a : Vec 6, bentSign (m := 3) b a * sign (dot a u) = -1 →
        bentSign (m := 3) b a * sign (dot a x) = -sign (dot a (xorVec x u)) := by
      intro a hs
      rw [dot_xor_right, sign_xor]
      rcases bentSign_cases (m := 3) b a with h | h <;> rw [h] at hs ⊢ <;> cases hu' : dot a u <;> cases hx' : dot a x <;> simp [sign, hu', hx'] at hs ⊢
    have e1 := hsign_eq a1 h1s
    have e2 := hsign_eq a2 h2s
    have e3 := hsign_eq (xorVec a1 a2) h3s
    rw [Int.mul_left_comm (bentSign (m := 3) b a1),
        Int.mul_left_comm (bentSign (m := 3) b a2),
        Int.mul_left_comm (bentSign (m := 3) b (xorVec a1 a2)), e1, e2, e3]
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_add, Int.mul_add]; omega
  rw [hlin] at htot
  have hpt_q : ∀ x : Vec 6,
      q x * (-(sign (dot a1 (xorVec x u)) + sign (dot a2 (xorVec x u)) +
        sign (dot (xorVec a1 a2) (xorVec x u)))) ≤
      q x - (if x = u then 4 * q x else 0) - (if x = v then 4 * q x else 0) - (if x = w then 4 * q x else 0) := by
    intro x
    have hqx := hnn x
    have hd3 : dot (xorVec a1 a2) (xorVec x u) = xor (dot a1 (xorVec x u)) (dot a2 (xorVec x u)) :=
      dot_xor_left a1 a2 (xorVec x u)
    by_cases hxu : x = u
    · subst hxu; rw [xorVec_self, dot_zero_right, dot_zero_right, dot_zero_right, sign_false]
      rw [if_pos rfl, if_neg huv, if_neg huw]; omega
    · by_cases hxv : x = v
      · have hvu : xorVec x u = α := by rw [hxv]; dsimp [α]; rw [xorVec_comm]
        rw [hvu, dot_comm a1 α, h1α, dot_comm a2 α, h2α, dot_comm (xorVec a1 a2) α, h3α, sign_false]
        rw [if_neg hxu, if_pos hxv, if_neg (by rw [hxv]; exact hvw)]; omega
      · by_cases hxw : x = w
        · have hwu : xorVec x u = β := by rw [hxw]; dsimp [β]; rw [xorVec_comm]
          rw [hwu, dot_comm a1 β, h1β, dot_comm a2 β, h2β, dot_comm (xorVec a1 a2) β, h3β, sign_false]
          rw [if_neg hxu, if_neg hxv, if_pos hxw]; omega
        · rw [if_neg hxu, if_neg hxv, if_neg hxw, hd3]
          cases dot a1 (xorVec x u) <;> cases dot a2 (xorVec x u) <;> simp [sign] <;> omega
  have hsum_q := sumVecs_mono hpt_q
  rw [sumVecs_sub, sumVecs_sub, sumVecs_sub, sumVecs_ite_eq u, sumVecs_ite_eq v, sumVecs_ite_eq w, hsum] at hsum_q
  omega

/-- **THEOREM 8 (`bent_cone_d3_case1_nonflat_top3` — `d = 3` Bent-Cone Top-3 Non-Flat Case):**
    For EVERY bent function `b : Vec 6 → Bool` (ANY degree!) with `W_b(0) = 8`, EVERY Bent-Cone vector
    `q ≥ 0` supported on `B_+` with `∑ q = S`, `0 ≤ E ≤ S`, and `s_b(a) * W_q(a) ≥ -E` for all `a ≠ 0`:
    if the top 3 weights `u1, u2, u3 ∈ B_+` (`q u1 ≥ q u2 ≥ q u3 ≥ q x` for all `x ∉ {u1, u2}`)
    form a non-flat triangle (`b (u1 ⊕ u2 ⊕ u3) = true`), then
    **`8 * ∑_u q(u)^2 ≤ S^2 + 7 * E^2`** for ALL `0 ≤ E ≤ S`! -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)

theorem bent_cone_d3_case1_nonflat_top3
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E) (hES : E ≤ S)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a)
    (u1 u2 u3 : Vec 6) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hb1 : b u1 = false) (hb2 : b u2 = false) (hb3 : b u3 = false)
    (hnonflat : b (xorVec (xorVec u1 u2) u3) = true)
    (hord12 : q u2 ≤ q u1) (hord23 : q u3 ≤ q u2)
    (htop : ∀ x : Vec 6, x ≠ u1 → x ≠ u2 → q x ≤ q u3) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := by
  have h1 := bent_cone_pointwise_all_d 3 (by decide) hb (by exact hb0) hsupp hsum hcone u1 hb1
  have h8 : (2 : Int) ^ 3 = 8 := rfl
  rw [h8] at h1
  have htri := bent_cone_d3_nonflat_triangle hb hb0 hnn hsum hcone u1 u2 u3 h12 h13 h23 hb1 hb2 hb3 hnonflat
  -- Bound ∑ q(x)^2 ≤ q1^2 + q2^2 + q3 * (S - q1 - q2)
  have hsq_le : sumVecs (fun x : Vec 6 => q x * q x) ≤
      q u1 * q u1 + q u2 * q u2 + q u3 * (S - q u1 - q u2) := by
    have hpt : ∀ x : Vec 6, q x * q x ≤
        (if x = u1 then q u1 * q u1 - q u3 * q u1 else 0) +
        (if x = u2 then q u2 * q u2 - q u3 * q u2 else 0) + q u3 * q x := by
      intro x
      by_cases hx1 : x = u1
      · subst hx1; rw [if_pos rfl, if_neg h12]; omega
      · by_cases hx2 : x = u2
        · subst hx2; rw [if_neg hx1, if_pos rfl]; omega
        · rw [if_neg hx1, if_neg hx2, Int.zero_add, Int.zero_add]
          have hle := htop x hx1 hx2
          exact Int.mul_le_mul_of_nonneg_right hle (hnn x)
    have hs := sumVecs_mono hpt
    rw [sumVecs_add, sumVecs_add, sumVecs_ite_eq u1, sumVecs_ite_eq u2, sumVecs_mul_left, hsum] at hs
    rw [Int.mul_sub, Int.mul_sub]
    omega
  -- Pure algebraic proof: let q1 = q u1, q2 = q u2, q3 = q u3, x = q2 - q3 ≥ 0, y = q3 ≥ 0,
  -- d = (2S + 6E) - 8*q1 ≥ 8*(x + 2y) ≥ 0.
  -- Multiply by 64 to keep everything integral!
  -- 64 * (q1^2 + q2^2 + q3*(S - q1 - q2)) ≤ 64 * q1^2 + d^2 - 3*d*(8y) + 2*(8y)^2 + (8y)*(8S - 8q1)!
  -- Convex in 8y ∈ [0, d/2], so bounded by max of endpoints 8y = 0 and 8y = d/2!
  have hq1_nn := hnn u1
  have hq2_nn := hnn u2
  have hq3_nn := hnn u3
  have halg : 8 * (q u1 * q u1 + q u2 * q u2 + q u3 * (S - q u1 - q u2)) ≤ S * S + 7 * (E * E) := by
    let Q1 := 8 * q u1
    let X := 8 * (q u2 - q u3)
    let Y := 8 * q u3
    let D := 2 * S + 6 * E - Q1
    have hX0 : 0 ≤ X := by dsimp [X]; omega
    have hY0 : 0 ≤ Y := by dsimp [Y]; omega
    have hXY : X + 2 * Y ≤ D := by dsimp [X, Y, D, Q1]; omega
    have hD0 : 0 ≤ D := by omega
    have hQ1_le : Q1 ≤ S + 7 * E := by dsimp [Q1]; omega
    have hQ1_ge_b3 : 3 * Q1 ≥ Q1 + X + 2 * Y := by dsimp [Q1, X, Y]; omega
    have hQ1_ge_q2 : Q1 ≥ X + Y := by dsimp [Q1, X, Y]; omega
    -- Identity: 64*(q1^2 + q2^2 + q3*(S - q1 - q2)) = Q1^2 + X^2 + X*Y + Y*(8S - Q1)
    have h64_id : 64 * (q u1 * q u1 + q u2 * q u2 + q u3 * (S - q u1 - q u2)) =
        Q1 * Q1 + X * X + X * Y + Y * (8 * S - Q1) := by
      dsimp [Q1, X, Y]
      have a1 : (8 * q u1) * (8 * q u1) = 64 * (q u1 * q u1) := by
        rw [Int.mul_assoc, Int.mul_left_comm (q u1) 8 (q u1), ← Int.mul_assoc]; rfl
      have a2 : (8 * (q u2 - q u3)) * (8 * (q u2 - q u3)) = 64 * ((q u2 - q u3) * (q u2 - q u3)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (q u2 - q u3) 8 (q u2 - q u3), ← Int.mul_assoc]; rfl
      have a3 : (8 * (q u2 - q u3)) * (8 * q u3) = 64 * ((q u2 - q u3) * q u3) := by
        rw [Int.mul_assoc, Int.mul_left_comm (q u2 - q u3) 8 (q u3), ← Int.mul_assoc]; rfl
      have a4 : (8 * q u3) * (8 * S - 8 * q u1) = 64 * (q u3 * (S - q u1)) := by
        have hsub : 8 * S - 8 * q u1 = 8 * (S - q u1) := by rw [Int.mul_sub]
        rw [hsub, Int.mul_assoc, Int.mul_left_comm (q u3) 8 (S - q u1), ← Int.mul_assoc]; rfl
      rw [a1, a2, a3, a4]
      have hquad : q u2 * q u2 + q u3 * (S - q u1 - q u2) =
          (q u2 - q u3) * (q u2 - q u3) + (q u2 - q u3) * q u3 + q u3 * (S - q u1) := by
        repeat (first | rw [Int.sub_mul] | rw [Int.mul_sub])
        rw [Int.mul_comm (q u3) (q u2)]; omega
      rw [Int.add_assoc (q u1 * q u1), hquad, Int.mul_add, Int.mul_add, Int.mul_add]; omega
    -- Step 1: X ≤ D - 2*Y (since X ≥ 0 and Y ≥ 0), so X^2 + X*Y ≤ (D - 2Y)^2 + (D - 2Y)*Y = D^2 - 3DY + 2Y^2
    have hstep1 : X * X + X * Y ≤ (D - 2 * Y) * (D - 2 * Y) + (D - 2 * Y) * Y := by
      have h1' : X * X ≤ (D - 2 * Y) * (D - 2 * Y) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hX0)
          (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
      have h2' : X * Y ≤ (D - 2 * Y) * Y := Int.mul_le_mul_of_nonneg_right (by omega) hY0
      omega
    -- Step 2: 2 * (Q1^2 + (D - 2Y)^2 + (D - 2Y)*Y + Y*(8S - Q1)) is convex in 2Y ∈ [0, D]!
    -- Specifically, f(t) = 2*Q1^2 + 2*D^2 - 3*D*t + t^2 + t*(8S - Q1) for t = 2Y ∈ [0, D].
    -- Since t*(t - D) ≤ 0, f(t) ≤ max(f(0), f(D))!
    have hconv_t : (2 * Y) * (2 * Y - D) ≤ 0 := by
      have hnn' : 0 ≤ (2 * Y) * (D - 2 * Y) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hnn' ⊢; omega
    -- Check f(0) = 2*Q1^2 + 2*D^2 ≤ 16*(S^2 + 7*E^2):
    -- Note 2*Q1^2 + 2*(B - Q1)^2 where B = 2S + 6E, and B/2 ≤ Q1? Wait: if Q1 < B/2, still
    -- Q1^2 + D^2 = Q1^2 + (2S+6E - Q1)^2: since 2*Q1 + X + 2Y? No, Q1 ≥ X + Y and X + 2Y ≤ D doesn't force Q1 ≥ B/2!
    -- Wait: when X = D - 2Y and Y = 0, X = D ≤ Q1 (since Q1 ≥ X + Y = X), SO ACTUALLY we only need Q1 ≥ X!
    -- BETTER: in Step 1 we ALSO have X ≤ Q1 (from Q1 ≥ X + Y), so let U = min(D, Q1 + 2Y)!
    -- Wait: let's bound X ≤ min(Q1 - Y, D - 2Y)!
    -- Even cleaner: 2*(Q1^2 + X^2 + X*Y + Y*(8S - Q1)) ≤ 16*(S^2 + 7*E^2) directly in 2 cases:
    -- Case A: 2*Q1 ≥ 2*S + 6*E (so D ≤ Q1, hence B/2 ≤ Q1 ≤ S + 7E) -> f(0) AND f(D) BOTH ≤ 16*(S^2 + 7*E^2)!
    -- Case B: 2*Q1 ≤ 2*S + 6*E (so Q1 ≤ S + 3E) -> Q1^2 + X^2 + X*Y + Y*(8S - Q1) ≤ Q1^2 + (Q1-Y)^2 + (Q1-Y)*Y + Y*(8S-Q1)
    --   = 2*Q1^2 - Q1*Y + Y*(8S - Q1) = 2*Q1^2 + 2*Y*(4S - Q1)!
    --   Since Y ≤ Q1 and 4S - Q1 ≥ 0: ≤ 2*Q1^2 + 2*Q1*(4S - Q1) = 8*S*Q1? Wait at Q1 = S+3E, 8S(S+3E) > 8(S^2+7E^2)!
    --   Use 3*Y ≤ 2*S + 6*E (since Y ≤ Q2 ≤ Q1 => 3*Y ≤ Q1 + Q2 + Q3 ≤ 2S + 6E)!
    --   AND X + Y ≤ Q1 AND X + 2Y ≤ D!
    by_cases hmid : 2 * S + 6 * E ≤ 2 * Q1
    · -- Case A: D ≤ Q1 (i.e. B/2 ≤ Q1 ≤ A = S + 7E)
      have hconv_Q1 : (2 * Q1 - (2 * S + 6 * E)) * (Q1 - (S + 7 * E)) ≤ 0 := by
        have hnn' : 0 ≤ (2 * Q1 - (2 * S + 6 * E)) * ((S + 7 * E) - Q1) :=
          Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_sub] at hnn' ⊢; omega
      -- f(0) = 2*(Q1^2 + D^2) ≤ 16*(S^2 + 7*E^2)
      have hf0 : 2 * (Q1 * Q1 + D * D) ≤ 16 * (S * S + 7 * (E * E)) := by
        -- 16*(S^2+7E^2) - 2*(Q1^2 + (2S+6E-Q1)^2) = -2*(2*Q1 - (2S+6E))*(Q1 - (S+7E)) + 12*(S-E)^2 - ... wait check!
        -- At Q1 = S+7E: D = S-E, 2*(Q1^2+D^2) = 2*((S+7E)^2+(S-E)^2) = 4S^2 + 24SE + 100E^2 = 16(S^2+7E^2) - 12(S-E)^2!
        -- At 2Q1 = 2S+6E: Q1 = S+3E = D, 2*(Q1^2+D^2) = 4*(S+3E)^2 = 4S^2 + 24SE + 36E^2 = 16(S^2+7E^2) - 12(S-E)^2 - 64E^2!
        -- Exact convex combination! Let B = 2S+6E, A = S+7E.
        -- Notice 2*Q1^2 + 2*(B-Q1)^2 = 4*Q1^2 - 4*B*Q1 + 2*B^2.
        -- And 2*(2Q1 - B)*(Q1 - A) = 4*Q1^2 - (2B + 4A)*Q1 + 2*A*B.
        -- Subtract: (4*Q1^2 - 4*B*Q1 + 2*B^2) - 2*(2Q1 - B)*(Q1 - A) = (4A - 2B)*Q1 + 2*B^2 - 2*A*B
        --   = (4A - 2B)*(Q1 - A) + (4A^2 - 4AB + 2B^2) ... wait 4A - 2B = 16E ≥ 0, and Q1 - A ≤ 0!
        have hlin_Q : (4 * (S + 7 * E) - 2 * (2 * S + 6 * E)) * (Q1 - (S + 7 * E)) ≤ 0 := by
          have hnn' : 0 ≤ (16 * E) * ((S + 7 * E) - Q1) := Int.mul_nonneg (by omega) (by omega)
          have h16 : 4 * (S + 7 * E) - 2 * (2 * S + 6 * E) = 16 * E := by omega
          rw [h16]; rw [Int.mul_sub] at hnn' ⊢; omega
        have hsq_SE : 0 ≤ (S - E) * (S - E) := Int.mul_nonneg (by omega) (by omega)
        -- Expand all squares cleanly!
        dsimp [D] at *
        have e1 : (2 * S + 6 * E - Q1) * (2 * S + 6 * E - Q1) =
            (2 * S + 6 * E) * (2 * S + 6 * E) - 2 * ((2 * S + 6 * E) * Q1) + Q1 * Q1 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm Q1 (2 * S + 6 * E)]; omega
        have e2 : (2 * S + 6 * E) * (2 * S + 6 * E) = 4 * (S * S) + 24 * (S * E) + 36 * (E * E) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 2 S (2 * S), Int.mul_left_comm S 2 S,
              ← Int.mul_assoc 2 2 (S * S), Int.mul_assoc 2 S (6 * E), Int.mul_left_comm S 6 E,
              ← Int.mul_assoc 2 6 (S * E), Int.mul_assoc 6 E (2 * S), Int.mul_left_comm E 2 S,
              ← Int.mul_assoc 6 2 (E * S), Int.mul_comm E S, Int.mul_assoc 6 E (6 * E),
              Int.mul_left_comm E 6 E, ← Int.mul_assoc 6 6 (E * E)]
          have : (2 : Int) * 2 = 4 := rfl; have : (2 : Int) * 6 = 12 := rfl
          have : (6 : Int) * 2 = 12 := rfl; have : (6 : Int) * 6 = 36 := rfl
          omega
        have e3 : (2 * Q1 - (2 * S + 6 * E)) * (Q1 - (S + 7 * E)) =
            2 * (Q1 * Q1) - 2 * (Q1 * (S + 7 * E)) - (2 * S + 6 * E) * Q1 + (2 * S + 6 * E) * (S + 7 * E) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 Q1 Q1, Int.mul_assoc 2 Q1 (S + 7 * E)]; omega
        have e4 : (2 * S + 6 * E) * (S + 7 * E) = 2 * (S * S) + 20 * (S * E) + 42 * (E * E) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 2 S S, Int.mul_assoc 2 S (7 * E),
              Int.mul_left_comm S 7 E, ← Int.mul_assoc 2 7 (S * E), Int.mul_assoc 6 E S, Int.mul_comm E S,
              Int.mul_assoc 6 E (7 * E), Int.mul_left_comm E 7 E, ← Int.mul_assoc 6 7 (E * E)]
          have : (2 : Int) * 7 = 14 := rfl; have : (6 : Int) * 7 = 42 := rfl; omega
        have e5 : (4 * (S + 7 * E) - 2 * (2 * S + 6 * E)) * (Q1 - (S + 7 * E)) =
            16 * (E * Q1) - 16 * (S * E) - 112 * (E * E) := by
          have h16 : 4 * (S + 7 * E) - 2 * (2 * S + 6 * E) = 16 * E := by omega
          rw [h16, Int.mul_sub, Int.mul_add, Int.mul_assoc 16 E Q1, Int.mul_assoc 16 E S, Int.mul_comm E S,
              Int.mul_assoc 16 E (7 * E), Int.mul_left_comm E 7 E, ← Int.mul_assoc 16 7 (E * E)]
          have : (16 : Int) * 7 = 112 := rfl; omega
        have e6 : Q1 * (S + 7 * E) = S * Q1 + 7 * (E * Q1) := by
          rw [Int.mul_add, Int.mul_comm Q1 S, Int.mul_left_comm Q1 7 E, Int.mul_comm Q1 E]
        have e7 : (2 * S + 6 * E) * Q1 = 2 * (S * Q1) + 6 * (E * Q1) := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        have e8 : (S - E) * (S - E) = S * S - 2 * (S * E) + E * E := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm E S]; omega
        rw [e1, e2, e7]
        rw [e3, e4, e6, e7] at hconv_Q1
        rw [e5] at hlin_Q
        rw [e8] at hsq_SE
        omega
      -- f(D) = 2*Q1^2 + D*(8S - Q1) ≤ 16*(S^2 + 7*E^2):
      -- Since f(D) = 3*Q1^2 - (10S+6E)*Q1 + 8*S*(2S+6E) is convex in Q1 ∈ [S+3E, S+7E]:
      -- At Q1 = S+7E: 3(S+7E)^2 - (10S+6E)(S+7E) + 16S^2+48SE = 9S^2+20SE+105E^2 = 16(S^2+7E^2) - 7(S-E)^2 - 14SE + 7S^2? Wait:
      -- Check: 2*(S+7E)^2 + (S-E)*(7S-7E) = 2S^2+28SE+98E^2 + 7S^2-14SE+7E^2 = 9S^2+14SE+105E^2 = 16(S^2+7E^2) - 7(S-E)^2!!
      -- At Q1 = S+3E: 2*(S+3E)^2 + (S+3E)*(7S-3E) = 9S^2+30SE+9E^2 = 16(S^2+7E^2) - 7(S-3E)^2 - 40E^2? Check: 7(S^2-6SE+9E^2)=7S^2-42SE+63E^2, diff = 16S^2-9S^2=7S^2, -30SE, +103E^2!
      have hfD : 2 * (Q1 * Q1) + D * (8 * S - Q1) ≤ 16 * (S * S + 7 * (E * E)) := by
        -- 3*(Q1 - (S+3E))*(Q1 - (S+7E)) ≤ 0!
        have hcq : (Q1 - (S + 3 * E)) * (Q1 - (S + 7 * E)) ≤ 0 := by
          have hnn' : 0 ≤ (Q1 - (S + 3 * E)) * ((S + 7 * E) - Q1) := Int.mul_nonneg (by omega) (by omega)
          rw [Int.mul_sub] at hnn' ⊢; omega
        -- Linear remainder: (3*Q1^2 - (10S+6E)*Q1 + 16S^2+48SE) - 3*(Q1-(S+3E))*(Q1-(S+7E))
        --   = (24E - 4S)*Q1 + 13S^2 + 18SE - 63E^2!
        -- Value at Q1=S+3E: (24E-4S)(S+3E)+13S^2+18SE-63E^2 = 9S^2+30SE+9E^2 ≤ 16S^2+112E^2!
        -- Value at Q1=S+7E: (24E-4S)(S+7E)+13S^2+18SE-63E^2 = 9S^2+14SE+105E^2 ≤ 16S^2+112E^2!
        -- Since linear in Q1 ∈ [S+3E, S+7E], max of endpoints ≤ 16S^2+112E^2!
        have hrem1 : 9 * (S * S) + 30 * (S * E) + 9 * (E * E) ≤ 16 * (S * S + 7 * (E * E)) := by
          have h3' : 0 ≤ E * E := int_sq_nonneg E
          have h4' : 0 ≤ S * E := Int.mul_nonneg (by omega) hE0
          have h5' : 0 ≤ (S - 3 * E) * (S - 3 * E) := int_sq_nonneg (S - 3 * E)
          have e5' : (S - 3 * E) * (S - 3 * E) = S * S - 6 * (S * E) + 9 * (E * E) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 3 E (3 * E), Int.mul_left_comm E 3 E,
                ← Int.mul_assoc 3 3 (E * E), Int.mul_assoc 3 E S, Int.mul_comm E S,
                Int.mul_left_comm S 3 E]; have : (3 : Int) * 3 = 9 := rfl; omega
          rw [e5'] at h5'; omega
        have hrem2 : 9 * (S * S) + 14 * (S * E) + 105 * (E * E) ≤ 16 * (S * S + 7 * (E * E)) := by
          have h5' : 0 ≤ (S - E) * (S - E) := Int.mul_nonneg (by omega) (by omega)
          have e5' : (S - E) * (S - E) = S * S - 2 * (S * E) + E * E := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm E S]; omega
          rw [e5'] at h5'; omega
        have hlin_bd : (24 * E - 4 * S) * Q1 + 13 * (S * S) + 18 * (S * E) - 63 * (E * E) ≤
            16 * (S * S + 7 * (E * E)) := by
          by_cases hsign : 0 ≤ 24 * E - 4 * S
          · have hm := Int.mul_le_mul_of_nonneg_left hQ1_le hsign
            have hexp : (24 * E - 4 * S) * (S + 7 * E) = -4 * (S * S) - 4 * (S * E) + 168 * (E * E) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 24 E S, Int.mul_comm E S,
                  Int.mul_assoc 24 E (7 * E), Int.mul_left_comm E 7 E, ← Int.mul_assoc 24 7 (E * E),
                  Int.mul_assoc 4 S S, Int.mul_assoc 4 S (7 * E), Int.mul_left_comm S 7 E,
                  ← Int.mul_assoc 4 7 (S * E)]
              have : (24 : Int) * 7 = 168 := rfl; have : (4 : Int) * 7 = 28 := rfl; omega
            rw [hexp] at hm; omega
          · have hge : S + 3 * E ≤ Q1 := by omega
            have hm := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ 4 * S - 24 * E)
            have hexp1 : (4 * S - 24 * E) * Q1 = -((24 * E - 4 * S) * Q1) := by
              rw [Int.sub_mul, Int.sub_mul]; omega
            have hexp2 : (4 * S - 24 * E) * (S + 3 * E) = 4 * (S * S) - 12 * (S * E) - 72 * (E * E) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 4 S S, Int.mul_assoc 4 S (3 * E),
                  Int.mul_left_comm S 3 E, ← Int.mul_assoc 4 3 (S * E), Int.mul_assoc 24 E S, Int.mul_comm E S,
                  Int.mul_assoc 24 E (3 * E), Int.mul_left_comm E 3 E, ← Int.mul_assoc 24 3 (E * E)]
              have : (4 : Int) * 3 = 12 := rfl; have : (24 : Int) * 3 = 72 := rfl; omega
            rw [hexp1, hexp2] at hm; omega
        have hexp_fD : 2 * (Q1 * Q1) + D * (8 * S - Q1) =
            3 * ((Q1 - (S + 3 * E)) * (Q1 - (S + 7 * E))) +
            ((24 * E - 4 * S) * Q1 + 13 * (S * S) + 18 * (S * E) - 63 * (E * E)) := by
          dsimp [D]
          repeat (first | rw [Int.add_mul] | rw [Int.sub_mul] | rw [Int.mul_add] | rw [Int.mul_sub])
          have h1' : (2 * S) * (8 * S) = 16 * (S * S) := by
            rw [Int.mul_assoc, Int.mul_left_comm S 8 S, ← Int.mul_assoc]; rfl
          have h2' : (6 * E) * (8 * S) = 48 * (S * E) := by
            rw [Int.mul_assoc, Int.mul_left_comm E 8 S, ← Int.mul_assoc, Int.mul_comm E S]; rfl
          have h3' : (2 * S) * Q1 = 2 * (S * Q1) := Int.mul_assoc _ _ _
          have h4' : (6 * E) * Q1 = 6 * (E * Q1) := Int.mul_assoc _ _ _
          have h5' : Q1 * (8 * S) = 8 * (S * Q1) := by rw [Int.mul_left_comm, Int.mul_comm Q1 S]
          have h6' : (24 * E) * Q1 = 24 * (E * Q1) := Int.mul_assoc _ _ _
          have h7' : (4 * S) * Q1 = 4 * (S * Q1) := Int.mul_assoc _ _ _
          have h8' : Q1 * S = S * Q1 := Int.mul_comm _ _
          have h9' : Q1 * (7 * E) = 7 * (E * Q1) := by rw [Int.mul_left_comm, Int.mul_comm Q1 E]
          have h10' : (3 * E) * Q1 = 3 * (E * Q1) := Int.mul_assoc _ _ _
          have h11' : S * (7 * E) = 7 * (S * E) := by rw [Int.mul_left_comm]
          have h12' : (3 * E) * S = 3 * (S * E) := by rw [Int.mul_assoc, Int.mul_comm E S]
          have h13' : (3 * E) * (7 * E) = 21 * (E * E) := by
            rw [Int.mul_assoc, Int.mul_left_comm E 7 E, ← Int.mul_assoc]; rfl
          rw [h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13']
          omega
        rw [hexp_fD]; omega
      -- Combine f(0) and f(D) via convexity in t = 2Y ∈ [0, D]!
      have hexp_t : 2 * (Q1 * Q1 + (D - 2 * Y) * (D - 2 * Y) + (D - 2 * Y) * Y + Y * (8 * S - Q1)) =
          (2 * Y) * (2 * Y - D) + 2 * (Q1 * Q1 + D * D) + (2 * Y) * ((8 * S - Q1) - 2 * D) := by
        have h5' : (2 * Y) * (8 * S - Q1) = 2 * (Y * (8 * S - Q1)) := Int.mul_assoc _ _ _
        have h6' : (2 * Y) * (2 * D) = 4 * (D * Y) := by
          rw [Int.mul_assoc, Int.mul_left_comm Y 2 D, ← Int.mul_assoc, Int.mul_comm Y D]; rfl
        rw [Int.mul_sub (2 * Y) (8 * S - Q1) (2 * D), h5', h6']
        rw [Int.sub_mul D (2 * Y) (D - 2 * Y), Int.mul_sub D D (2 * Y), Int.mul_sub (2 * Y) D (2 * Y),
            Int.sub_mul D (2 * Y) Y, Int.mul_sub (2 * Y) (2 * Y) D]
        have h1' : (2 * Y) * D = 2 * (D * Y) := by rw [Int.mul_assoc, Int.mul_comm Y D]
        have h2' : (2 * Y) * (2 * Y) = 4 * (Y * Y) := by
          rw [Int.mul_assoc, Int.mul_left_comm Y 2 Y, ← Int.mul_assoc]; rfl
        have h3' : D * (2 * Y) = 2 * (D * Y) := by rw [Int.mul_left_comm]
        have h4' : (2 * Y) * Y = 2 * (Y * Y) := Int.mul_assoc _ _ _
        rw [h1', h2', h3', h4']; omega
      have hbd_2 : 2 * (Q1 * Q1 + (D - 2 * Y) * (D - 2 * Y) + (D - 2 * Y) * Y + Y * (8 * S - Q1)) ≤
          16 * (S * S + 7 * (E * E)) := by
        rw [hexp_t]
        by_cases hsgn : 0 ≤ (8 * S - Q1) - 2 * D
        · have hm := Int.mul_le_mul_of_nonneg_right (by omega : 2 * Y ≤ D) hsgn
          rw [Int.mul_sub D (8 * S - Q1) (2 * D)] at hm
          have h2D : D * (2 * D) = 2 * (D * D) := Int.mul_left_comm _ _ _
          rw [h2D] at hm; omega
        · have hm : (2 * Y) * ((8 * S - Q1) - 2 * D) ≤ 0 := by
            have hnn' : 0 ≤ (2 * Y) * (2 * D - (8 * S - Q1)) := Int.mul_nonneg (by omega) (by omega)
            rw [Int.mul_sub] at hnn' ⊢; omega
          omega
      omega
    · -- Case B: 2*Q1 < 2*S + 6*E, i.e., Q1 ≤ S + 3*E!
      -- Notice Q1^2 + X^2 + X*Y + Y*(8S - Q1) with X + Y ≤ Q1 (since q2 ≤ q1) and 3*Y ≤ 2*S + 6*E!
      -- Since X ≤ Q1 - Y and X ≥ 0:
      --   X^2 + X*Y ≤ (Q1 - Y)^2 + (Q1 - Y)*Y = Q1^2 - Q1*Y!
      -- Therefore:
      --   Q1^2 + X^2 + X*Y + Y*(8S - Q1) ≤ 2*Q1^2 + Y*(8S - 2*Q1)!
      -- WAIT: 8S - 2*Q1 ≥ 0 (since Q1 ≤ S + 3E ≤ 4S), and Y ≤ Q1 AND 3*Y ≤ 2*S + 6*E!
      -- Even better: 2*Q1^2 + Y*(8S - 2*Q1) = 2*Q1*(Q1 - Y) + 8*S*Y!
      -- Since Q1 ≤ S + 3E and Q1 + 2*Y ≤ 2*S + 6*E (from q1 + 2*q3 ≤ q1 + q2 + q3 ≤ b):
      --   Wait: 2*Y ≤ 2*S + 6*E - Q1!
      --   So 2*Q1^2 + Y*(8S - 2*Q1) ≤ 2*Q1^2 + ((2S + 6E - Q1)/2)*(8S - 2*Q1)
      --     = 3*Q1^2 - (6S + 6E)*Q1 + 8*S*(S + 3*E) = 3*Q1^2 - 6*(S+E)*Q1 + 8*S^2 + 24*S*E!
      --   Wait: let's check THIS quadratic on Q1 ∈ [0, S + 3E]!!
      --   - At Q1 = S + 3E: 3(S+3E)^2 - 6(S+E)(S+3E) + 8S^2 + 24SE = 5S^2 + 18SE + 9E^2 ≤ 8S^2 + 56E^2!
      --     (Diff = 3S^2 - 18SE + 47E^2 = 3(S - 3E)^2 + 20E^2 ≥ 0!!)
      --   - At Q1 = 0: 8S^2 + 24SE > 8S^2 + 56E^2! Wait: at Q1 = 0, Y ≤ Q1 = 0, NOT (2S+6E)/2!
      --   SO USE: Y ≤ min(Q1, (2S + 6E - Q1)/2)!
      --   Subcase B1: 3*Q1 ≤ 2*S + 6*E (so Y ≤ Q1):
      --     2*Q1^2 + Y*(8S - 2*Q1) ≤ 2*Q1^2 + Q1*(8S - 2*Q1) = 8*S*Q1 ≤ 8*S*((2S+6E)/3)!
      --     Check 3*(8*S*Q1) ≤ 3*(8*S^2 + 56*E^2) <=> 16*S^2 + 48*S*E ≤ 24*S^2 + 168*E^2
      --       <=> 0 ≤ 8*(S - 3*E)^2 + 96*E^2!! **1 LINE!!**
      --   Subcase B2: 2*S + 6*E ≤ 3*Q1 ≤ 3*(S + 3*E) (so 2*Y ≤ 2*S + 6*E - Q1):
      --     Multiply by 2: 4*Q1^2 + (2*Y)*(8S - 2*Q1) ≤ 4*Q1^2 + (2S+6E - Q1)*(8S - 2*Q1)
      --       = 6*Q1^2 - 12*(S+E)*Q1 + 16*S^2 + 48*S*E!
      --     Convex in Q1 on [(2S+6E)/3, S+3E]!
      --     At Q1 = S+3E: 10S^2 + 36SE + 18E^2 ≤ 16S^2 + 112E^2 (diff = 6(S-3E)^2 + 40E^2 ≥ 0!!).
      --     At 3*Q1 = 2S+6E: 2Y = 2*Q1 => same as Subcase B1 = 8*S*Q1 ≤ 8*S^2 + 56*E^2!!
      have hX_le : X ≤ Q1 - Y := by omega
      have hstepB : X * X + X * Y ≤ (Q1 - Y) * (Q1 - Y) + (Q1 - Y) * Y := by
        have h1' : X * X ≤ (Q1 - Y) * (Q1 - Y) :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left hX_le hX0)
            (Int.mul_le_mul_of_nonneg_right hX_le (by omega))
        have h2' : X * Y ≤ (Q1 - Y) * Y := Int.mul_le_mul_of_nonneg_right hX_le hY0
        omega
      have hsimpB : Q1 * Q1 + (Q1 - Y) * (Q1 - Y) + (Q1 - Y) * Y + Y * (8 * S - Q1) =
          2 * (Q1 * Q1) + Y * (8 * S - 2 * Q1) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.mul_sub Y (8 * S) (2 * Q1)]
        have h1' : Y * (2 * Q1) = 2 * (Q1 * Y) := by rw [Int.mul_left_comm, Int.mul_comm Y Q1]
        have h2' : Y * Q1 = Q1 * Y := Int.mul_comm _ _
        rw [h1', h2']; omega
      have h8S_ge : 0 ≤ 8 * S - 2 * Q1 := by omega
      by_cases hB1 : 3 * Q1 ≤ 2 * S + 6 * E
      · have hYQ1 : Y ≤ Q1 := by omega
        have hm1 : Y * (8 * S - 2 * Q1) ≤ Q1 * (8 * S - 2 * Q1) := Int.mul_le_mul_of_nonneg_right hYQ1 h8S_ge
        have hsimp : 2 * (Q1 * Q1) + Q1 * (8 * S - 2 * Q1) = 8 * (S * Q1) := by
          rw [Int.mul_sub, Int.mul_left_comm Q1 8 S, Int.mul_comm Q1 S, Int.mul_left_comm Q1 2 Q1]; omega
        have h3SQ : 3 * (8 * (S * Q1)) ≤ 8 * S * (2 * S + 6 * E) := by
          have h1' : 3 * (S * Q1) = S * (3 * Q1) := by rw [Int.mul_left_comm]
          have hm2 := Int.mul_le_mul_of_nonneg_left hB1 (by omega : 0 ≤ 8 * S)
          rw [Int.mul_assoc 8 S (3 * Q1)] at hm2
          have h2' : 3 * (8 * (S * Q1)) = 8 * (S * (3 * Q1)) := by rw [Int.mul_left_comm 3 8, h1']
          rw [← Int.mul_assoc 8 S (3 * Q1)] at hm2
          have h3' : 8 * (S * (3 * Q1)) = 8 * S * (3 * Q1) := (Int.mul_assoc 8 S (3 * Q1)).symm
          omega
        have hexp : 8 * S * (2 * S + 6 * E) = 16 * (S * S) + 48 * (S * E) := by
          rw [Int.mul_add, Int.mul_assoc 8 S (2 * S), Int.mul_left_comm S 2 S, ← Int.mul_assoc 8 2 (S * S),
              Int.mul_assoc 8 S (6 * E), Int.mul_left_comm S 6 E, ← Int.mul_assoc 8 6 (S * E)]
          have : (8 : Int) * 2 = 16 := rfl; have : (8 : Int) * 6 = 48 := rfl; omega
        have hsq : 0 ≤ (S - 3 * E) * (S - 3 * E) := int_sq_nonneg (S - 3 * E)
        have hsq_e : (S - 3 * E) * (S - 3 * E) = S * S - 6 * (S * E) + 9 * (E * E) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 3 E (3 * E), Int.mul_left_comm E 3 E,
              ← Int.mul_assoc 3 3 (E * E), Int.mul_assoc 3 E S, Int.mul_comm E S,
              Int.mul_left_comm S 3 E]; have : (3 : Int) * 3 = 9 := rfl; omega
        have hE2 : 0 ≤ E * E := Int.mul_nonneg hE0 hE0
        rw [hsq_e] at hsq; rw [hexp] at h3SQ
        omega
      · -- Subcase B2: 2*S + 6*E < 3*Q1 and Q1 ≤ S + 3*E, with 2*Y ≤ 2*S + 6*E - Q1
        have h2Y : 2 * Y ≤ 2 * S + 6 * E - Q1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_right h2Y h8S_ge
        have hcq : (3 * Q1 - (2 * S + 6 * E)) * (Q1 - (S + 3 * E)) ≤ 0 := by
          have hnn' : 0 ≤ (3 * Q1 - (2 * S + 6 * E)) * ((S + 3 * E) - Q1) := Int.mul_nonneg (by omega) (by omega)
          rw [Int.mul_sub] at hnn' ⊢; omega
        -- 6*Q1^2 - 12*(S+E)*Q1 + 16*S^2 + 48*S*E = 2*(3Q1 - (2S+6E))*(Q1 - (S+3E)) + ...
        -- Compute remainder: 6*Q1^2 - 12(S+E)Q1 + 16S^2+48SE - (6Q1^2 - (10S+30E)Q1 + 4S^2+24SE+36E^2)
        --   = (18E - 2S)*Q1 + 12S^2 + 24SE - 36E^2!
        -- Wait: linear in Q1 ∈ [(2S+6E)/3, S+3E]!
        -- At Q1 = S+3E: (18E-2S)(S+3E) + 12S^2+24SE-36E^2 = 10S^2+36SE+18E^2 ≤ 16S^2+112E^2!
        -- At 3*Q1 = 2S+6E: 3*LHS = (18E-2S)(2S+6E) + 36S^2+72SE-108E^2 = 32S^2+96SE ≤ 48S^2+336E^2!
        have hsq : 0 ≤ (S - 3 * E) * (S - 3 * E) := int_sq_nonneg (S - 3 * E)
        have hsq_e : (S - 3 * E) * (S - 3 * E) = S * S - 6 * (S * E) + 9 * (E * E) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 3 E (3 * E), Int.mul_left_comm E 3 E,
              ← Int.mul_assoc 3 3 (E * E), Int.mul_assoc 3 E S, Int.mul_comm E S,
              Int.mul_left_comm S 3 E]; have : (3 : Int) * 3 = 9 := rfl; omega
        have hE2 : 0 ≤ E * E := Int.mul_nonneg hE0 hE0
        rw [hsq_e] at hsq
        have hlin_B2 : 3 * ((18 * E - 2 * S) * Q1 + 12 * (S * S) + 24 * (S * E) - 36 * (E * E)) ≤
            3 * (16 * (S * S + 7 * (E * E))) := by
          by_cases hsgn : 0 ≤ 18 * E - 2 * S
          · have h1' := Int.mul_le_mul_of_nonneg_left (by omega : Q1 ≤ S + 3 * E) hsgn
            have e1' : (18 * E - 2 * S) * (S + 3 * E) = -2 * (S * S) + 12 * (S * E) + 54 * (E * E) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 18 E S, Int.mul_comm E S,
                  Int.mul_assoc 18 E (3 * E), Int.mul_left_comm E 3 E, ← Int.mul_assoc 18 3 (E * E),
                  Int.mul_assoc 2 S S, Int.mul_assoc 2 S (3 * E), Int.mul_left_comm S 3 E,
                  ← Int.mul_assoc 2 3 (S * E)]
              have : (18 : Int) * 3 = 54 := rfl; have : (2 : Int) * 3 = 6 := rfl; omega
            rw [e1'] at h1'; omega
          · have h1' := Int.mul_le_mul_of_nonneg_left (by omega : 2 * S + 6 * E ≤ 3 * Q1) (by omega : 0 ≤ 2 * S - 18 * E)
            have e1' : (2 * S - 18 * E) * (3 * Q1) = -(3 * ((18 * E - 2 * S) * Q1)) := by
              rw [Int.mul_left_comm (2 * S - 18 * E) 3 Q1, Int.sub_mul, Int.sub_mul]; omega
            have e2' : (2 * S - 18 * E) * (2 * S + 6 * E) = 4 * (S * S) - 24 * (S * E) - 108 * (E * E) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 2 S (2 * S), Int.mul_left_comm S 2 S,
                  ← Int.mul_assoc 2 2 (S * S), Int.mul_assoc 2 S (6 * E), Int.mul_left_comm S 6 E,
                  ← Int.mul_assoc 2 6 (S * E), Int.mul_assoc 18 E (2 * S), Int.mul_left_comm E 2 S,
                  ← Int.mul_assoc 18 2 (E * S), Int.mul_comm E S, Int.mul_assoc 18 E (6 * E),
                  Int.mul_left_comm E 6 E, ← Int.mul_assoc 18 6 (E * E)]
              have : (2 : Int) * 2 = 4 := rfl; have : (2 : Int) * 6 = 12 := rfl
              have : (18 : Int) * 2 = 36 := rfl; have : (18 : Int) * 6 = 108 := rfl; omega
            rw [e1', e2'] at h1'; omega
        have hexp_B2 : 4 * (Q1 * Q1) + (2 * S + 6 * E - Q1) * (8 * S - 2 * Q1) =
            2 * ((3 * Q1 - (2 * S + 6 * E)) * (Q1 - (S + 3 * E))) +
            ((18 * E - 2 * S) * Q1 + 12 * (S * S) + 24 * (S * E) - 36 * (E * E)) := by
          repeat (first | rw [Int.add_mul] | rw [Int.sub_mul] | rw [Int.mul_add] | rw [Int.mul_sub])
          have h1' : (2 * S) * (8 * S) = 16 * (S * S) := by
            rw [Int.mul_assoc, Int.mul_left_comm S 8 S, ← Int.mul_assoc]; rfl
          have h2' : (6 * E) * (8 * S) = 48 * (S * E) := by
            rw [Int.mul_assoc, Int.mul_left_comm E 8 S, ← Int.mul_assoc, Int.mul_comm E S]; rfl
          have h3' : (2 * S) * (2 * Q1) = 4 * (S * Q1) := by
            rw [Int.mul_assoc, Int.mul_left_comm S 2 Q1, ← Int.mul_assoc]; rfl
          have h4' : (6 * E) * (2 * Q1) = 12 * (E * Q1) := by
            rw [Int.mul_assoc, Int.mul_left_comm E 2 Q1, ← Int.mul_assoc]; rfl
          have h5' : Q1 * (8 * S) = 8 * (S * Q1) := by rw [Int.mul_left_comm, Int.mul_comm Q1 S]
          have h6' : Q1 * (2 * Q1) = 2 * (Q1 * Q1) := Int.mul_left_comm _ _ _
          have h7' : (3 * Q1) * Q1 = 3 * (Q1 * Q1) := Int.mul_assoc _ _ _
          have h8' : (3 * Q1) * S = 3 * (S * Q1) := by rw [Int.mul_assoc, Int.mul_comm Q1 S]
          have h9' : (3 * Q1) * (3 * E) = 9 * (E * Q1) := by
            rw [Int.mul_assoc, Int.mul_left_comm Q1 3 E, ← Int.mul_assoc, Int.mul_comm Q1 E]; rfl
          have h10' : (2 * S) * Q1 = 2 * (S * Q1) := Int.mul_assoc _ _ _
          have h11' : (6 * E) * Q1 = 6 * (E * Q1) := Int.mul_assoc _ _ _
          have h12' : (2 * S) * S = 2 * (S * S) := Int.mul_assoc _ _ _
          have h13' : (2 * S) * (3 * E) = 6 * (S * E) := by
            rw [Int.mul_assoc, Int.mul_left_comm S 3 E, ← Int.mul_assoc]; rfl
          have h14' : (6 * E) * S = 6 * (S * E) := by rw [Int.mul_assoc, Int.mul_comm E S]
          have h15' : (6 * E) * (3 * E) = 18 * (E * E) := by
            rw [Int.mul_assoc, Int.mul_left_comm E 3 E, ← Int.mul_assoc]; rfl
          have h16' : (18 * E) * Q1 = 18 * (E * Q1) := Int.mul_assoc _ _ _
          have h17' : (2 * S) * Q1 = 2 * (S * Q1) := Int.mul_assoc _ _ _
          rw [h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15', h16']
          omega
        have h2Y_mul : (2 * Y) * (8 * S - 2 * Q1) = 2 * (Y * (8 * S - 2 * Q1)) := Int.mul_assoc _ _ _
        rw [h2Y_mul] at hm
        omega
  omega

/-- Linear map transpose helper for arbitrary `k`-flats in `Vec (2 * d)`. -/
def linMapT {k m : Nat} (L : Vec k → Vec m) (a : Vec m) : Vec k :=
  fun i => dot a (L (basisVec i))

theorem dot_linMap {k m : Nat} (L : Vec k → Vec m)
    (hlin : ∀ z1 z2 : Vec k, L (xorVec z1 z2) = xorVec (L z1) (L z2))
    (a : Vec m) (z : Vec k) :
    dot a (L z) = dot (linMapT L a) z :=
  vec_decomp_basis (fun z => dot a (L z)) (fun x y => by dsimp only; rw [hlin, dot_xor_right]) z

/-- **THEOREM 9 (`bent_cone_k_flat_all_d` — Universal All-`d`, All-`k` Flat Bound on the Bent Cone):**
    For EVERY `d ≥ 1`, EVERY `k`, EVERY bent function `b : Vec (2*d) → Bool` with `W_b(0) = 2^d`,
    EVERY Bent-Cone vector `q ≥ 0` supported on `B_+` with `∑ q = S` and `s_b(a) * W_q(a) ≥ -E` (`a ≠ 0`),
    and EVERY affine `k`-flat `F = {u0 ⊕ L(z) : z ∈ Vec k} ⊂ B_+` (`L` injective linear):
    `2^d * ∑_{z : Vec k} q (u0 ⊕ L z) ≤ 2^k * S + (2^d - 2^k) * E`! -/
theorem bent_cone_k_flat_all_d (d k : Nat)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a)
    (u0 : Vec (2 * d)) (L : Vec k → Vec (2 * d))
    (hlin : ∀ z1 z2 : Vec k, L (xorVec z1 z2) = xorVec (L z1) (L z2))
    (hinj : ∀ z1 z2 : Vec k, L z1 = L z2 → z1 = z2)
    (hF : ∀ z : Vec k, b (xorVec u0 (L z)) = false) :
    (2 : Int) ^ d * sumVecs (fun z : Vec k => q (xorVec u0 (L z))) ≤
      (2 : Int) ^ k * S + ((2 : Int) ^ d - (2 : Int) ^ k) * E := by
  have hpos := int_pow_pos d
  have hsb0 : bentSign b (zeroVec (2 * d)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by omega)]
  have hL0 : L (zeroVec k) = zeroVec (2 * d) := by
    have h := hlin (zeroVec k) (zeroVec k); rw [xorVec_self, xorVec_self] at h; exact h
  -- Nonnegative weight: w(a) = (1 - s_b(a) * (-1)^(a · u0)) * ∑_z (-1)^(a · L z) ≥ 0!
  have hchi_nn : ∀ a : Vec (2 * d), 0 ≤ sumVecs (fun z : Vec k => sign (dot a (L z))) := by
    intro a
    rw [sumVecs_congr (fun z => by rw [dot_linMap L hlin a z]), sumVecs_sign_dot (linMapT L a)]
    split
    · have := int_pow_pos k; omega
    · omega
  have hnonneg : 0 ≤ sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u0)) * sumVecs (fun z : Vec k => sign (dot a (L z))) *
      (bentSign b a * walsh q a + E)) := by
    apply sumVecs_nonneg; intro a
    by_cases ha : a = zeroVec (2 * d)
    · rw [ha, hsb0, dot_zero_left, sign_false]; simp
    · have hw1 : 0 ≤ 1 - bentSign b a * sign (dot a u0) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u0 <;> simp [sign]
      exact Int.mul_nonneg (Int.mul_nonneg hw1 (hchi_nn a)) (by have := hcone a ha; omega)
  -- Expand into 4 terms via sumVecs_swap over z : Vec k!
  have hexp : sumVecs (fun a : Vec (2 * d) =>
        (1 - bentSign b a * sign (dot a u0)) * sumVecs (fun z : Vec k => sign (dot a (L z))) *
        (bentSign b a * walsh q a + E)) =
      sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => sign (dot a (L z)) * (bentSign b a * walsh q a))) -
      sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a (xorVec u0 (L z))))) +
      E * sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => sign (dot a (L z)))) -
      E * sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a (xorVec u0 (L z))))) := by
    have hpull : sumVecs (fun a : Vec (2 * d) =>
          (1 - bentSign b a * sign (dot a u0)) * sumVecs (fun z : Vec k => sign (dot a (L z))) *
          (bentSign b a * walsh q a + E)) =
        sumVecs (fun a : Vec (2 * d) => sumVecs (fun z : Vec k =>
          sign (dot a (L z)) * (bentSign b a * walsh q a) -
          walsh q a * sign (dot a (xorVec u0 (L z))) +
          E * sign (dot a (L z)) -
          E * (bentSign b a * sign (dot a (xorVec u0 (L z)))))) := by
      apply sumVecs_congr; intro a
      rw [← sumVecs_mul_left, ← sumVecs_mul_right]
      apply sumVecs_congr; intro z
      rw [dot_xor_right, sign_xor]
      rcases bentSign_cases b a with hs | hs <;> rw [hs] <;>
        cases dot a u0 <;> cases dot a (L z) <;> simp [sign] <;> omega
    rw [hpull, sumVecs_swap]
    have hsplit : ∀ z : Vec k,
        sumVecs (fun a : Vec (2 * d) =>
          sign (dot a (L z)) * (bentSign b a * walsh q a) -
          walsh q a * sign (dot a (xorVec u0 (L z))) +
          E * sign (dot a (L z)) -
          E * (bentSign b a * sign (dot a (xorVec u0 (L z))))) =
        sumVecs (fun a : Vec (2 * d) => sign (dot a (L z)) * (bentSign b a * walsh q a)) -
        sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a (xorVec u0 (L z)))) +
        E * sumVecs (fun a : Vec (2 * d) => sign (dot a (L z))) -
        E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a (xorVec u0 (L z)))) := by
      intro z; rw [sumVecs_sub, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_mul_left]
    rw [sumVecs_congr hsplit, sumVecs_sub, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_mul_left]
  rw [hexp] at hnonneg
  -- Term 1 ≤ 2^k * (2^d * S)
  have ht1 : sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => sign (dot a (L z)) * (bentSign b a * walsh q a))) ≤
      (2 : Int) ^ k * ((2 : Int) ^ d * S) := by
    have h := sumVecs_mono (fun z : Vec k => bent_cone_shifted_dual_le hb hnn hsum (L z))
    rw [sumVecs_const] at h; exact h
  -- Term 2 = 2^(2d) * ∑_z q(u0 ⊕ L z)
  have ht2 : sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a (xorVec u0 (L z))))) =
      (2 : Int) ^ (2 * d) * sumVecs (fun z : Vec k => q (xorVec u0 (L z))) := by
    rw [sumVecs_congr (fun z => walsh_involution q (xorVec u0 (L z))), sumVecs_mul_left]
  -- Term 3 = 2^(2d)
  have ht3 : sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => sign (dot a (L z)))) = (2 : Int) ^ (2 * d) := by
    have h1 : sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => sign (dot a (L z)))) =
        sumVecs (fun z : Vec k => if z = zeroVec k then (2 : Int) ^ (2 * d) else 0) := by
      apply sumVecs_congr; intro z
      rw [sumVecs_congr (fun a => by rw [dot_comm]), sumVecs_sign_dot (L z)]
      by_cases hz : z = zeroVec k
      · rw [hz, hL0, if_pos rfl, if_pos rfl]
      · have hnz : L z ≠ zeroVec (2 * d) := by
          intro h'; apply hz; exact hinj z (zeroVec k) (by rw [h', hL0])
        rw [if_neg hnz, if_neg hz]
    rw [h1, sumVecs_ite_eq (zeroVec k)]
  -- Term 4 = 2^k * 2^d
  have ht4 : sumVecs (fun z : Vec k => sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a (xorVec u0 (L z))))) =
      (2 : Int) ^ k * (2 : Int) ^ d := by
    rw [sumVecs_congr (fun z => by rw [bentSign_walsh hb (xorVec u0 (L z)), hF z, sign_false, Int.mul_one]),
        sumVecs_const]
  rw [ht2, ht3, ht4] at hnonneg
  have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
    have he : 2 * d = d + d := by omega
    rw [he, int_pow_add]
  rw [h2d] at hnonneg
  have hmul : (2 : Int) ^ d * ((2 : Int) ^ d * sumVecs (fun z : Vec k => q (xorVec u0 (L z)))) ≤
      (2 : Int) ^ d * ((2 : Int) ^ k * S + ((2 : Int) ^ d - (2 : Int) ^ k) * E) := by
    have hR : (2 : Int) ^ d * ((2 : Int) ^ k * S + ((2 : Int) ^ d - (2 : Int) ^ k) * E) =
        (2 : Int) ^ k * ((2 : Int) ^ d * S) + E * ((2 : Int) ^ d * (2 : Int) ^ d) -
        E * ((2 : Int) ^ k * (2 : Int) ^ d) := by
      have e1 : (2 : Int) ^ d * ((2 : Int) ^ d * E) = E * ((2 : Int) ^ d * (2 : Int) ^ d) := by
        rw [Int.mul_comm ((2 : Int) ^ d) E, Int.mul_left_comm]
      have e2 : (2 : Int) ^ d * ((2 : Int) ^ k * E) = E * ((2 : Int) ^ k * (2 : Int) ^ d) := by
        rw [Int.mul_comm ((2 : Int) ^ k) E, Int.mul_left_comm, Int.mul_comm ((2 : Int) ^ d) ((2 : Int) ^ k)]
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_left_comm ((2 : Int) ^ d) ((2 : Int) ^ k) S, e1, e2]; omega
    have hL : (2 : Int) ^ d * ((2 : Int) ^ d * sumVecs (fun z : Vec k => q (xorVec u0 (L z)))) =
        (2 : Int) ^ d * (2 : Int) ^ d * sumVecs (fun z : Vec k => q (xorVec u0 (L z))) :=
      (Int.mul_assoc _ _ _).symm
    rw [hR, hL]; omega
  exact Int.le_of_mul_le_mul_left hmul hpos

private theorem exists_dot_true {d : Nat} {a : Vec d} (hne : a ≠ zeroVec d) :
    ∃ z1 : Vec d, dot a z1 = true := by
  apply Classical.byContradiction; intro hno
  apply hne; funext i
  have h1 := dot_basis_left i a
  rw [dot_comm] at h1
  cases ha : a i
  · rfl
  · exfalso; apply hno; exact ⟨basisVec i, by rw [h1, ha]⟩

/-- **THEOREM 10 (`bent_cone_dflat_support_all_d` — Universal All-`d` `d`-Flat Support Bent-Cone Theorem):**
    For EVERY `d ≥ 1`, EVERY bent function `b : Vec (2*d) → Bool` with `W_b(0) = 2^d`,
    EVERY affine `d`-flat `H = {u0 ⊕ L(z) : z ∈ Vec d} ⊂ B_+` (`L` injective linear), and
    EVERY Bent-Cone vector `q ≥ 0` supported on `H` with `∑ q = S` and `s_b(α) * W_q(α) ≥ -E` (`α ≠ 0`):
    **`2^d * ∑_{z : Vec d} q(u0 ⊕ L z)^2 ≤ S^2 + (2^d - 1) * E^2`** for ALL `E ≥ 0`! -/
theorem bent_cone_dflat_support_all_d (d : Nat) (_hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (_hE0 : 0 ≤ E)
    (hsum : sumVecs q = S)
    (hcone : ∀ α : Vec (2 * d), α ≠ zeroVec (2 * d) → -E ≤ bentSign b α * walsh q α)
    (u0 : Vec (2 * d)) (L : Vec d → Vec (2 * d))
    (hlin : ∀ z1 z2 : Vec d, L (xorVec z1 z2) = xorVec (L z1) (L z2))
    (hinj : ∀ z1 z2 : Vec d, L z1 = L z2 → z1 = z2)
    (hH : ∀ z : Vec d, b (xorVec u0 (L z)) = false)
    (hsumH : sumVecs (fun z : Vec d => q (xorVec u0 (L z))) = S) :
    (2 : Int) ^ d * sumVecs (fun z : Vec d => q (xorVec u0 (L z)) * q (xorVec u0 (L z))) ≤
      S * S + ((2 : Int) ^ d - 1) * (E * E) := by
  have hpos := int_pow_pos d
  have hsb0 : bentSign b (zeroVec (2 * d)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by omega)]
  have hL0 : L (zeroVec d) = zeroVec (2 * d) := by
    have h := hlin (zeroVec d) (zeroVec d); rw [xorVec_self, xorVec_self] at h; exact h
  -- Hyperplane half-bound: for EVERY u1 = u0 ⊕ L(z0) and EVERY a ≠ 0 in Vec d,
  --   2 * ∑_{z : dot a z = false} q(u1 ⊕ L z) ≤ S + E!
  have hhalf : ∀ (z0 a : Vec d), a ≠ zeroVec d →
      2 * sumVecs (fun z : Vec d => if dot a z = false then q (xorVec (xorVec u0 (L z0)) (L z)) else 0) ≤ S + E := by
    intro z0 a ha0
    let u1 := xorVec u0 (L z0)
    have hH1 : ∀ z : Vec d, b (xorVec u1 (L z)) = false := by
      intro z; dsimp [u1]; rw [xorVec_assoc, ← hlin]; exact hH (xorVec z0 z)
    have hchi_nn : ∀ α : Vec (2 * d),
        0 ≤ sumVecs (fun z : Vec d => (1 + sign (dot a z)) * sign (dot α (L z))) := by
      intro α
      have h1 : sumVecs (fun z : Vec d => (1 + sign (dot a z)) * sign (dot α (L z))) =
          sumVecs (fun z : Vec d => sign (dot (linMapT L α) z)) +
          sumVecs (fun z : Vec d => sign (dot (xorVec a (linMapT L α)) z)) := by
        rw [← sumVecs_add]; apply sumVecs_congr; intro z
        rw [dot_linMap L hlin α z, dot_xor_left, sign_xor, Int.add_mul, Int.one_mul]
      rw [h1, sumVecs_sign_dot (linMapT L α), sumVecs_sign_dot (xorVec a (linMapT L α))]
      split <;> split <;> omega
    have hnonneg : 0 ≤ sumVecs (fun α : Vec (2 * d) =>
        (1 - bentSign b α * sign (dot α u1)) *
        sumVecs (fun z : Vec d => (1 + sign (dot a z)) * sign (dot α (L z))) *
        (bentSign b α * walsh q α + E)) := by
      apply sumVecs_nonneg; intro α
      by_cases hα : α = zeroVec (2 * d)
      · rw [hα, hsb0, dot_zero_left, sign_false]; simp
      · have hw1 : 0 ≤ 1 - bentSign b α * sign (dot α u1) := by
          rcases bentSign_cases b α with h | h <;> rw [h] <;> cases dot α u1 <;> simp [sign]
        exact Int.mul_nonneg (Int.mul_nonneg hw1 (hchi_nn α)) (by have := hcone α hα; omega)
    have hexp : sumVecs (fun α : Vec (2 * d) =>
          (1 - bentSign b α * sign (dot α u1)) *
          sumVecs (fun z : Vec d => (1 + sign (dot a z)) * sign (dot α (L z))) *
          (bentSign b α * walsh q α + E)) =
        sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)) * (bentSign b α * walsh q α))) -
        sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => walsh q α * sign (dot α (xorVec u1 (L z))))) +
        E * sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)))) -
        E * sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => bentSign b α * sign (dot α (xorVec u1 (L z))))) := by
      have hpull : sumVecs (fun α : Vec (2 * d) =>
            (1 - bentSign b α * sign (dot α u1)) *
            sumVecs (fun z : Vec d => (1 + sign (dot a z)) * sign (dot α (L z))) *
            (bentSign b α * walsh q α + E)) =
          sumVecs (fun α : Vec (2 * d) => sumVecs (fun z : Vec d =>
            (1 + sign (dot a z)) * (sign (dot α (L z)) * (bentSign b α * walsh q α)) -
            (1 + sign (dot a z)) * (walsh q α * sign (dot α (xorVec u1 (L z)))) +
            E * ((1 + sign (dot a z)) * sign (dot α (L z))) -
            E * ((1 + sign (dot a z)) * (bentSign b α * sign (dot α (xorVec u1 (L z))))))) := by
        apply sumVecs_congr; intro α
        rw [← sumVecs_mul_left, ← sumVecs_mul_right]
        apply sumVecs_congr; intro z
        have hd : dot α (xorVec u1 (L z)) = xor (dot α u1) (dot α (L z)) := dot_xor_right α u1 (L z)
        rw [hd, sign_xor]
        rcases bentSign_cases b α with hs | hs <;> rw [hs] <;>
          cases hdu : dot α u1 <;> cases hdz : dot α (L z) <;> cases hda : dot a z <;> simp [sign, hdu, hdz, hda] <;> omega
      rw [hpull, sumVecs_swap]
      have hsplit : ∀ z : Vec d,
          sumVecs (fun α : Vec (2 * d) =>
            (1 + sign (dot a z)) * (sign (dot α (L z)) * (bentSign b α * walsh q α)) -
            (1 + sign (dot a z)) * (walsh q α * sign (dot α (xorVec u1 (L z)))) +
            E * ((1 + sign (dot a z)) * sign (dot α (L z))) -
            E * ((1 + sign (dot a z)) * (bentSign b α * sign (dot α (xorVec u1 (L z)))))) =
          (1 + sign (dot a z)) * sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)) * (bentSign b α * walsh q α)) -
          (1 + sign (dot a z)) * sumVecs (fun α : Vec (2 * d) => walsh q α * sign (dot α (xorVec u1 (L z)))) +
          E * ((1 + sign (dot a z)) * sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)))) -
          E * ((1 + sign (dot a z)) * sumVecs (fun α : Vec (2 * d) => bentSign b α * sign (dot α (xorVec u1 (L z))))) := by
        intro z
        rw [sumVecs_sub, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_mul_left,
            sumVecs_mul_left, sumVecs_mul_left, sumVecs_mul_left, sumVecs_mul_left]
      rw [sumVecs_congr hsplit, sumVecs_sub, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_mul_left]
    rw [hexp] at hnonneg
    have h1plus_sum : sumVecs (fun z : Vec d => 1 + sign (dot a z)) = (2 : Int) ^ d := by
      rw [sumVecs_add, sumVecs_const, Int.mul_one, sumVecs_sign_dot_ne ha0]; omega
    -- Term 1 ≤ 2^d * (2^d * S)
    have ht1 : sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)) * (bentSign b α * walsh q α))) ≤
        (2 : Int) ^ d * ((2 : Int) ^ d * S) := by
      have h := sumVecs_mono (fun z : Vec d =>
        Int.mul_le_mul_of_nonneg_left (bent_cone_shifted_dual_le hb hnn hsum (L z))
          (by cases dot a z <;> decide : 0 ≤ 1 + sign (dot a z)))
      rw [sumVecs_mul_right, h1plus_sum] at h; exact h
    -- Term 2 = 2^(2d) * 2 * ∑_{dot a z = false} q(u1 ⊕ L z)
    have ht2 : sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => walsh q α * sign (dot α (xorVec u1 (L z))))) =
        (2 : Int) ^ (2 * d) * (2 * sumVecs (fun z : Vec d => if dot a z = false then q (xorVec u1 (L z)) else 0)) := by
      rw [sumVecs_congr (fun z => by rw [walsh_involution q (xorVec u1 (L z))])]
      rw [← sumVecs_mul_left, ← sumVecs_mul_left]
      apply sumVecs_congr; intro z
      cases hdz : dot a z
      · simp [sign, hdz]; rw [Int.mul_left_comm]
      · simp [sign, hdz]
    -- Term 3 = 2 * 2^(2d)
    have ht3 : sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)))) = 2 * (2 : Int) ^ (2 * d) := by
      have h1 : sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
            sumVecs (fun α : Vec (2 * d) => sign (dot α (L z)))) =
          sumVecs (fun z : Vec d => if z = zeroVec d then 2 * (2 : Int) ^ (2 * d) else 0) := by
        apply sumVecs_congr; intro z
        rw [sumVecs_congr (fun α => by rw [dot_comm]), sumVecs_sign_dot (L z)]
        by_cases hz : z = zeroVec d
        · rw [hz, hL0, dot_zero_right, sign_false, if_pos rfl, if_pos rfl]; omega
        · have hnz : L z ≠ zeroVec (2 * d) := by
            intro h'; apply hz; exact hinj z (zeroVec d) (by rw [h', hL0])
          rw [if_neg hnz, if_neg hz, Int.mul_zero]
      rw [h1, sumVecs_ite_eq (zeroVec d)]
    -- Term 4 = 2^d * 2^d = 2^(2d)
    have ht4 : sumVecs (fun z : Vec d => (1 + sign (dot a z)) *
          sumVecs (fun α : Vec (2 * d) => bentSign b α * sign (dot α (xorVec u1 (L z))))) =
        (2 : Int) ^ d * (2 : Int) ^ d := by
      rw [sumVecs_congr (fun z => by rw [bentSign_walsh hb (xorVec u1 (L z)), hH1 z, sign_false, Int.mul_one]),
          sumVecs_mul_right, h1plus_sum]
    rw [ht2, ht3, ht4] at hnonneg
    have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
      have he : 2 * d = d + d := by omega
      rw [he, int_pow_add]
    rw [h2d] at hnonneg
    have hpos2 : 0 < (2 : Int) ^ d * (2 : Int) ^ d := Int.mul_pos hpos hpos
    have hmul : ((2 : Int) ^ d * (2 : Int) ^ d) *
          (2 * sumVecs (fun z : Vec d => if dot a z = false then q (xorVec u1 (L z)) else 0)) ≤
        ((2 : Int) ^ d * (2 : Int) ^ d) * (S + E) := by
      rw [Int.mul_add, Int.mul_assoc ((2 : Int) ^ d) ((2 : Int) ^ d) S]
      have hE1 : E * (2 * ((2 : Int) ^ d * (2 : Int) ^ d)) - E * ((2 : Int) ^ d * (2 : Int) ^ d) =
          ((2 : Int) ^ d * (2 : Int) ^ d) * E := by
        rw [Int.mul_left_comm E 2, Int.mul_comm E ((2 : Int) ^ d * (2 : Int) ^ d)]; omega
      omega
    exact Int.le_of_mul_le_mul_left hmul hpos2
  -- Therefore |W_{\tilde{q}}(a)| ≤ E for every a ≠ 0 in Vec d!
  let qt : Vec d → Int := fun z => q (xorVec u0 (L z))
  have hW_bd : ∀ a : Vec d, a ≠ zeroVec d → -E ≤ walsh qt a ∧ walsh qt a ≤ E := by
    intro a ha0
    have h0 := hhalf (zeroVec d) a ha0
    rw [hL0, xorVec_zero_right] at h0
    change 2 * sumVecs (fun z : Vec d => if dot a z = false then qt z else 0) ≤ S + E at h0
    obtain ⟨z1, hz1⟩ := exists_dot_true ha0
    have h1 := hhalf z1 a ha0
    have h1_shift : sumVecs (fun z : Vec d => if dot a z = false then q (xorVec (xorVec u0 (L z1)) (L z)) else 0) =
        sumVecs (fun z : Vec d => if dot a z = true then qt z else 0) := by
      have hsh := sumVecs_xor_shift z1 (fun z : Vec d => if dot a z = true then qt z else 0)
      rw [← hsh]; apply sumVecs_congr; intro z
      rw [dot_xor_right, hz1]
      dsimp [qt]
      rw [xorVec_assoc, ← hlin, xorVec_comm z1 z]
      cases dot a z <;> simp
    rw [h1_shift] at h1
    have hsum_split : sumVecs (fun z : Vec d => if dot a z = false then qt z else 0) +
        sumVecs (fun z : Vec d => if dot a z = true then qt z else 0) = S := by
      rw [← sumVecs_add, ← hsumH]
      apply sumVecs_congr; intro z; cases dot a z <;> simp [qt]
    have hW_eq : walsh qt a =
        sumVecs (fun z : Vec d => if dot a z = false then qt z else 0) -
        sumVecs (fun z : Vec d => if dot a z = true then qt z else 0) := by
      unfold walsh; rw [← sumVecs_sub]; apply sumVecs_congr; intro z
      cases dot a z <;> simp [sign]
    omega
  -- Parseval on qt : Vec d → Int closes 2^d * ∑ qt^2 = W_qt(0)^2 + ∑_{a≠0} W_qt(a)^2 ≤ S^2 + (2^d - 1)*E^2!
  have hp := parseval_int qt
  have hW0 : walsh qt (zeroVec d) = S := by
    unfold walsh
    rw [sumVecs_congr (fun z => by rw [dot_zero_left, sign_false, Int.mul_one])]
    exact hsumH
  have hpt : ∀ a : Vec d, walsh qt a * walsh qt a ≤
      (if a = zeroVec d then S * S - E * E else 0) + E * E := by
    intro a
    by_cases ha0 : a = zeroVec d
    · rw [ha0, hW0, if_pos rfl]; omega
    · rw [if_neg ha0, Int.zero_add]
      have hb' := hW_bd a ha0
      have hnn' : 0 ≤ (E - walsh qt a) * (E + walsh qt a) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walsh qt a) E] at hnn'; omega
  have hs := sumVecs_mono hpt
  rw [hp, sumVecs_add, sumVecs_ite_eq (zeroVec d), sumVecs_const] at hs
  change (2 : Int) ^ d * sumVecs (fun z : Vec d => q (xorVec u0 (L z)) * q (xorVec u0 (L z))) ≤ _ at hs
  rw [Int.sub_mul, Int.one_mul]; omega


/-! ## Section 5: Complete All-Degree `d = 3` Bent-Cone Closure for ALL `ε ∈ [1/3, 1]` (`S ≤ 3 * E`) -/

/-- Convex quadratic lemma on integers: if `a ≥ 0` and `a*x^2 + b*x + c ≤ M` at both `x = lo` and `x = hi`,
    then `a*x^2 + b*x + c ≤ M` for all `lo ≤ x ≤ hi`. -/
private theorem quad_le_on_interval {a b c M lo hi x : Int}
    (ha : 0 ≤ a) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : a * (lo * lo) + b * lo + c ≤ M)
    (h2 : a * (hi * hi) + b * hi + c ≤ M) :
    a * (x * x) + b * x + c ≤ M := by
  by_cases hlen : hi = lo
  · have hx : x = lo := by omega
    rw [hx]; exact h1
  · have hpos : 0 < hi - lo := by omega
    have hnn1 : 0 ≤ hi - x := by omega
    have hnn2 : 0 ≤ x - lo := by omega
    have hprod : 0 ≤ a * ((x - lo) * (hi - x)) := Int.mul_nonneg ha (Int.mul_nonneg hnn2 hnn1)
    have hcomb1 := Int.mul_le_mul_of_nonneg_left h1 hnn1
    have hcomb2 := Int.mul_le_mul_of_nonneg_left h2 hnn2
    have hident :
        (hi - x) * (a * (lo * lo) + b * lo + c) + (x - lo) * (a * (hi * hi) + b * hi + c) -
        (hi - lo) * (a * (x * x) + b * x + c) =
        (hi - lo) * (a * ((x - lo) * (hi - x))) := by
      have hsq :
          (hi - x) * (lo * lo) + (x - lo) * (hi * hi) - (hi - lo) * (x * x) =
          (hi - lo) * ((x - lo) * (hi - x)) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have p1 : hi * (lo * lo) = lo * (lo * hi) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have p2 : x * (lo * lo) = lo * (lo * x) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have p3 : x * (hi * hi) = hi * (hi * x) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have p4 : lo * (hi * hi) = hi * (hi * lo) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have p5 : hi * (x * x) = x * (x * hi) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have p6 : lo * (x * x) = x * (x * lo) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have q1 : hi * (x * hi) = hi * (hi * x) := by rw [Int.mul_comm x hi]
        have q2 : hi * (x * x) = x * (x * hi) := p5
        have q3 : hi * (lo * hi) = hi * (hi * lo) := by rw [Int.mul_comm lo hi]
        have q4 : hi * (lo * x) = lo * (hi * x) := Int.mul_left_comm hi lo x
        have q5 : lo * (x * hi) = lo * (hi * x) := by rw [Int.mul_comm x hi]
        have q6 : lo * (x * x) = x * (x * lo) := p6
        have q7 : lo * (lo * hi) = lo * (lo * hi) := rfl
        have q8 : lo * (lo * x) = lo * (lo * x) := rfl
        rw [p1, p2, p3, p4, p5, p6, q1, q3, q4, q5]; omega
      have hlin : (hi - x) * (b * lo) + (x - lo) * (b * hi) - (hi - lo) * (b * x) = 0 := by
        simp only [Int.sub_mul, Int.mul_sub]
        have l1 : hi * (b * lo) = b * (lo * hi) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have l2 : x * (b * lo) = b * (lo * x) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have l3 : x * (b * hi) = b * (hi * x) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have l4 : lo * (b * hi) = b * (lo * hi) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have l5 : hi * (b * x) = b * (hi * x) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have l6 : lo * (b * x) = b * (lo * x) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [l1, l2, l3, l4, l5, l6]; omega
      have hcon : (hi - x) * c + (x - lo) * c - (hi - lo) * c = 0 := by
        simp only [Int.sub_mul]; omega
      have ha_split :
          (hi - x) * (a * (lo * lo)) + (x - lo) * (a * (hi * hi)) - (hi - lo) * (a * (x * x)) =
          a * ((hi - x) * (lo * lo) + (x - lo) * (hi * hi) - (hi - lo) * (x * x)) := by
        simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm]
      have hmul_a : (hi - lo) * (a * ((x - lo) * (hi - x))) = a * ((hi - lo) * ((x - lo) * (hi - x))) :=
        Int.mul_left_comm (hi - lo) a _
      simp only [Int.mul_add]
      rw [hmul_a, ← hsq, ← ha_split]
      omega
    have hM_sum : (hi - x) * M + (x - lo) * M = (hi - lo) * M := by
      simp only [Int.sub_mul]; omega
    have hge0 : 0 ≤ (hi - lo) * (a * ((x - lo) * (hi - x))) := Int.mul_nonneg (by omega) hprod
    have hmul_le : (hi - lo) * (a * (x * x) + b * x + c) ≤ (hi - lo) * M := by omega
    exact Int.le_of_mul_le_mul_left hmul_le hpos

private theorem mul_coeff2 (a b x y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by
  rw [Int.mul_assoc, Int.mul_left_comm x b y, ← Int.mul_assoc]

private theorem lin2_mul (a1 b1 a2 b2 x y : Int) :
    (a1 * x + b1 * y) * (a2 * x + b2 * y) =
    (a1 * a2) * (x * x) + (a1 * b2 + b1 * a2) * (x * y) + (b1 * b2) * (y * y) := by
  have h1 : (a1 * x) * (a2 * x) = (a1 * a2) * (x * x) := mul_coeff2 a1 a2 x x
  have h2 : (a1 * x) * (b2 * y) = (a1 * b2) * (x * y) := mul_coeff2 a1 b2 x y
  have h3 : (b1 * y) * (a2 * x) = (b1 * a2) * (x * y) := by rw [mul_coeff2, Int.mul_comm y x]
  have h4 : (b1 * y) * (b2 * y) = (b1 * b2) * (y * y) := mul_coeff2 b1 b2 y y
  simp only [Int.add_mul, Int.mul_add, h1, h2, h3, h4]
  omega

private theorem lin3_mul (a1 b1 c1 a2 b2 c2 x y z : Int) :
    (a1 * x + b1 * y + c1 * z) * (a2 * x + b2 * y + c2 * z) =
    (a1 * a2) * (x * x) + (b1 * b2) * (y * y) + (c1 * c2) * (z * z) +
    (a1 * b2 + b1 * a2) * (x * y) + (a1 * c2 + c1 * a2) * (x * z) +
    (b1 * c2 + c1 * b2) * (y * z) := by
  have hxx : (a1 * x) * (a2 * x) = (a1 * a2) * (x * x) := mul_coeff2 _ _ _ _
  have hyy : (b1 * y) * (b2 * y) = (b1 * b2) * (y * y) := mul_coeff2 _ _ _ _
  have hzz : (c1 * z) * (c2 * z) = (c1 * c2) * (z * z) := mul_coeff2 _ _ _ _
  have hxy : (a1 * x) * (b2 * y) = (a1 * b2) * (x * y) := mul_coeff2 _ _ _ _
  have hyx : (b1 * y) * (a2 * x) = (b1 * a2) * (x * y) := by rw [mul_coeff2, Int.mul_comm y x]
  have hxz : (a1 * x) * (c2 * z) = (a1 * c2) * (x * z) := mul_coeff2 _ _ _ _
  have hzx : (c1 * z) * (a2 * x) = (c1 * a2) * (x * z) := by rw [mul_coeff2, Int.mul_comm z x]
  have hyz : (b1 * y) * (c2 * z) = (b1 * c2) * (y * z) := mul_coeff2 _ _ _ _
  have hzy : (c1 * z) * (b2 * y) = (c1 * b2) * (y * z) := by rw [mul_coeff2, Int.mul_comm z y]
  simp only [Int.add_mul, Int.mul_add, hxx, hyy, hzz, hxy, hyx, hxz, hzx, hyz, hzy]
  omega

/-- Core 3-variable algebraic inequality for the `d = 3` Top-3 flat-triple case when `S ≤ 3 * E`:
    `8 * (q0^2 + q1^2 + (S - q0 - q1) * q2) ≤ S^2 + 7 * E^2`. -/
private theorem d3_flat_top3_core_ineq {S E q0 q1 q2 : Int}
    (hS : 0 ≤ S) (hE : 0 ≤ E) (hES : E ≤ S) (h3E : S ≤ 3 * E)
    (hq2_nn : 0 ≤ q2) (hq21 : q2 ≤ q1) (hq10 : q1 ≤ q0)
    (hpt : 8 * q0 ≤ S + 7 * E)
    (hpair : 4 * (q0 + q1) ≤ S + 3 * E)
    (h2flat : 2 * (q0 + q1 + q2) ≤ S + E)
    (hsum3 : q0 + q1 + q2 ≤ S) :
    8 * (q0 * q0 + q1 * q1 + (S - q0 - q1) * q2) ≤ S * S + 7 * (E * E) := by
  have hSE : S * (S + E) = S * S + S * E := Int.mul_add S S E
  have hS3E : S * (S + 3 * E) = S * S + 3 * (S * E) := by
    rw [Int.mul_add, Int.mul_left_comm S 3 E]
  have h4SE : 4 * S * (S + E) = 4 * (S * S) + 4 * (S * E) := by
    rw [Int.mul_assoc, hSE]; omega
  -- Pre-prove the 3 key endpoint inequalities with factored nonnegative certificates!
  have hend_p3 : 4 * S * (S + E) ≤ 3 * (S * S + 7 * (E * E)) := by
    have hnn : 0 ≤ (-1 * S + 3 * E) * (1 * S + 7 * E) := Int.mul_nonneg (by omega) (by omega)
    have h1 := lin2_mul (-1) 3 1 7 S E
    simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1
    omega
  have hend_E : 2 * (5 * (E * E) - 2 * (S * E) + S * S) ≤ S * S + 7 * (E * E) := by
    have hnn : 0 ≤ (1 * S + (-1) * E) * ((-1) * S + 3 * E) := Int.mul_nonneg (by omega) (by omega)
    have h1 := lin2_mul 1 (-1) (-1) 3 S E
    simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1
    omega
  have hend_mid : 7 * (S * S) - 6 * (S * E) + 15 * (E * E) ≤ 4 * (S * S + 7 * (E * E)) := by
    have hnn1 : 0 ≤ (-1 * S + 3 * E) * (3 * S + 4 * E) := Int.mul_nonneg (by omega) (by omega)
    have hnn2 : 0 ≤ (0 * S + 1 * E) * (1 * S + 1 * E) := Int.mul_nonneg (by omega) (by omega)
    have h1 := lin2_mul (-1) 3 3 4 S E
    have h2 := lin2_mul 0 1 1 1 S E
    simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
    omega
  -- Reusable scaled-q0 bound: for (S+E) ≤ 6*q0 and q0 ≤ E:
  --   2 * (6 * q0^2 - (3*S + E) * q0 + S*(S + E)) ≤ S^2 + 7 * E^2
  have hcurve2 : S + E ≤ 6 * q0 → q0 ≤ E →
      2 * (6 * (q0 * q0) - (3 * S + E) * q0 + S * (S + E)) ≤ S * S + 7 * (E * E) := by
    intro hlo hhi
    have hq := quad_le_on_interval (a := 1) (b := -(3 * S + E)) (c := 6 * (S * (S + E)))
      (M := 3 * (S * S + 7 * (E * E))) (lo := S + E) (hi := 6 * E) (x := 6 * q0)
      (by decide) hlo (by omega)
      (by
        have h1 := lin2_mul 1 1 1 1 S E
        have h2 := lin2_mul (-3) (-1) 1 1 S E
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
        have e1 : (S + E) * (S + E) = (1 * S + 1 * E) * (1 * S + 1 * E) := by congr 1 <;> omega
        have e2 : -(3 * S + E) * (S + E) = (-3 * S + -1 * E) * (1 * S + 1 * E) := by congr 1 <;> omega
        rw [Int.one_mul, e1, e2, h1, h2, hSE]; omega)
      (by
        have h1 := lin2_mul 0 6 0 6 S E
        have h2 := lin2_mul (-3) (-1) 0 6 S E
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
        have e1 : (6 * E) * (6 * E) = (0 * S + 6 * E) * (0 * S + 6 * E) := by congr 1 <;> omega
        have e2 : -(3 * S + E) * (6 * E) = (-3 * S + -1 * E) * (0 * S + 6 * E) := by congr 1 <;> omega
        rw [Int.one_mul, e1, e2, h1, h2, hSE]; omega)
    have h1 := lin3_mul 0 0 6 0 0 6 S E q0
    have h2 := lin3_mul (-3) (-1) 0 0 0 6 S E q0
    have h3 := lin3_mul 3 1 0 0 0 1 S E q0
    simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3
    have e1 : (6 * q0) * (6 * q0) = (0 * S + 0 * E + 6 * q0) * (0 * S + 0 * E + 6 * q0) := by congr 1 <;> omega
    have e2 : -(3 * S + E) * (6 * q0) = (-3 * S + -1 * E + 0 * q0) * (0 * S + 0 * E + 6 * q0) := by congr 1 <;> omega
    have e3 : (3 * S + E) * q0 = (3 * S + 1 * E + 0 * q0) * (0 * S + 0 * E + 1 * q0) := by congr 1 <;> omega
    rw [Int.one_mul, e1, e2, h1, h2, hSE] at hq
    rw [e3, h3, hSE]; omega
  -- Reusable scaled-q0 bound: for E ≤ q0 and 8*q0 ≤ S + 7*E:
  --   2 * (8 * q0^2 - (5*S + 3*E) * q0 + S*(S + 3*E)) ≤ S^2 + 7 * E^2
  have hcurve3 : E ≤ q0 → 8 * q0 ≤ S + 7 * E →
      2 * (8 * (q0 * q0) - (5 * S + 3 * E) * q0 + S * (S + 3 * E)) ≤ S * S + 7 * (E * E) := by
    intro hlo hhi
    have hq := quad_le_on_interval (a := 1) (b := -(5 * S + 3 * E)) (c := 8 * (S * (S + 3 * E)))
      (M := 4 * (S * S + 7 * (E * E))) (lo := 8 * E) (hi := S + 7 * E) (x := 8 * q0)
      (by decide) (by omega) hhi
      (by
        have h1 := lin2_mul 0 8 0 8 S E
        have h2 := lin2_mul (-5) (-3) 0 8 S E
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
        have e1 : (8 * E) * (8 * E) = (0 * S + 8 * E) * (0 * S + 8 * E) := by congr 1 <;> omega
        have e2 : -(5 * S + 3 * E) * (8 * E) = (-5 * S + -3 * E) * (0 * S + 8 * E) := by congr 1 <;> omega
        rw [Int.one_mul, e1, e2, h1, h2, hS3E]; omega)
      (by
        have h1 := lin2_mul 1 7 1 7 S E
        have h2 := lin2_mul (-5) (-3) 1 7 S E
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
        have e1 : (S + 7 * E) * (S + 7 * E) = (1 * S + 7 * E) * (1 * S + 7 * E) := by congr 1 <;> omega
        have e2 : -(5 * S + 3 * E) * (S + 7 * E) = (-5 * S + -3 * E) * (1 * S + 7 * E) := by congr 1 <;> omega
        rw [Int.one_mul, e1, e2, h1, h2, hS3E]; omega)
    have h1 := lin3_mul 0 0 8 0 0 8 S E q0
    have h2 := lin3_mul (-5) (-3) 0 0 0 8 S E q0
    have h3 := lin3_mul 5 3 0 0 0 1 S E q0
    simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3
    have e1 : (8 * q0) * (8 * q0) = (0 * S + 0 * E + 8 * q0) * (0 * S + 0 * E + 8 * q0) := by congr 1 <;> omega
    have e2 : -(5 * S + 3 * E) * (8 * q0) = (-5 * S + -3 * E + 0 * q0) * (0 * S + 0 * E + 8 * q0) := by congr 1 <;> omega
    have e3 : (5 * S + 3 * E) * q0 = (5 * S + 3 * E + 0 * q0) * (0 * S + 0 * E + 1 * q0) := by congr 1 <;> omega
    rw [Int.one_mul, e1, e2, h1, h2, hS3E] at hq
    rw [e3, h3, hS3E]; omega
  -- Split Case 1 (`2*(q0 + 2*q1) ≤ S + E`) vs Case 2 (`S + E ≤ 2*(q0 + 2*q1)`):
  by_cases hcase1 : 2 * (q0 + 2 * q1) ≤ S + E
  · -- Case 1: use q2 ≤ q1 ⟹ 8*(q0^2 + q1^2 + (S - q0 - q1)*q2) ≤ 8*(q0^2 + (S - q0)*q1)
    have hstep1 : 8 * (q0 * q0 + q1 * q1 + (S - q0 - q1) * q2) ≤ 8 * (q0 * q0 + (S - q0) * q1) := by
      have hm := Int.mul_le_mul_of_nonneg_left hq21 (show 0 ≤ S - q0 - q1 by omega)
      have hexp : q1 * q1 + (S - q0 - q1) * q1 = (S - q0) * q1 := by
        simp only [Int.sub_mul]; omega
      omega
    by_cases h6 : 6 * q0 ≤ S + E
    · have hm := Int.mul_le_mul_of_nonneg_left hq10 (show 0 ≤ S - q0 by omega)
      have hexp : q0 * q0 + (S - q0) * q0 = S * q0 := by simp only [Int.sub_mul]; omega
      have h3 : 3 * (8 * (S * q0)) ≤ 4 * S * (S + E) := by
        have hm2 := Int.mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * S by omega)
        have hL : 4 * S * (6 * q0) = 3 * (8 * (S * q0)) := by
          rw [mul_coeff2 4 6 S q0]; omega
        rw [hL] at hm2; exact hm2
      omega
    · by_cases hE_q0 : q0 ≤ E
      · have hm := Int.mul_le_mul_of_nonneg_left (show 4 * q1 ≤ S + E - 2 * q0 by omega)
          (show 0 ≤ 2 * (S - q0) by omega)
        have hL : 2 * (S - q0) * (4 * q1) = 8 * ((S - q0) * q1) := by
          rw [mul_coeff2 2 4 (S - q0) q1]; rfl
        have h1 := lin3_mul 2 0 (-2) 1 1 (-2) S E q0
        have h2 := lin3_mul 3 1 0 0 0 1 S E q0
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
        have e1 : 2 * (S - q0) * (S + E - 2 * q0) =
            (2 * S + 0 * E + -2 * q0) * (1 * S + 1 * E + -2 * q0) := by congr 1 <;> omega
        have e2 : (3 * S + E) * q0 = (3 * S + 1 * E + 0 * q0) * (0 * S + 0 * E + 1 * q0) := by congr 1 <;> omega
        have hc2 := hcurve2 (by omega) hE_q0
        rw [hL, e1, h1] at hm
        rw [e2, h2, hSE] at hc2
        omega
      · have hm := Int.mul_le_mul_of_nonneg_left (show 4 * q1 ≤ S + 3 * E - 4 * q0 by omega)
          (show 0 ≤ 2 * (S - q0) by omega)
        have hL : 2 * (S - q0) * (4 * q1) = 8 * ((S - q0) * q1) := by
          rw [mul_coeff2 2 4 (S - q0) q1]; rfl
        have h1 := lin3_mul 2 0 (-2) 1 3 (-4) S E q0
        have h2 := lin3_mul 5 3 0 0 0 1 S E q0
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
        have e1 : 2 * (S - q0) * (S + 3 * E - 4 * q0) =
            (2 * S + 0 * E + -2 * q0) * (1 * S + 3 * E + -4 * q0) := by congr 1 <;> omega
        have e2 : (5 * S + 3 * E) * q0 = (5 * S + 3 * E + 0 * q0) * (0 * S + 0 * E + 1 * q0) := by congr 1 <;> omega
        have hc3 := hcurve3 (by omega) hpt
        rw [hL, e1, h1] at hm
        rw [e2, h2, hS3E] at hc3
        omega
  · -- Case 2: S + E ≤ 2*(q0 + 2*q1), so use 2*q2 ≤ S + E - 2*q0 - 2*q1!
    -- Note 4*q1 ≥ S + E - 2*q0 and 4*q1 ≤ min(4*q0, S + 3*E - 4*q0) ⟹ S + E ≤ 6*q0 and q0 ≤ E!
    have h6_ge : S + E ≤ 6 * q0 := by omega
    have hq0_leE : q0 ≤ E := by omega
    have hstep2 : 8 * (q0 * q0 + q1 * q1 + (S - q0 - q1) * q2) ≤
        4 * (2 * (q0 * q0) + 2 * (q1 * q1) + (S - q0 - q1) * (S + E - 2 * q0 - 2 * q1)) := by
      have hm := Int.mul_le_mul_of_nonneg_left (show 2 * q2 ≤ S + E - 2 * q0 - 2 * q1 by omega)
        (show 0 ≤ 4 * (S - q0 - q1) by omega)
      have hL : 4 * (S - q0 - q1) * (2 * q2) = 8 * ((S - q0 - q1) * q2) := by
        rw [mul_coeff2 4 2 (S - q0 - q1) q2]; rfl
      have hR : 4 * (S - q0 - q1) * (S + E - 2 * q0 - 2 * q1) =
          4 * ((S - q0 - q1) * (S + E - 2 * q0 - 2 * q1)) := Int.mul_assoc _ _ _
      omega
    -- Express 4 * RHS as a convex quadratic in y = 4 * q1 ∈ [S + E - 2*q0, hi_1]:
    --   Q(y) := y^2 - (3*S + E - 4*q0)*y + 4*(2*q0^2 + (S-q0)*(S+E-2*q0)) ≤ S^2 + 7*E^2!
    have hq1_at_4q1 :
        (4 * q1) * (4 * q1) + -(3 * S + E - 4 * q0) * (4 * q1) +
        4 * (2 * (q0 * q0) + (S - q0) * (S + E - 2 * q0)) =
        4 * (2 * (q0 * q0) + 2 * (q1 * q1) + (S - q0 - q1) * (S + E - 2 * q0 - 2 * q1)) := by
      let T := S - q0
      let U := S + E - 2 * q0
      have h1 := lin3_mul 0 0 4 0 0 4 T U q1
      have h2 := lin3_mul (-2) (-1) 0 0 0 4 T U q1
      have h3 := lin3_mul 1 0 (-1) 0 1 (-2) T U q1
      simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3
      have e1 : (4 * q1) * (4 * q1) = (0 * T + 0 * U + 4 * q1) * (0 * T + 0 * U + 4 * q1) := by congr 1 <;> omega
      have e2 : -(3 * S + E - 4 * q0) * (4 * q1) =
          (-2 * T + -1 * U + 0 * q1) * (0 * T + 0 * U + 4 * q1) := by congr 1 <;> dsimp only [T, U] <;> omega
      have e3 : (S - q0 - q1) * (S + E - 2 * q0 - 2 * q1) =
          (1 * T + 0 * U + -1 * q1) * (0 * T + 1 * U + -2 * q1) := by congr 1 <;> dsimp only [T, U] <;> omega
      have e4 : (S - q0) * (S + E - 2 * q0) = T * U := rfl
      rw [e1, e2, e3, e4, h1, h2, h3]; omega
    -- Left endpoint of y: y = S + E - 2*q0 gives 2*(6*q0^2 - (3*S+E)*q0 + S*(S+E)) ≤ S^2 + 7*E^2!
    have hleft_y :
        1 * ((S + E - 2 * q0) * (S + E - 2 * q0)) + -(3 * S + E - 4 * q0) * (S + E - 2 * q0) +
        4 * (2 * (q0 * q0) + (S - q0) * (S + E - 2 * q0)) ≤ S * S + 7 * (E * E) := by
      have h1 := lin3_mul 1 1 (-2) 1 1 (-2) S E q0
      have h2 := lin3_mul (-3) (-1) 4 1 1 (-2) S E q0
      have h3 := lin3_mul 1 0 (-1) 1 1 (-2) S E q0
      have h4 := lin3_mul 3 1 0 0 0 1 S E q0
      simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3 h4
      have e1 : (S + E - 2 * q0) * (S + E - 2 * q0) =
          (1 * S + 1 * E + -2 * q0) * (1 * S + 1 * E + -2 * q0) := by congr 1 <;> omega
      have e2 : -(3 * S + E - 4 * q0) * (S + E - 2 * q0) =
          (-3 * S + -1 * E + 4 * q0) * (1 * S + 1 * E + -2 * q0) := by congr 1 <;> omega
      have e3 : (S - q0) * (S + E - 2 * q0) =
          (1 * S + 0 * E + -1 * q0) * (1 * S + 1 * E + -2 * q0) := by congr 1 <;> omega
      have e4 : (3 * S + E) * q0 = (3 * S + 1 * E + 0 * q0) * (0 * S + 0 * E + 1 * q0) := by congr 1 <;> omega
      have hc2 := hcurve2 h6_ge hq0_leE
      rw [e4, h4, hSE] at hc2
      rw [Int.one_mul, e1, e2, e3, h1, h2, h3]; omega
    by_cases h8q : 8 * q0 ≤ S + 3 * E
    · -- Right endpoint y = 4 * q0 (with S + E ≤ 6*q0 and 8*q0 ≤ S + 3*E):
      have hright_y :
          1 * ((4 * q0) * (4 * q0)) + -(3 * S + E - 4 * q0) * (4 * q0) +
          4 * (2 * (q0 * q0) + (S - q0) * (S + E - 2 * q0)) ≤ S * S + 7 * (E * E) := by
        have hq := quad_le_on_interval (a := 1) (b := -(12 * S + 4 * E)) (c := 48 * (S * (S + E)))
          (M := 12 * (S * S + 7 * (E * E))) (lo := 4 * (S + E)) (hi := 3 * (S + 3 * E)) (x := 24 * q0)
          (by decide) (by omega) (by omega)
          (by
            have h1 := lin2_mul 4 4 4 4 S E
            have h2 := lin2_mul (-12) (-4) 4 4 S E
            simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
            have e1 : (4 * (S + E)) * (4 * (S + E)) = (4 * S + 4 * E) * (4 * S + 4 * E) := by congr 1 <;> omega
            have e2 : -(12 * S + 4 * E) * (4 * (S + E)) = (-12 * S + -4 * E) * (4 * S + 4 * E) := by congr 1 <;> omega
            rw [Int.one_mul, e1, e2, h1, h2, hSE]; omega)
          (by
            have h1 := lin2_mul 3 9 3 9 S E
            have h2 := lin2_mul (-12) (-4) 3 9 S E
            simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
            have e1 : (3 * (S + 3 * E)) * (3 * (S + 3 * E)) = (3 * S + 9 * E) * (3 * S + 9 * E) := by congr 1 <;> omega
            have e2 : -(12 * S + 4 * E) * (3 * (S + 3 * E)) = (-12 * S + -4 * E) * (3 * S + 9 * E) := by congr 1 <;> omega
            rw [Int.one_mul, e1, e2, h1, h2, hSE]; omega)
        have h1 := lin3_mul 0 0 24 0 0 24 S E q0
        have h2 := lin3_mul (-12) (-4) 0 0 0 24 S E q0
        have h3 := lin3_mul 0 0 4 0 0 4 S E q0
        have h4 := lin3_mul (-3) (-1) 4 0 0 4 S E q0
        have h5 := lin3_mul 1 0 (-1) 1 1 (-2) S E q0
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3 h4 h5
        have e1 : (24 * q0) * (24 * q0) = (0 * S + 0 * E + 24 * q0) * (0 * S + 0 * E + 24 * q0) := by congr 1 <;> omega
        have e2 : -(12 * S + 4 * E) * (24 * q0) =
            (-12 * S + -4 * E + 0 * q0) * (0 * S + 0 * E + 24 * q0) := by congr 1 <;> omega
        have e3 : (4 * q0) * (4 * q0) = (0 * S + 0 * E + 4 * q0) * (0 * S + 0 * E + 4 * q0) := by congr 1 <;> omega
        have e4 : -(3 * S + E - 4 * q0) * (4 * q0) =
            (-3 * S + -1 * E + 4 * q0) * (0 * S + 0 * E + 4 * q0) := by congr 1 <;> omega
        have e5 : (S - q0) * (S + E - 2 * q0) =
            (1 * S + 0 * E + -1 * q0) * (1 * S + 1 * E + -2 * q0) := by congr 1 <;> omega
        rw [Int.one_mul, e1, e2, h1, h2, hSE] at hq
        rw [Int.one_mul, e3, e4, e5, h3, h4, h5]; omega
      have hy := quad_le_on_interval (a := 1) (b := -(3 * S + E - 4 * q0))
        (c := 4 * (2 * (q0 * q0) + (S - q0) * (S + E - 2 * q0)))
        (M := S * S + 7 * (E * E)) (lo := S + E - 2 * q0) (hi := 4 * q0) (x := 4 * q1)
        (by decide) (by omega) (by omega) hleft_y hright_y
      rw [Int.one_mul, hq1_at_4q1] at hy; omega
    · -- Right endpoint y = S + 3*E - 4*q0 (with S + 3*E ≤ 8*q0 and q0 ≤ E):
      have hright_y :
          1 * ((S + 3 * E - 4 * q0) * (S + 3 * E - 4 * q0)) +
          -(3 * S + E - 4 * q0) * (S + 3 * E - 4 * q0) +
          4 * (2 * (q0 * q0) + (S - q0) * (S + E - 2 * q0)) ≤ S * S + 7 * (E * E) := by
        have hS3E_sq : (S + 3 * E) * (S + 3 * E) = S * S + 6 * (S * E) + 9 * (E * E) := by
          have h := lin2_mul 1 3 1 3 S E
          simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h
          have e : (S + 3 * E) * (S + 3 * E) = (1 * S + 3 * E) * (1 * S + 3 * E) := by congr 1 <;> omega
          rw [e, h]; omega
        have hSmE_sq : (S - E) * (S - E) = S * S - 2 * (S * E) + E * E := by
          have h := lin2_mul 1 (-1) 1 (-1) S E
          simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h
          have e : (S - E) * (S - E) = (1 * S + -1 * E) * (1 * S + -1 * E) := by congr 1 <;> omega
          rw [e, h]; omega
        have hq := quad_le_on_interval (a := 2) (b := -(4 * (S + 3 * E)))
          (c := 4 * ((S + 3 * E) * (S + 3 * E)) + 12 * ((S - E) * (S - E)))
          (M := 8 * (S * S + 7 * (E * E))) (lo := S + 3 * E) (hi := 8 * E) (x := 8 * q0)
          (by decide) (by omega) (by omega)
          (by
            have e2 : -(4 * (S + 3 * E)) * (S + 3 * E) = (-4 * S + -12 * E) * (1 * S + 3 * E) := by congr 1 <;> omega
            have h2 := lin2_mul (-4) (-12) 1 3 S E
            simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h2
            rw [e2, h2, hS3E_sq, hSmE_sq]; omega)
          (by
            have h1 := lin2_mul 0 8 0 8 S E
            have h2 := lin2_mul (-4) (-12) 0 8 S E
            simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2
            have e1 : (8 * E) * (8 * E) = (0 * S + 8 * E) * (0 * S + 8 * E) := by congr 1 <;> omega
            have e2 : -(4 * (S + 3 * E)) * (8 * E) = (-4 * S + -12 * E) * (0 * S + 8 * E) := by congr 1 <;> omega
            rw [e1, e2, h1, h2, hS3E_sq, hSmE_sq]; omega)
        have h1 := lin3_mul 0 0 8 0 0 8 S E q0
        have h2 := lin3_mul (-4) (-12) 0 0 0 8 S E q0
        have h3 := lin3_mul 1 3 (-4) 1 3 (-4) S E q0
        have h4 := lin3_mul (-3) (-1) 4 1 3 (-4) S E q0
        have h5 := lin3_mul 1 0 (-1) 1 1 (-2) S E q0
        simp only [Int.reduceMul, Int.reduceAdd, Int.reduceNeg] at h1 h2 h3 h4 h5
        have e1 : (8 * q0) * (8 * q0) = (0 * S + 0 * E + 8 * q0) * (0 * S + 0 * E + 8 * q0) := by congr 1 <;> omega
        have e2 : -(4 * (S + 3 * E)) * (8 * q0) =
            (-4 * S + -12 * E + 0 * q0) * (0 * S + 0 * E + 8 * q0) := by congr 1 <;> omega
        have e3 : (S + 3 * E - 4 * q0) * (S + 3 * E - 4 * q0) =
            (1 * S + 3 * E + -4 * q0) * (1 * S + 3 * E + -4 * q0) := by congr 1 <;> omega
        have e4 : -(3 * S + E - 4 * q0) * (S + 3 * E - 4 * q0) =
            (-3 * S + -1 * E + 4 * q0) * (1 * S + 3 * E + -4 * q0) := by congr 1 <;> omega
        have e5 : (S - q0) * (S + E - 2 * q0) =
            (1 * S + 0 * E + -1 * q0) * (1 * S + 1 * E + -2 * q0) := by congr 1 <;> omega
        rw [e1, e2, h1, h2, hS3E_sq, hSmE_sq] at hq
        rw [Int.one_mul, e3, e4, e5, h3, h4, h5]; omega
      have hy := quad_le_on_interval (a := 1) (b := -(3 * S + E - 4 * q0))
        (c := 4 * (2 * (q0 * q0) + (S - q0) * (S + E - 2 * q0)))
        (M := S * S + 7 * (E * E)) (lo := S + E - 2 * q0) (hi := S + 3 * E - 4 * q0) (x := 4 * q1)
        (by decide) (by omega) (by omega) hleft_y hright_y
      rw [Int.one_mul, hq1_at_4q1] at hy; omega

/-- **THEOREM 11 (`bent_cone_d3_flat_top3_ge_one_third`):**
    For EVERY bent `b : F_2^6 → F_2` (ARBITRARY degree!) with `W_b(0) = 8`, EVERY Bent-Cone vector `q`
    with `S ≤ 3 * E` and `E ≤ S` (`ε ∈ [1/3, 1]`), if the Top-3 weights `(u1, u2, u3)` form a flat triple
    (`b (u1 ⊕ u2 ⊕ u3) = false`), then `8 * ∑_u q(u)^2 ≤ S^2 + 7 * E^2`! -/
theorem bent_cone_d3_flat_top3_ge_one_third
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E) (hES : E ≤ S) (h3E : S ≤ 3 * E)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a)
    (u1 u2 u3 : Vec 6) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hb1 : b u1 = false) (hb2 : b u2 = false) (hb3 : b u3 = false)
    (hflat : b (xorVec (xorVec u1 u2) u3) = false)
    (hord12 : q u2 ≤ q u1) (hord23 : q u3 ≤ q u2)
    (htop : ∀ x : Vec 6, x ≠ u1 → x ≠ u2 → q x ≤ q u3) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := by
  have hS : 0 ≤ S := by rw [← hsum]; exact sumVecs_nonneg hnn
  have h1 := bent_cone_pointwise_all_d 3 (by decide) hb (by exact hb0) hsupp hsum hcone u1 hb1
  have h8 : (2 : Int) ^ 3 = 8 := rfl
  rw [h8] at h1
  -- Pair bound via 1-flat {u1, u2}: 8*(q u1 + q u2) ≤ 2*S + 6*E
  have hpair : 4 * (q u1 + q u2) ≤ S + 3 * E := by
    let L1 : Vec 1 → Vec 6 := fun z => if z ⟨0, by decide⟩ then xorVec u1 u2 else zeroVec 6
    have hlin1 : ∀ z1 z2 : Vec 1, L1 (xorVec z1 z2) = xorVec (L1 z1) (L1 z2) := by
      intro z1 z2; funext i; dsimp only [L1, xorVec]
      cases h1' : z1 ⟨0, by decide⟩ <;> cases h2' : z2 ⟨0, by decide⟩ <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
                   Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        dsimp only [xorVec, zeroVec] <;>
        cases u1 i <;> cases u2 i <;> rfl
    have hinj1 : ∀ z1 z2 : Vec 1, L1 z1 = L1 z2 → z1 = z2 := by
      intro z1 z2 heq; funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi
      dsimp only [L1] at heq
      cases h1' : z1 ⟨0, by decide⟩ <;> cases h2' : z2 ⟨0, by decide⟩ <;>
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · exfalso; apply h12
        have := congrArg (xorVec u1) heq
        rw [xorVec_zero_right, xorVec_involutive] at this; exact this
      · exfalso; apply h12
        have := congrArg (xorVec u1) heq
        rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
    have hF1 : ∀ z : Vec 1, b (xorVec u1 (L1 z)) = false := by
      intro z; dsimp only [L1]
      cases z ⟨0, by decide⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, xorVec_zero_right]; exact hb1
      · simp only [↓reduceIte, xorVec_involutive]; exact hb2
    have hk1 := bent_cone_k_flat_all_d 3 1 hb hb0 hnn hsum hcone u1 L1 hlin1 hinj1 hF1
    have hsum1 : sumVecs (fun z : Vec 1 => q (xorVec u1 (L1 z))) = q u1 + q u2 := by
      simp only [sumVecs, L1, consVec]
      have h0 : xorVec u1 (zeroVec 6) = u1 := xorVec_zero_right u1
      have h1' : xorVec u1 (xorVec u1 u2) = u2 := xorVec_involutive u1 u2
      simp [h0, h1']
    rw [hsum1] at hk1
    have hp1 : (2 : Int) ^ 1 = 2 := rfl
    have hp3 : (2 : Int) ^ 3 = 8 := rfl
    rw [hp1, hp3] at hk1; omega
  -- 2-flat bound via F = {u1, u2, u3, u1 ⊕ u2 ⊕ u3}: 8*(q u1 + q u2 + q u3 + q u4) ≤ 4*S + 4*E
  have h2flat : 2 * (q u1 + q u2 + q u3) ≤ S + E := by
    let v1 := xorVec u1 u2
    let v2 := xorVec u1 u3
    let L2 : Vec 2 → Vec 6 := fun z =>
      xorVec (if z ⟨0, by decide⟩ then v1 else zeroVec 6)
             (if z ⟨1, by decide⟩ then v2 else zeroVec 6)
    have hlin2 : ∀ z1 z2 : Vec 2, L2 (xorVec z1 z2) = xorVec (L2 z1) (L2 z2) := by
      intro z1 z2; funext i; dsimp only [L2, xorVec]
      cases h10 : z1 ⟨0, by decide⟩ <;> cases h11 : z1 ⟨1, by decide⟩ <;>
        cases h20 : z2 ⟨0, by decide⟩ <;> cases h21 : z2 ⟨1, by decide⟩ <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
                   Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        dsimp only [xorVec, zeroVec] <;>
        cases v1 i <;> cases v2 i <;> rfl
    have hinj2 : ∀ z1 z2 : Vec 2, L2 z1 = L2 z2 → z1 = z2 := by
      intro z1 z2 heq
      have hne1 : v1 ≠ zeroVec 6 := by
        intro h; apply h12; have := congrArg (xorVec u1) h
        rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
      have hne2 : v2 ≠ zeroVec 6 := by
        intro h; apply h13; have := congrArg (xorVec u1) h
        rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
      have hne12 : xorVec v1 v2 ≠ zeroVec 6 := by
        intro h; apply h23
        have h1' : xorVec v1 v2 = xorVec u2 u3 := by
          funext i; dsimp only [v1, v2, xorVec]; cases u1 i <;> cases u2 i <;> cases u3 i <;> rfl
        rw [h1'] at h
        have := congrArg (xorVec u2) h
        rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
      funext i
      have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
        match i with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      dsimp only [L2] at heq
      cases a0 : z1 ⟨0, by decide⟩ <;> cases a1 : z1 ⟨1, by decide⟩ <;>
        cases b0 : z2 ⟨0, by decide⟩ <;> cases b1 : z2 ⟨1, by decide⟩ <;>
        simp only [a0, a1, b0, b1, Bool.false_eq_true, ↓reduceIte,
                   xorVec_zero_left, xorVec_zero_right] at heq
      all_goals
        first
        | (rcases hi with h | h <;> rw [h] <;> simp only [a0, a1, b0, b1] <;> done)
        | exact False.elim (hne1 heq)
        | exact False.elim (hne1 heq.symm)
        | exact False.elim (hne2 heq)
        | exact False.elim (hne2 heq.symm)
        | exact False.elim (hne12 heq)
        | exact False.elim (hne12 heq.symm)
        | (exfalso; apply hne12; have h' := congrArg (xorVec v1) heq
           rw [xorVec_self] at h'; exact h'.symm)
        | (exfalso; apply hne12; have h' := congrArg (xorVec v2) heq
           rw [xorVec_self, xorVec_comm] at h'; exact h'.symm)
        | (exfalso; apply hne2; have h' := congrArg (xorVec v1) heq
           rw [xorVec_involutive, xorVec_self] at h'; exact h')
        | (exfalso; apply hne2; have h' := congrArg (xorVec v1) heq
           rw [xorVec_self, xorVec_involutive] at h'; exact h'.symm)
        | (exfalso; apply hne1; have h' := congrArg (fun w => xorVec w v2) heq
           dsimp only at h'; rw [xorVec_assoc, xorVec_self, xorVec_zero_right, xorVec_self] at h'; exact h')
        | (exfalso; apply hne1; have h' := congrArg (fun w => xorVec w v2) heq
           dsimp only at h'; rw [xorVec_self, xorVec_assoc, xorVec_self, xorVec_zero_right] at h'; exact h'.symm)
        | (exfalso; apply hne1; have h' := congrArg (fun w => xorVec w v2) heq
           dsimp only at h'; rw [xorVec_self, xorVec_assoc, xorVec_self, xorVec_zero_right] at h'; exact h')
    have hF2 : ∀ z : Vec 2, b (xorVec u1 (L2 z)) = false := by
      intro z; dsimp only [L2]
      cases a0 : z ⟨0, by decide⟩ <;> cases a1 : z ⟨1, by decide⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, xorVec_zero_left, xorVec_zero_right]
      · exact hb1
      · dsimp only [v2]; rw [xorVec_involutive]; exact hb3
      · dsimp only [v1]; rw [xorVec_involutive]; exact hb2
      · have h4 : xorVec u1 (xorVec v1 v2) = xorVec (xorVec u1 u2) u3 := by
          funext i; dsimp only [v1, v2, xorVec]; cases u1 i <;> cases u2 i <;> cases u3 i <;> rfl
        rw [h4]; exact hflat
    have hk2 := bent_cone_k_flat_all_d 3 2 hb hb0 hnn hsum hcone u1 L2 hlin2 hinj2 hF2
    have hsum2 : sumVecs (fun z : Vec 2 => q (xorVec u1 (L2 z))) =
        q u1 + q u3 + (q u2 + q (xorVec (xorVec u1 u2) u3)) := by
      have e00 : xorVec u1 (L2 (consVec false (consVec false (zeroVec 0)))) = u1 := by
        change xorVec u1 (xorVec (zeroVec 6) (zeroVec 6)) = u1
        rw [xorVec_zero_left, xorVec_zero_right]
      have e01 : xorVec u1 (L2 (consVec false (consVec true (zeroVec 0)))) = u3 := by
        change xorVec u1 (xorVec (zeroVec 6) v2) = u3
        rw [xorVec_zero_left]; dsimp only [v2]; exact xorVec_involutive u1 u3
      have e10 : xorVec u1 (L2 (consVec true (consVec false (zeroVec 0)))) = u2 := by
        change xorVec u1 (xorVec v1 (zeroVec 6)) = u2
        rw [xorVec_zero_right]; dsimp only [v1]; exact xorVec_involutive u1 u2
      have e11 : xorVec u1 (L2 (consVec true (consVec true (zeroVec 0)))) = xorVec (xorVec u1 u2) u3 := by
        change xorVec u1 (xorVec v1 v2) = xorVec (xorVec u1 u2) u3
        funext i; dsimp only [v1, v2, xorVec]; cases u1 i <;> cases u2 i <;> cases u3 i <;> rfl
      simp only [sumVecs, e00, e01, e10, e11]
    rw [hsum2] at hk2
    have hq4_nn := hnn (xorVec (xorVec u1 u2) u3)
    have hp2 : (2 : Int) ^ 2 = 4 := rfl
    have hp3 : (2 : Int) ^ 3 = 8 := rfl
    rw [hp2, hp3] at hk2; omega
  -- Bound ∑ q(x)^2 ≤ q u1^2 + q u2^2 + (S - q u1 - q u2) * q u3
  have hsq_le : sumVecs (fun x : Vec 6 => q x * q x) ≤
      q u1 * q u1 + q u2 * q u2 + (S - q u1 - q u2) * q u3 := by
    have hpt : ∀ x : Vec 6, q x * q x ≤
        (if x = u1 then q u1 * q u1 - q u3 * q u1 else 0) +
        (if x = u2 then q u2 * q u2 - q u3 * q u2 else 0) + q u3 * q x := by
      intro x
      by_cases hx1 : x = u1
      · subst hx1; rw [if_pos rfl, if_neg h12]; omega
      · rw [if_neg hx1, Int.zero_add]
        by_cases hx2 : x = u2
        · subst hx2; rw [if_pos rfl]; omega
        · rw [if_neg hx2, Int.zero_add]
          have hle := htop x hx1 hx2
          exact Int.mul_le_mul_of_nonneg_right hle (hnn x)
    have hs := sumVecs_mono hpt
    rw [sumVecs_add, sumVecs_add, sumVecs_ite_eq u1, sumVecs_ite_eq u2, sumVecs_mul_left, hsum] at hs
    have hlin : (q u1 * q u1 - q u3 * q u1) + (q u2 * q u2 - q u3 * q u2) + q u3 * S =
        q u1 * q u1 + q u2 * q u2 + (S - q u1 - q u2) * q u3 := by
      simp only [Int.sub_mul, Int.mul_comm (q u3) S, Int.mul_comm (q u3) (q u1), Int.mul_comm (q u3) (q u2)]
      omega
    rw [hlin] at hs; exact hs
  have hsum3 : q u1 + q u2 + q u3 ≤ S := by
    have hpt : ∀ x : Vec 6,
        (if x = u1 then q u1 else 0) + (if x = u2 then q u2 else 0) + (if x = u3 then q u3 else 0) ≤ q x := by
      intro x
      by_cases h1' : x = u1
      · subst h1'; rw [if_pos rfl, if_neg h12, if_neg h13]; omega
      · by_cases h2' : x = u2
        · subst h2'; rw [if_neg h1', if_pos rfl, if_neg h23]; omega
        · by_cases h3' : x = u3
          · subst h3'; rw [if_neg h1', if_neg h2', if_pos rfl]; omega
          · rw [if_neg h1', if_neg h2', if_neg h3']; have := hnn x; omega
    have hs := sumVecs_mono hpt
    rw [sumVecs_add, sumVecs_add, sumVecs_ite_eq u1, sumVecs_ite_eq u2, sumVecs_ite_eq u3, hsum] at hs
    exact hs
  have hcore := d3_flat_top3_core_ineq hS hE0 hES h3E (hnn u3) hord23 hord12 h1 hpair h2flat hsum3
  omega

/-- **THEOREM 12 (`bent_cone_d3_all_eps_ge_one_third` — UNCONDITIONAL `d = 3` Bent-Cone Closure for ALL Bent Functions & ALL `ε ∈ [1/3, 1]`):**
    For EVERY bent function `b : F_2^6 → F_2` (ARBITRARY algebraic degree, ZERO Rothaus classification!)
    with `W_b(0) = 8`, EVERY Bent-Cone vector `q` supported on `B_+` with `q ≥ 0`, `∑ q = S`,
    and `s_b(a) * W_q(a) ≥ -E` for all `a ≠ 0`, whenever `S ≤ 3 * E` and `E ≤ S`:
    **`8 * ∑_{u} q(u)^2 ≤ S^2 + 7 * E^2`**! -/
theorem bent_cone_d3_all_eps_ge_one_third
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E) (hES : E ≤ S) (h3E : S ≤ 3 * E)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := by
  -- |B_+| = 36 ≥ 3, so we can always pick 3 distinct Top-3 elements u1, u2, u3 ∈ B_+!
  have hBp_cnt : sumVecs (fun x : Vec 6 => if b x = false then (1 : Int) else 0) = 36 := by
    have hw := hb0
    unfold walshBool walsh at hw
    have hpw : ∀ x : Vec 6, sign (b x) * sign (dot (zeroVec 6) x) =
        2 * (if b x = false then (1 : Int) else 0) - 1 := by
      intro x; rw [dot_zero_left, sign_false, Int.mul_one]; cases b x <;> decide
    rw [sumVecs_congr hpw, sumVecs_sub, sumVecs_mul_left, sumVecs_const, Int.mul_one] at hw
    have h64 : (2 : Int) ^ 6 = 64 := rfl
    rw [h64] at hw; omega
  have hex1 : ∃ x : Vec 6, b x = false := by
    apply Classical.byContradiction; intro hno
    have hz : sumVecs (fun x : Vec 6 => if b x = false then (1 : Int) else 0) = 0 := by
      have h0 : ∀ x : Vec 6, (if b x = false then (1 : Int) else 0) = 0 := by
        intro x; cases hx : b x
        · exact False.elim (hno ⟨x, hx⟩)
        · rfl
      rw [sumVecs_congr h0, sumVecs_const, Int.mul_zero]
    omega
  obtain ⟨u1, hb1, hmax1⟩ := exists_argmax_vec_pred q (fun x => b x = false) hex1
  have hex2 : ∃ x : Vec 6, b x = false ∧ x ≠ u1 := by
    apply Classical.byContradiction; intro hno
    have hle : sumVecs (fun x : Vec 6 => if b x = false then (1 : Int) else 0) ≤
        sumVecs (fun x : Vec 6 => if x = u1 then (1 : Int) else 0) := by
      apply sumVecs_mono; intro x
      by_cases hx : x = u1
      · rw [if_pos hx]; cases b x <;> decide
      · rw [if_neg hx]; cases hbx : b x
        · exact False.elim (hno ⟨x, hbx, hx⟩)
        · decide
    rw [sumVecs_ite_eq u1, hBp_cnt] at hle; omega
  obtain ⟨u2, ⟨hb2, hu21⟩, hmax2⟩ := exists_argmax_vec_pred q (fun x => b x = false ∧ x ≠ u1) hex2
  have hex3 : ∃ x : Vec 6, b x = false ∧ x ≠ u1 ∧ x ≠ u2 := by
    apply Classical.byContradiction; intro hno
    have hle : sumVecs (fun x : Vec 6 => if b x = false then (1 : Int) else 0) ≤
        sumVecs (fun x : Vec 6 => (if x = u1 then (1 : Int) else 0) + (if x = u2 then (1 : Int) else 0)) := by
      apply sumVecs_mono; intro x
      by_cases hx1 : x = u1
      · rw [if_pos hx1]; by_cases hx2 : x = u2
        · rw [if_pos hx2]; cases b x <;> decide
        · rw [if_neg hx2]; cases b x <;> decide
      · by_cases hx2 : x = u2
        · rw [if_neg hx1, if_pos hx2]; cases b x <;> decide
        · rw [if_neg hx1, if_neg hx2]; cases hbx : b x
          · exact False.elim (hno ⟨x, hbx, hx1, hx2⟩)
          · decide
    rw [sumVecs_add, sumVecs_ite_eq u1, sumVecs_ite_eq u2, hBp_cnt] at hle; omega
  obtain ⟨u3, ⟨hb3, hu31, hu32⟩, hmax3⟩ :=
    exists_argmax_vec_pred q (fun x => b x = false ∧ x ≠ u1 ∧ x ≠ u2) hex3
  have h12 : u1 ≠ u2 := fun h => hu21 h.symm
  have h13 : u1 ≠ u3 := fun h => hu31 h.symm
  have h23 : u2 ≠ u3 := fun h => hu32 h.symm
  have hord12 : q u2 ≤ q u1 := hmax1 u2 hb2
  have hord23 : q u3 ≤ q u2 := hmax2 u3 ⟨hb3, hu31⟩
  have htop : ∀ x : Vec 6, x ≠ u1 → x ≠ u2 → q x ≤ q u3 := by
    intro x hx1 hx2
    cases hbx : b x
    · exact hmax3 x ⟨hbx, hx1, hx2⟩
    · rw [hsupp x hbx]; exact hnn u3
  cases h4 : b (xorVec (xorVec u1 u2) u3)
  · exact bent_cone_d3_flat_top3_ge_one_third hb hb0 hnn hsupp hsum hE0 hES h3E hcone
      u1 u2 u3 h12 h13 h23 hb1 hb2 hb3 h4 hord12 hord23 htop
  · exact bent_cone_d3_case1_nonflat_top3 hb hb0 hnn hsupp hsum hE0 hES hcone
      u1 u2 u3 h12 h13 h23 hb1 hb2 hb3 h4 hord12 hord23 htop

end D3BentConeOneThird

#print axioms D3BentConeOneThird.bent_cone_d3_flat_top3_ge_one_third
#print axioms D3BentConeOneThird.bent_cone_d3_all_eps_ge_one_third


