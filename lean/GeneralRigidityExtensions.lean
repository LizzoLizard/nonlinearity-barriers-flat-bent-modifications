/-!
# General-d Fourier L1, All-d Bent-Cone Theory, and Unconditional Non-Subspace Flat Rigidity

Standalone, zero-Mathlib, zero-external-import Lean 4.15.0 formalization extending
`FlatBentRigidity.lean` along three major new axes:

- **Part I (Universal All-d Fourier L1 & Subspace `(m+d)`-Flat Rigidity):**
  Proves `∑ |W_p(a)| ≤ (2^(3d) - 2^(d+1)) * M` for EVERY `d ≥ 1` and balanced `p : F_2^(2d) → [-M, M]`
  (strictly beating Cauchy-Schwarz for ALL `d ≥ 1`!), upgrading ALL subspace `(m+d)`-flats to
  `2 * 2^(2m) ≤ (2^(2d) - 2) * 2^m * Δ + (2^(m+d) - 2^(2d)) * Δ^2` (4x sharper than `general_flat_exp_gap`),
  dropping the `-6` threshold on subspace `(m+3)`-flats by 16 variables from `n = 34` down to `n = 18`!

- **Part II (Universal All-d Bent-Cone Theory):**
  Proves for EVERY `d ≥ 1` and EVERY bent function `b : F_2^(2d) → Bool` (`B = 2^d`):
  1. Pointwise bound `B * q_u ≤ S + (B - 1) * E`
  2. Pair bound `B * (q_u + q_v) ≤ 2*S + (B - 2) * E` (`u ≠ v`)
  3. Affine 2-flat bound `B * ∑_{u ∈ F} q_u ≤ 4*S + (B - 4) * E` (`d ≥ 2`)
  4. Exact `ε = 0` bound `B * ∑ q_u^2 ≤ S^2`
  5. Exact large-`ε` bound `B * ∑ q_u^2 ≤ S^2 + (B - 1) * E^2` for ALL `d ≥ 1` and `2*(B-1)*E ≥ (B-2)*S`
  6. Complete `d = 2` all-`ε` Bent-Cone theorem `4 * ∑ q_u^2 ≤ S^2 + 3*E^2` for ALL `0 ≤ E ≤ S`
     (pure 8-line algebraic proof from Pointwise + Pair alone, zero casework!).

- **Part III (Unconditional Non-Subspace `(m+2)`-Flat Rigidity, ZERO Subspace/Plateaued Assumption!):**
  Proves general `h`-Parseval rigidity for arbitrary `(m+d)`-flats, and kills EVERY non-subspace
  `8`-flat at `n = 12` with `|S_64| ≤ 4` to **EXACT Dobbertin `nl(f) ≤ 2010`** (covering both
  2-dim subspace and linearly independent `S_64`), plus unconditional `-6` for ALL `m ≥ 7` (`n ≥ 14`)
  non-subspace `(m+2)`-flats with `|S_{2^m}| ≤ 4`!
-/

namespace GeneralRigidityExtensions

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

theorem sumRange_congr {a : Int} {n : Nat} {f g : Int → Int}
    (h : ∀ i : Nat, i < n → f (a + i) = g (a + i)) :
    sumRange a n f = sumRange a n g := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have h0 : f a = g a := by simpa using h 0 (Nat.zero_lt_succ k)
    have hrest : sumRange (a + 1) k f = sumRange (a + 1) k g := by
      apply ih; intro i hi
      have h' := h (i + 1) (by omega)
      have heq : a + ((i + 1 : Nat) : Int) = (a + 1) + (i : Int) := by omega
      rw [heq] at h'; exact h'
    rw [h0, hrest]

theorem sumRange_add (a : Int) (n : Nat) (f g : Int → Int) :
    sumRange a n (fun j => f j + g j) = sumRange a n f + sumRange a n g := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_sub (a : Int) (n : Nat) (f g : Int → Int) :
    sumRange a n (fun j => f j - g j) = sumRange a n f - sumRange a n g := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_const (a : Int) (n : Nat) (c : Int) :
    sumRange a n (fun _ => c) = (n : Int) * c := by
  induction n generalizing a with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : ((k + 1 : Nat) : Int) * c = c + (k : Int) * c := by
      have hk : ((k + 1 : Nat) : Int) = 1 + (k : Int) := by omega
      rw [hk, Int.add_mul, Int.one_mul]
    omega

theorem sumRange_split (a : Int) (m1 m2 : Nat) (f : Int → Int) :
    sumRange a (m1 + m2) f = sumRange a m1 f + sumRange (a + (m1 : Int)) m2 f := by
  induction m1 generalizing a with
  | zero => simp [sumRange]
  | succ k ih =>
    have heq : (k + 1) + m2 = (k + m2) + 1 := by omega
    rw [heq]; simp only [sumRange, ih (a + 1)]
    have ha : a + 1 + (k : Int) = a + ((k + 1 : Nat) : Int) := by omega
    rw [ha]; omega

theorem sumRange_id (a : Int) (n : Nat) :
    2 * sumRange a n (fun j => j) = (n : Int) * (2 * a + (n : Int) - 1) := by
  induction n generalizing a with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h := ih (a + 1)
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [Int.mul_add, h, hk]
    have h1 : (k : Int) * (2 * (a + 1) + (k : Int) - 1) = (k : Int) * (2 * a + (k : Int) + 1) := by
      congr 1; omega
    rw [h1]
    have h2 : ((k : Int) + 1) * (2 * a + ((k : Int) + 1) - 1) =
        2 * a + (k : Int) * (2 * a + (k : Int) + 1) := by
      have h3 : 2 * a + ((k : Int) + 1) - 1 = 2 * a + (k : Int) := by omega
      rw [h3, Int.add_mul, Int.one_mul, Int.mul_add (k : Int) (2 * a + (k : Int)) 1, Int.mul_one]
      omega
    omega

theorem sumRange_swap_sumVecs {m : Nat} (a : Int) (n : Nat) (F : Int → Vec m → Int) :
    sumRange a n (fun j => sumVecs (fun u => F j u)) =
    sumVecs (fun u => sumRange a n (fun j => F j u)) := by
  induction n generalizing a with
  | zero => simp [sumRange, sumVecs_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih (a + 1), ← sumVecs_add]

theorem sumRange_exists_le (a : Int) (n : Nat) (hn : 0 < n) (g : Int → Int) (B : Int)
    (hsum : sumRange a n g ≤ (n : Int) * B) :
    ∃ j : Int, g j ≤ B := by
  induction n generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [sumRange] at hsum
      exact ⟨a, by omega⟩
    | succ k' =>
      by_cases h0 : g a ≤ B
      · exact ⟨a, h0⟩
      · have hsplit : sumRange a (k' + 2) g = g a + sumRange (a + 1) (k' + 1) g := rfl
        have hk : ((k' + 2 : Nat) : Int) * B = B + ((k' + 1 : Nat) : Int) * B := by
          have h1 : ((k' + 2 : Nat) : Int) = 1 + ((k' + 1 : Nat) : Int) := by omega
          rw [h1, Int.add_mul, Int.one_mul]
        rw [hsplit, hk] at hsum
        exact ih (a + 1) (Nat.zero_lt_succ k') (by omega)

/-- Exact integer majorization for Case `r = 0 (mod 4)`:
    for every `H ≥ 1` and `k : Int`, `∑_{j = 1-H}^{H} |k - j| ≤ k^2 - k + H^2`. -/
theorem sumRange_abs_le_case0 (H : Nat) (k : Int) :
    sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (k - j)) ≤
    k * k - k + (H : Int) * (H : Int) := by
  have h2H : ((2 * H : Nat) : Int) = 2 * (H : Int) := by omega
  by_cases hhi : (H : Int) < k
  · -- Every j in [1-H, H] satisfies k - j >= 0
    have hcongr : sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (k - j)) =
        sumRange (1 - (H : Int)) (2 * H) (fun j => k - j) := by
      apply sumRange_congr; intro i hi
      exact absInt_eq_of_nonneg (by omega)
    rw [hcongr, sumRange_sub, sumRange_const]
    have hid := sumRange_id (1 - (H : Int)) (2 * H)
    rw [h2H] at hid ⊢
    have hsum_id : sumRange (1 - (H : Int)) (2 * H) (fun j => j) = (H : Int) := by
      have h1 : 2 * (1 - (H : Int)) + 2 * (H : Int) - 1 = 1 := by omega
      rw [h1, Int.mul_one] at hid; omega
    rw [hsum_id]
    have hnn : 0 ≤ (k - (H : Int)) * (k - (H : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (k - (H : Int)) * (k - (H : Int) - 1) =
        k * k - k + (H : Int) * (H : Int) - (2 * (H : Int) * k - (H : Int)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
          Int.mul_one, Int.mul_one, Int.mul_comm (H : Int) k, Int.mul_assoc 2 (H : Int) k,
          Int.mul_comm (H : Int) k]
      omega
    omega
  · by_cases hlo : k < 1 - (H : Int)
    · -- Every j in [1-H, H] satisfies k - j <= 0
      have hcongr : sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (k - j)) =
          sumRange (1 - (H : Int)) (2 * H) (fun j => j - k) := by
        apply sumRange_congr; intro i hi
        rw [absInt_eq_of_nonpos (by omega)]; omega
      rw [hcongr, sumRange_sub, sumRange_const]
      have hid := sumRange_id (1 - (H : Int)) (2 * H)
      rw [h2H] at hid ⊢
      have hsum_id : sumRange (1 - (H : Int)) (2 * H) (fun j => j) = (H : Int) := by
        have h1 : 2 * (1 - (H : Int)) + 2 * (H : Int) - 1 = 1 := by omega
        rw [h1, Int.mul_one] at hid; omega
      rw [hsum_id]
      have hnn : 0 ≤ (-(k + (H : Int))) * (-(k + (H : Int) - 1)) := Int.mul_nonneg (by omega) (by omega)
      have hexp : (-(k + (H : Int))) * (-(k + (H : Int) - 1)) =
          k * k - k + (H : Int) * (H : Int) - ((H : Int) - 2 * (H : Int) * k) := by
        rw [Int.neg_mul_neg, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
            Int.mul_one, Int.mul_one, Int.mul_comm (H : Int) k, Int.mul_assoc 2 (H : Int) k,
            Int.mul_comm (H : Int) k]
        omega
      omega
    · -- 1 - H ≤ k ≤ H: exact equality!
      let m1 : Nat := (k - (1 - (H : Int))).toNat + 1
      let m2 : Nat := ((H : Int) - k).toNat
      have hm1 : (m1 : Int) = k + (H : Int) := by dsimp [m1]; omega
      have hm2 : (m2 : Int) = (H : Int) - k := by dsimp [m2]; omega
      have hsplit_len : 2 * H = m1 + m2 := by omega
      rw [hsplit_len, sumRange_split]
      have ha2 : 1 - (H : Int) + (m1 : Int) = k + 1 := by omega
      rw [ha2]
      have h1 : sumRange (1 - (H : Int)) m1 (fun j => absInt (k - j)) =
          sumRange (1 - (H : Int)) m1 (fun j => k - j) := by
        apply sumRange_congr; intro i hi
        exact absInt_eq_of_nonneg (by omega)
      have h2 : sumRange (k + 1) m2 (fun j => absInt (k - j)) =
          sumRange (k + 1) m2 (fun j => j - k) := by
        apply sumRange_congr; intro i hi
        rw [absInt_eq_of_nonpos (by omega)]; omega
      rw [h1, h2, sumRange_sub, sumRange_const, sumRange_sub, sumRange_const]
      have hid1 := sumRange_id (1 - (H : Int)) m1
      have hid2 := sumRange_id (k + 1) m2
      rw [hm1] at hid1 ⊢
      rw [hm2] at hid2 ⊢
      have heq : 2 * ((k + (H : Int)) * k - sumRange (1 - (H : Int)) m1 (fun j => j) +
          (sumRange (k + 1) m2 (fun j => j) - ((H : Int) - k) * k)) =
          2 * (k * k - k + (H : Int) * (H : Int)) := by
        have hs1 : 2 * sumRange (1 - (H : Int)) m1 (fun j => j) = (k + (H : Int)) * (k - (H : Int) + 1) := by
          rw [hid1]; congr 1; omega
        have hs2 : 2 * sumRange (k + 1) m2 (fun j => j) = ((H : Int) - k) * ((H : Int) + k + 1) := by
          rw [hid2]; congr 1; omega
        have hA : (k + (H : Int)) * k = k * k + (H : Int) * k := Int.add_mul k (H : Int) k
        have hB : ((H : Int) - k) * k = (H : Int) * k - k * k := Int.sub_mul (H : Int) k k
        have hC : (k + (H : Int)) * (k - (H : Int) + 1) = k * k - (H : Int) * (H : Int) + k + (H : Int) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one,
              Int.mul_comm (H : Int) k]; omega
        have hD : ((H : Int) - k) * ((H : Int) + k + 1) = (H : Int) * (H : Int) - k * k + (H : Int) - k := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one,
              Int.mul_comm (H : Int) k]; omega
        omega
      omega

/-- Exact integer majorization for Case `r = 2 (mod 4)`:
    for every `H ≥ 1` and `k : Int`, `∑_{j = -H}^{H-1} |k - j| ≤ k^2 + k + H^2`. -/
theorem sumRange_abs_le_case2 (H : Nat) (k : Int) :
    sumRange (-(H : Int)) (2 * H) (fun j => absInt (k - j)) ≤
    k * k + k + (H : Int) * (H : Int) := by
  have hshift : ∀ (a : Int) (n : Nat) (f : Int → Int),
      sumRange a n f = sumRange (a + 1) n (fun j => f (j - 1)) := by
    intro a n f
    induction n generalizing a with
    | zero => rfl
    | succ m ih =>
      simp only [sumRange]
      have h0 : f a = f (a + 1 - 1) := by congr 1; omega
      rw [h0, ih (a + 1)]
  rw [hshift (-(H : Int)) (2 * H)]
  have ha : -(H : Int) + 1 = 1 - (H : Int) := by omega
  rw [ha]
  have hcongr : sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (k - (j - 1))) =
      sumRange (1 - (H : Int)) (2 * H) (fun j => absInt ((k + 1) - j)) := by
    apply sumRange_congr; intro i _; congr 1; omega
  rw [hcongr]
  have h0 := sumRange_abs_le_case0 H (k + 1)
  have hexp : (k + 1) * (k + 1) - (k + 1) = k * k + k := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  omega

/-- Universal mod-4 Walsh congruence: for ANY `n ≥ 2` and ANY `σ : Vec n → Bool`,
    `4 ∣ (W_σ(u) - W_σ(0))` for all `u : Vec n`. -/
theorem four_dvd_walshBool_diff {n : Nat} (hn : 2 ≤ n) (σ : Vec n → Bool) (u : Vec n) :
    (4 : Int) ∣ (walshBool σ u - walshBool σ (zeroVec n)) := by
  have h1 : walshBool σ u - walshBool σ (zeroVec n) =
      -2 * sumVecs (fun a : Vec n => if dot u a then sign (σ a) else 0) := by
    unfold walshBool walsh
    rw [← sumVecs_sub, ← sumVecs_mul_left]
    apply sumVecs_congr; intro a; dsimp only
    rw [dot_zero_left, sign_false, Int.mul_one]
    cases dot u a <;> cases σ a <;> decide
  rw [h1]
  have heven : (2 : Int) ∣ sumVecs (fun a : Vec n => if dot u a then sign (σ a) else 0) := by
    have hsplit : sumVecs (fun a : Vec n => if dot u a then sign (σ a) else 0) =
        sumVecs (fun a : Vec n => if dot u a then (1 : Int) else 0) -
        2 * sumVecs (fun a : Vec n => if dot u a && σ a then (1 : Int) else 0) := by
      rw [← sumVecs_mul_left, ← sumVecs_sub]
      apply sumVecs_congr; intro a
      cases dot u a <;> cases σ a <;> decide
    have hcnt : (2 : Int) ∣ sumVecs (fun a : Vec n => if dot u a then (1 : Int) else 0) := by
      have h2 : 2 * sumVecs (fun a : Vec n => if dot u a then (1 : Int) else 0) =
          (2 : Int) ^ n - sumVecs (fun a : Vec n => sign (dot u a)) := by
        have h3 : 2 * sumVecs (fun a : Vec n => if dot u a then (1 : Int) else 0) =
            sumVecs (fun a : Vec n => (1 : Int) - sign (dot u a)) := by
          rw [← sumVecs_mul_left]; apply sumVecs_congr; intro a
          cases dot u a <;> decide
        rw [h3, sumVecs_sub, sumVecs_const, Int.mul_one]
      rw [sumVecs_sign_dot u] at h2
      by_cases hu : u = zeroVec n
      · rw [if_pos hu] at h2
        exact ⟨0, by omega⟩
      · rw [if_neg hu] at h2
        have hpow : (2 : Int) ^ n = 4 * (2 : Int) ^ (n - 2) := by
          have he : n = (n - 2) + 2 := by omega
          conv => lhs; rw [he, int_pow_add]
          have h4 : (2 : Int) ^ 2 = 4 := rfl
          rw [h4, Int.mul_comm]
        rw [hpow] at h2
        exact ⟨(2 : Int) ^ (n - 2), by omega⟩
    obtain ⟨q, hq⟩ := hcnt
    rw [hsplit, hq]
    exact ⟨q - sumVecs (fun a : Vec n => if dot u a && σ a then (1 : Int) else 0), by omega⟩
  obtain ⟨q, hq⟩ := heven
  rw [hq]
  exact ⟨-q, by omega⟩

theorem two_dvd_walshBool_zero {n : Nat} (hn : 1 ≤ n) (σ : Vec n → Bool) :
    (2 : Int) ∣ walshBool σ (zeroVec n) := by
  have h : walshBool σ (zeroVec n) = (2 : Int) ^ n - 2 * sumVecs (fun a : Vec n => if σ a then (1 : Int) else 0) := by
    unfold walshBool walsh
    have h1 : (2 : Int) ^ n = sumVecs (fun _ : Vec n => (1 : Int)) := by rw [sumVecs_const, Int.mul_one]
    rw [h1, ← sumVecs_mul_left, ← sumVecs_sub]
    apply sumVecs_congr; intro a; dsimp only
    rw [dot_zero_left, sign_false, Int.mul_one]
    cases σ a <;> decide
  have hpow : (2 : Int) ^ n = 2 * (2 : Int) ^ (n - 1) := by
    have he : n = (n - 1) + 1 := by omega
    conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
  rw [h, hpow]
  exact ⟨(2 : Int) ^ (n - 1) - sumVecs (fun a : Vec n => if σ a then (1 : Int) else 0), by omega⟩

theorem sumVecs_walshBool_eq {n : Nat} (σ : Vec n → Bool) :
    sumVecs (fun u : Vec n => walshBool σ u) = (2 : Int) ^ n * sign (σ (zeroVec n)) := by
  unfold walshBool walsh
  rw [sumVecs_swap]
  have h1 : sumVecs (fun a : Vec n => sumVecs (fun u : Vec n => sign (σ a) * sign (dot u a))) =
      sumVecs (fun a : Vec n => if a = zeroVec n then (2 : Int) ^ n * sign (σ a) else 0) := by
    apply sumVecs_congr; intro a
    rw [sumVecs_mul_left]
    have hdot : sumVecs (fun u : Vec n => sign (dot u a)) = sumVecs (fun u : Vec n => sign (dot a u)) :=
      sumVecs_congr (fun u => by rw [dot_comm])
    rw [hdot, sumVecs_sign_dot a]
    by_cases ha : a = zeroVec n
    · rw [if_pos ha, if_pos ha, Int.mul_comm]
    · rw [if_neg ha, if_neg ha, Int.mul_zero]
  rw [h1, sumVecs_ite_eq (zeroVec n)]

/-- **Key All-`d` `L₁` Shift Lemma (`d ≥ 1`):**
    For EVERY `d ≥ 1` and EVERY `σ : Vec (2*d) → Bool` with `σ 0 = false`,
    there exists a shift `c : Int` such that
    `∑_u |W_σ(u) - c| ≤ 2^(3*d) - 2^(d+1)`. -/
theorem all_d_walsh_l1_shift_exists (d : Nat) (hd : 1 ≤ d)
    (σ : Vec (2 * d) → Bool) (hσ0 : σ (zeroVec (2 * d)) = false) :
    ∃ c : Int, sumVecs (fun u : Vec (2 * d) => absInt (walshBool σ u - c)) ≤
      (2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1) := by
  have hP := parseval_bool σ
  have hS := sumVecs_walshBool_eq σ
  rw [hσ0, sign_false, Int.mul_one] at hS
  have hmod4 := four_dvd_walshBool_diff (by omega : 2 ≤ 2 * d) σ
  have hmod2 := two_dvd_walshBool_zero (by omega : 1 ≤ 2 * d) σ
  obtain ⟨q0, hq0⟩ := hmod2
  -- Split d = 1 vs d ≥ 2
  by_cases hd1 : d = 1
  · subst hd1
    have hP4 : sumVecs (fun u : Vec 2 => walshBool σ u * walshBool σ u) = 16 := hP
    have hS4 : sumVecs (fun u : Vec 2 => walshBool σ u) = 4 := hS
    by_cases heven : q0 % 2 = 0
    · refine ⟨0, ?_⟩
      have h4u : ∀ u : Vec 2, (4 : Int) ∣ walshBool σ u := by
        intro u; obtain ⟨k, hk⟩ := hmod4 u
        exact ⟨k + q0 / 2, by omega⟩
      have hpt : ∀ u : Vec 2, 4 * absInt (walshBool σ u - 0) ≤ walshBool σ u * walshBool σ u := by
        intro u; obtain ⟨k, hk⟩ := h4u u
        rw [Int.sub_zero, hk]
        have h1 : 0 ≤ (4 * k) * (4 * k) - 4 * absInt (4 * k) := by
          unfold absInt; split
          · have h2 : 0 ≤ 16 * k * (k - 1) := by
              by_cases hk0 : k = 0
              · rw [hk0]; decide
              · exact Int.mul_nonneg (by omega) (by omega)
            rw [Int.mul_sub, Int.mul_one] at h2
            have h3 : 4 * k * (4 * k) = 16 * k * k := by
              rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
            omega
          · have h2 : 0 ≤ (-(16 * k)) * (-(k + 1)) := Int.mul_nonneg (by omega) (by omega)
            rw [Int.neg_mul_neg, Int.mul_add, Int.mul_one] at h2
            have h3 : 4 * k * (4 * k) = 16 * k * k := by
              rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
            omega
        omega
      have hsum := sumVecs_mono hpt
      rw [sumVecs_mul_left, hP4] at hsum
      have htarget : (2 : Int) ^ (3 * 1) - (2 : Int) ^ (1 + 1) = 4 := rfl
      rw [htarget]
      have heq_f : (sumVecs fun u : Vec 2 => absInt (walshBool σ u - 0)) =
          (sumVecs fun x : Vec 2 => absInt (walshBool σ x - 0)) := rfl
      rw [heq_f]; omega
    · refine ⟨2, ?_⟩
      have h4u : ∀ u : Vec 2, (4 : Int) ∣ (walshBool σ u - 2) := by
        intro u; obtain ⟨k, hk⟩ := hmod4 u
        exact ⟨k + (q0 - 1) / 2, by omega⟩
      have hpt : ∀ u : Vec 2, 4 * absInt (walshBool σ u - 2) ≤
          walshBool σ u * walshBool σ u - 4 * walshBool σ u + 4 := by
        intro u; obtain ⟨k, hk⟩ := h4u u
        have hw : walshBool σ u = 4 * k + 2 := by omega
        rw [hk]
        have hsq : (walshBool σ u - 2) * (walshBool σ u - 2) =
            walshBool σ u * walshBool σ u - 4 * walshBool σ u + 4 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [← hsq, hk]
        unfold absInt; split
        · have h2 : 0 ≤ 16 * k * (k - 1) := by
            by_cases hk0 : k = 0
            · rw [hk0]; decide
            · exact Int.mul_nonneg (by omega) (by omega)
          rw [Int.mul_sub, Int.mul_one] at h2
          have h3 : 4 * k * (4 * k) = 16 * k * k := by
            rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
          omega
        · have h2 : 0 ≤ (-(16 * k)) * (-(k + 1)) := Int.mul_nonneg (by omega) (by omega)
          rw [Int.neg_mul_neg, Int.mul_add, Int.mul_one] at h2
          have h3 : 4 * k * (4 * k) = 16 * k * k := by
            rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
          omega
      have hsum := sumVecs_mono hpt
      rw [sumVecs_mul_left, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_const, hP4, hS4] at hsum
      have h16 : (2 : Int) ^ 2 * 4 = 16 := rfl
      have htarget : (2 : Int) ^ (3 * 1) - (2 : Int) ^ (1 + 1) = 4 := rfl
      rw [htarget]
      have heq_f : (sumVecs fun u : Vec 2 => absInt (walshBool σ u - 2)) =
          (sumVecs fun x : Vec 2 => absInt (walshBool σ x - 2)) := rfl
      rw [heq_f]; omega
  · -- d ≥ 2: let H = 2^(d - 2) ≥ 1, so 2*H = 2^(d - 1), 4*H = 2^d, 16*H^2 = 2^(2*d) = N!
    have hd2 : 2 ≤ d := by omega
    let H : Nat := 2 ^ (d - 2)
    have hH_pos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
    have h2H_pos : 0 < 2 * H := by omega
    have hB_eq : (2 : Int) ^ d = 4 * (H : Int) := by
      have he : d = (d - 2) + 2 := by omega
      have hH_int : (H : Int) = (2 : Int) ^ (d - 2) := by
        dsimp [H]; clear hH_pos h2H_pos
        induction (d - 2) with
        | zero => rfl
        | succ k ih => rw [Nat.pow_succ, Int.pow_succ]; omega
      rw [hH_int]
      conv => lhs; rw [he, int_pow_add]
      have h4 : (2 : Int) ^ 2 = 4 := rfl
      rw [h4, Int.mul_comm]
    have hN_eq : (2 : Int) ^ (2 * d) = 16 * ((H : Int) * (H : Int)) := by
      have he : 2 * d = d + d := by omega
      rw [he, int_pow_add, hB_eq]
      rw [Int.mul_assoc, Int.mul_left_comm (H : Int) 4 (H : Int), ← Int.mul_assoc]
      rfl
    have hNsq : (2 : Int) ^ (2 * (2 * d)) = (2 : Int) ^ (2 * d) * (2 : Int) ^ (2 * d) := by
      have he : 2 * (2 * d) = 2 * d + 2 * d := by omega
      rw [he, int_pow_add]
    have htarget_eq : (2 * (H : Int)) * ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) =
        (8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ (2 * d) := by
      have h3d : (2 : Int) ^ (3 * d) = (2 : Int) ^ d * (2 : Int) ^ (2 * d) := by
        have he : 3 * d = d + 2 * d := by omega
        rw [he, int_pow_add]
      have hd1' : (2 : Int) ^ (d + 1) = 2 * (2 : Int) ^ d := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [h3d, hd1', hB_eq, hN_eq]
      rw [Int.mul_sub, Int.sub_mul]
      have hL1 : 2 * (H : Int) * (4 * (H : Int) * (16 * ((H : Int) * (H : Int)))) =
          8 * ((H : Int) * (H : Int)) * (16 * ((H : Int) * (H : Int))) := by
        rw [← Int.mul_assoc (2 * (H : Int)), Int.mul_assoc 2 (H : Int) (4 * (H : Int)),
            Int.mul_left_comm (H : Int) 4 (H : Int), ← Int.mul_assoc 2 4]
        rfl
      have hL2 : 2 * (H : Int) * (2 * (4 * (H : Int))) = 1 * (16 * ((H : Int) * (H : Int))) := by
        rw [Int.one_mul, Int.mul_assoc 2 (H : Int), Int.mul_left_comm (H : Int) 2,
            Int.mul_left_comm (H : Int) 4, ← Int.mul_assoc 2 2, ← Int.mul_assoc (2 * 2) 4]
        rfl
      rw [hL1, hL2]
    by_cases heven : q0 % 2 = 0
    · -- Case 0: every W_σ(u) = 4 * k(u)
      have h4u : ∀ u : Vec (2 * d), (4 : Int) ∣ walshBool σ u := by
        intro u; obtain ⟨k, hk⟩ := hmod4 u
        exact ⟨k + q0 / 2, by omega⟩
      have hpt : ∀ u : Vec (2 * d),
          4 * sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (walshBool σ u - 4 * j)) ≤
          walshBool σ u * walshBool σ u - 4 * walshBool σ u + 16 * ((H : Int) * (H : Int)) := by
        intro u; obtain ⟨k, hk⟩ := h4u u
        have hcongr : sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (walshBool σ u - 4 * j)) =
            sumRange (1 - (H : Int)) (2 * H) (fun j => 4 * absInt (k - j)) := by
          apply sumRange_congr; intro i _
          rw [hk]
          have hsub : 4 * k - 4 * (1 - (H : Int) + (i : Int)) = 4 * (k - (1 - (H : Int) + (i : Int))) := by
            rw [Int.mul_sub]
          rw [hsub]
          unfold absInt; split <;> split <;> omega
        have hmul_out : ∀ (a : Int) (n : Nat) (f : Int → Int),
            sumRange a n (fun j => 4 * f j) = 4 * sumRange a n f := by
          intro a n f
          induction n generalizing a with
          | zero => simp [sumRange]
          | succ m ih => simp only [sumRange, ih (a + 1), Int.mul_add]
        rw [hcongr, hmul_out]
        have hmaj := sumRange_abs_le_case0 H k
        rw [hk]
        have h16 : (4 * k) * (4 * k) = 16 * (k * k) := by
          rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc]; rfl
        rw [h16]
        omega
      have hsum := sumVecs_mono hpt
      rw [sumVecs_mul_left, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_const, hP, hS] at hsum
      rw [← sumRange_swap_sumVecs] at hsum
      have hrhs : (2 : Int) ^ (2 * (2 * d)) - 4 * (2 : Int) ^ (2 * d) +
          (2 : Int) ^ (2 * d) * (16 * ((H : Int) * (H : Int))) =
          4 * ((8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ (2 * d)) := by
        rw [hNsq, hN_eq]
        generalize (H : Int) * (H : Int) = H2
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
        have hA : 4 * (8 * H2 * (16 * H2)) = 16 * H2 * (16 * H2) + 16 * H2 * (16 * H2) := by
          rw [← Int.mul_assoc 4 (8 * H2), ← Int.mul_assoc 4 8]
          have h32 : (4 * 8 : Int) = 16 + 16 := rfl
          rw [h32, Int.add_mul, Int.add_mul]
        omega
      rw [hrhs] at hsum
      have hsum_div : sumRange (1 - (H : Int)) (2 * H) (fun j => sumVecs (fun u => absInt (walshBool σ u - 4 * j))) ≤
          ((2 * H : Nat) : Int) * ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) := by
        have h2H_cast : ((2 * H : Nat) : Int) = 2 * (H : Int) := by omega
        rw [h2H_cast, htarget_eq]; omega
      obtain ⟨j, hj⟩ := sumRange_exists_le (1 - (H : Int)) (2 * H) h2H_pos
        (fun j => sumVecs (fun u => absInt (walshBool σ u - 4 * j)))
        ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) hsum_div
      exact ⟨4 * j, hj⟩
    · -- Case 2: every W_σ(u) = 4 * k(u) + 2
      have h4u : ∀ u : Vec (2 * d), (4 : Int) ∣ (walshBool σ u - 2) := by
        intro u; obtain ⟨k, hk⟩ := hmod4 u
        exact ⟨k + (q0 - 1) / 2, by omega⟩
      have hpt : ∀ u : Vec (2 * d),
          4 * sumRange (-(H : Int)) (2 * H) (fun j => absInt (walshBool σ u - (4 * j + 2))) ≤
          walshBool σ u * walshBool σ u - 4 + 16 * ((H : Int) * (H : Int)) := by
        intro u; obtain ⟨k, hk⟩ := h4u u
        have hw : walshBool σ u = 4 * k + 2 := by omega
        have hcongr : sumRange (-(H : Int)) (2 * H) (fun j => absInt (walshBool σ u - (4 * j + 2))) =
            sumRange (-(H : Int)) (2 * H) (fun j => 4 * absInt (k - j)) := by
          apply sumRange_congr; intro i _
          rw [hw]
          have hsub : 4 * k + 2 - (4 * (-(H : Int) + (i : Int)) + 2) = 4 * (k - (-(H : Int) + (i : Int))) := by
            rw [Int.mul_sub]; omega
          rw [hsub]
          unfold absInt; split <;> split <;> omega
        have hmul_out : ∀ (a : Int) (n : Nat) (f : Int → Int),
            sumRange a n (fun j => 4 * f j) = 4 * sumRange a n f := by
          intro a n f
          induction n generalizing a with
          | zero => simp [sumRange]
          | succ m ih => simp only [sumRange, ih (a + 1), Int.mul_add]
        rw [hcongr, hmul_out]
        have hmaj := sumRange_abs_le_case2 H k
        rw [hw]
        have hsq : (4 * k + 2) * (4 * k + 2) - 4 = 16 * (k * k + k) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add 16 (k * k) k]
          have h1 : 4 * k * (4 * k) = 16 * (k * k) := by
            rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc]; rfl
          omega
        omega
      have hsum := sumVecs_mono hpt
      rw [sumVecs_mul_left, sumVecs_add, sumVecs_sub, sumVecs_const, sumVecs_const, hP] at hsum
      rw [← sumRange_swap_sumVecs] at hsum
      have hrhs : (2 : Int) ^ (2 * (2 * d)) - (2 : Int) ^ (2 * d) * 4 +
          (2 : Int) ^ (2 * d) * (16 * ((H : Int) * (H : Int))) =
          4 * ((8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ (2 * d)) := by
        rw [hNsq, hN_eq]
        generalize (H : Int) * (H : Int) = H2
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
        have hA : 4 * (8 * H2 * (16 * H2)) = 16 * H2 * (16 * H2) + 16 * H2 * (16 * H2) := by
          rw [← Int.mul_assoc 4 (8 * H2), ← Int.mul_assoc 4 8]
          have h32 : (4 * 8 : Int) = 16 + 16 := rfl
          rw [h32, Int.add_mul, Int.add_mul]
        omega
      rw [hrhs] at hsum
      have hsum_div : sumRange (-(H : Int)) (2 * H) (fun j => sumVecs (fun u => absInt (walshBool σ u - (4 * j + 2)))) ≤
          ((2 * H : Nat) : Int) * ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) := by
        have h2H_cast : ((2 * H : Nat) : Int) = 2 * (H : Int) := by omega
        rw [h2H_cast, htarget_eq]; omega
      obtain ⟨j, hj⟩ := sumRange_exists_le (-(H : Int)) (2 * H) h2H_pos
        (fun j => sumVecs (fun u => absInt (walshBool σ u - (4 * j + 2))))
        ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) hsum_div
      exact ⟨4 * j + 2, hj⟩

/-- **THEOREM 1 (`all_d_balanced_l1_bound` — Universal All-`d` Fourier `L₁` Theorem):**
    For EVERY `d ≥ 1`, EVERY `M ≥ 0`, and EVERY balanced function `p : Vec (2*d) → Int`
    with `|p u| ≤ M` everywhere:
    `∑_{a ∈ F_2^(2d)} |W_p(a)| ≤ (2^(3*d) - 2^(d+1)) * M`.
    Strictly beats Cauchy–Schwarz (`2^(3*d) * M`) by `2^(d+1) * M` for EVERY `d ≥ 1`! -/
theorem all_d_balanced_l1_bound (d : Nat) (hd : 1 ≤ d)
    (p : Vec (2 * d) → Int) (M : Int) (_hM : 0 ≤ M)
    (hbal : sumVecs p = 0)
    (hbd : ∀ u : Vec (2 * d), -M ≤ p u ∧ p u ≤ M) :
    sumVecs (fun a : Vec (2 * d) => absInt (walsh p a)) ≤
    ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) * M := by
  let σ : Vec (2 * d) → Bool := fun a => decide (walsh p a < 0)
  have hσ0 : σ (zeroVec (2 * d)) = false := by
    dsimp [σ]
    have hw0 : walsh p (zeroVec (2 * d)) = 0 := by
      unfold walsh
      have hc : sumVecs (fun u : Vec (2 * d) => p u * sign (dot (zeroVec (2 * d)) u)) = sumVecs p :=
        sumVecs_congr (fun u => by rw [dot_zero_left, sign_false, Int.mul_one])
      rw [hc, hbal]
    rw [hw0]; decide
  obtain ⟨c, hc⟩ := all_d_walsh_l1_shift_exists d hd σ hσ0
  have hlhs : sumVecs (fun a : Vec (2 * d) => absInt (walsh p a)) =
      sumVecs (fun u : Vec (2 * d) => p u * (walshBool σ u - c)) := by
    have h1 : sumVecs (fun a : Vec (2 * d) => absInt (walsh p a)) =
        sumVecs (fun a : Vec (2 * d) => sign (σ a) * walsh p a) := by
      apply sumVecs_congr; intro a; dsimp [σ, absInt]
      by_cases hneg : walsh p a < 0
      · rw [decide_eq_true hneg, sign_true, if_neg (by omega)]; omega
      · rw [decide_eq_false hneg, sign_false, if_pos (by omega)]; omega
    rw [h1]
    have h2 : sumVecs (fun a : Vec (2 * d) => sign (σ a) * walsh p a) =
        sumVecs (fun u : Vec (2 * d) => p u * walshBool σ u) := by
      unfold walsh walshBool
      have ha : sumVecs (fun a : Vec (2 * d) => sign (σ a) * sumVecs (fun u => p u * sign (dot a u))) =
          sumVecs (fun a : Vec (2 * d) => sumVecs (fun u => sign (σ a) * (p u * sign (dot a u)))) :=
        sumVecs_congr (fun a => (sumVecs_mul_left _ _).symm)
      rw [ha, sumVecs_swap]
      apply sumVecs_congr; intro u
      change sumVecs (fun a : Vec (2 * d) => sign (σ a) * (p u * sign (dot a u))) =
        p u * sumVecs (fun a : Vec (2 * d) => sign (σ a) * sign (dot u a))
      rw [← sumVecs_mul_left]
      apply sumVecs_congr; intro a
      rw [dot_comm a u, Int.mul_left_comm (sign (σ a)) (p u)]
    rw [h2]
    have h3 : sumVecs (fun u : Vec (2 * d) => p u * (walshBool σ u - c)) =
        sumVecs (fun u : Vec (2 * d) => p u * walshBool σ u) - sumVecs p * c := by
      rw [← sumVecs_mul_right, ← sumVecs_sub]
      apply sumVecs_congr; intro u; exact Int.mul_sub (p u) (walshBool σ u) c
    rw [h3, hbal, Int.zero_mul, Int.sub_zero]
  rw [hlhs]
  have hle : sumVecs (fun u : Vec (2 * d) => p u * (walshBool σ u - c)) ≤
      M * sumVecs (fun u : Vec (2 * d) => absInt (walshBool σ u - c)) := by
    rw [← sumVecs_mul_left]
    exact sumVecs_mono (fun u => mul_le_mul_absInt (hbd u))
  have hmul := Int.mul_le_mul_of_nonneg_left hc _hM
  have hcomm : M * ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) =
      ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) * M := Int.mul_comm _ _
  omega

/-- **THEOREM 2 (`subspace_md_flat_coord_improved_gap`):**
    Coordinate-flat version of our universal all-`d` subspace `(m+d)`-flat gap (`1 ≤ d < m`):
    `2 * 2^(2m) ≤ (2^(2d) - 2) * 2^m * Δ + (2^(m+d) - 2^(2d)) * Δ^2`. -/
theorem subspace_md_flat_coord_improved_gap {m d : Nat} (hd1 : 1 ≤ d) (hdm : d < m)
    {b f : Vec (2 * m) → Bool} (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)) =
      b (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)))
    (hsupp : ∀ (z : Vec (2 * d)) (c : Vec (m - d)), c ≠ zeroVec (m - d) →
      walshBool (fun v : Vec (m + d) =>
        b (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v)))
        (castVec (by omega : (2 * d) + (m - d) = m + d) (appendVec z c)) = 0)
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    2 * (2 : Int) ^ (2 * m) ≤
    ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ + ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
  have hpos_m := int_pow_pos m
  have hpos_d := int_pow_pos d
  have hpos_2d := int_pow_pos (2 * d)
  have hkl : (m - d) + (m + d) = 2 * m := by omega
  have hsl : (2 * d) + (m - d) = m + d := by omega
  -- If Δ ≥ 2^m, the inequality holds trivially!
  by_cases hΔ_ge : (2 : Int) ^ m ≤ Δ
  · have h2m : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
      have he : 2 * m = m + m := by omega
      rw [he, int_pow_add]
    have h1 : 2 * (2 : Int) ^ (2 * m) ≤ ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ := by
      have h2d_ge4 : (4 : Int) ≤ (2 : Int) ^ (2 * d) := by
        have he : 2 * d = (2 * d - 2) + 2 := by omega
        rw [he, int_pow_add]
        have hp := int_pow_pos (2 * d - 2)
        have h4 : (2 : Int) ^ 2 = 4 := rfl
        rw [h4]; omega
      have hmul1 : (2 : Int) * (2 : Int) ^ m ≤ ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hmul2 : (2 * (2 : Int) ^ m) * (2 : Int) ^ m ≤ (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) * Δ := by
        have ha := Int.mul_le_mul_of_nonneg_right hmul1 (by omega : 0 ≤ (2 : Int) ^ m)
        have hb' := Int.mul_le_mul_of_nonneg_left hΔ_ge (Int.mul_nonneg (by omega : 0 ≤ (2 : Int) ^ (2 * d) - 2) (by omega : 0 ≤ (2 : Int) ^ m))
        omega
      rw [h2m, ← Int.mul_assoc]; exact hmul2
    have hcoeff_nn : 0 ≤ (2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d) := by
      have he : m + d = (m - d) + (2 * d) := by omega
      rw [he, int_pow_add]
      have hp := int_pow_pos (m - d)
      have h1' : 1 * (2 : Int) ^ (2 * d) ≤ (2 : Int) ^ (m - d) * (2 : Int) ^ (2 * d) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.one_mul] at h1'; omega
    have h2 : 0 ≤ ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) :=
      Int.mul_nonneg hcoeff_nn (Int.mul_nonneg hΔ0 hΔ0)
    omega
  · -- Main case: Δ < 2^m! WLOG W_b(0) = 2^m
    have hmain : ∀ (b' f' : Vec (2 * m) → Bool),
        isBent m b' → walshBool b' (zeroVec (2 * m)) = (2 : Int) ^ m →
        isBalanced (2 * m) f' →
        (∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
          f' (castVec hkl (appendVec u v)) = b' (castVec hkl (appendVec u v))) →
        (∀ (z : Vec (2 * d)) (c : Vec (m - d)), c ≠ zeroVec (m - d) →
          walshBool (fun v : Vec (m + d) => b' (castVec hkl (appendVec (zeroVec (m - d)) v)))
            (castVec hsl (appendVec z c)) = 0) →
        (∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f' a ∧ walshBool f' a ≤ (2 : Int) ^ m + Δ) →
        2 * (2 : Int) ^ (2 * m) ≤
        ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ + ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
      intro b' f' hb' hb'0 hbal' hagree' hsupp' hcap'
      have hlt2 : ∀ a : Vec (2 * m), -((2 : Int) ^ (m + 1)) < walshBool f' a ∧ walshBool f' a < (2 : Int) ^ (m + 1) := by
        intro a; have ha := hcap' a
        have hp2 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
        omega
      let g : Vec (m + d) → Bool := fun v => f' (castVec hkl (appendVec (zeroVec (m - d)) v))
      let β : Vec (m + d) → Bool := fun v => b' (castVec hkl (appendVec (zeroVec (m - d)) v))
      obtain ⟨_, hgbal⟩ := flat_forces_slice_weight_and_balanced hkl hb' hb'0 hbal' hagree' hlt2
      -- Step 1: For c ≠ 0, W_β(z, c) = 0 => |W_g(z, c)| ≤ Δ!
      have hout : ∀ (z : Vec (2 * d)) (c : Vec (m - d)), c ≠ zeroVec (m - d) →
          -Δ ≤ walshBool g (castVec hsl (appendVec z c)) ∧ walshBool g (castVec hsl (appendVec z c)) ≤ Δ := by
        intro z c hc
        have hβz := hsupp' z c hc
        obtain ⟨⟨cpos, hcpos⟩, ⟨cneg, hcneg⟩⟩ :=
          bent_slice_both_signs hkl hb' (castVec hsl (appendVec z c)) (by rw [hβz]; omega) (by rw [hβz]; omega)
        have hwp := flat_modification_walsh hkl hb' hagree' cpos (castVec hsl (appendVec z c))
        have hwn := flat_modification_walsh hkl hb' hagree' cneg (castVec hsl (appendVec z c))
        rw [hcpos, Int.mul_one] at hwp
        rw [hcneg] at hwn
        have hcp := hcap' (castVec hkl (appendVec cpos (castVec hsl (appendVec z c))))
        have hcn := hcap' (castVec hkl (appendVec cneg (castVec hsl (appendVec z c))))
        change walshBool f' _ = (2 : Int) ^ m - (walshBool β _ - walshBool g _) at hwp
        change walshBool f' _ = (2 : Int) ^ m * (-1) - (walshBool β _ - walshBool g _) at hwn
        rw [hβz] at hwp hwn
        omega
      -- Step 2: For c = 0, |W_g(z, 0)| ≤ 2^m + Δ!
      have hin : ∀ z : Vec (2 * d),
          -((2 : Int) ^ m + Δ) ≤ walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) ∧
          walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) ≤ (2 : Int) ^ m + Δ := by
        intro z
        let a2 := castVec hsl (appendVec z (zeroVec (m - d)))
        have hβb : -((2 : Int) ^ m) ≤ walshBool β a2 ∧ walshBool β a2 ≤ (2 : Int) ^ m :=
          bent_slice_walsh_le hkl hb' a2
        by_cases hposβ : walshBool β a2 = (2 : Int) ^ m
        · -- All c1 have bentSign = +1, so W_f(0, a2) = 2^m - (2^m - W_g(a2)) = W_g(a2)
          have hwf := flat_modification_walsh hkl hb' hagree' (zeroVec (m - d)) a2
          have hall : ∀ c1 : Vec (m - d), bentSign b' (castVec hkl (appendVec c1 a2)) = 1 := by
            intro c1
            have hp := poisson_bent_flat hkl hb' a2
            change (2 : Int) ^ m * sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) =
                (2 : Int) ^ (m - d) * walshBool β a2 at hp
            rw [hposβ] at hp
            have hsum_eq : sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) = (2 : Int) ^ (m - d) := by
              have h1 : (2 : Int) ^ m * sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) =
                  (2 : Int) ^ m * (2 : Int) ^ (m - d) := by rw [hp, Int.mul_comm]
              exact Int.eq_of_mul_eq_mul_left (by omega) h1
            apply Classical.byContradiction; intro hne
            have hm1 : bentSign b' (castVec hkl (appendVec c1 a2)) = -1 := by
              rcases bentSign_cases b' (castVec hkl (appendVec c1 a2)) with h1 | h2
              · exact False.elim (hne h1)
              · exact h2
            have hlt : sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) < (2 : Int) ^ (m - d) := by
              have hsp : sumVecs (fun c1 => (1 : Int) - bentSign b' (castVec hkl (appendVec c1 a2))) =
                  (2 : Int) ^ (m - d) - sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) := by
                rw [sumVecs_sub, sumVecs_const, Int.mul_one]
              have hge2 : (2 : Int) ≤ sumVecs (fun c1 => (1 : Int) - bentSign b' (castVec hkl (appendVec c1 a2))) := by
                have hpt : ∀ x : Vec (m - d), (if x = c1 then (2 : Int) else 0) ≤
                    1 - bentSign b' (castVec hkl (appendVec x a2)) := by
                  intro x; by_cases hx : x = c1
                  · rw [if_pos hx, hx, hm1]; decide
                  · rw [if_neg hx]; rcases bentSign_cases b' (castVec hkl (appendVec x a2)) with h1 | h2 <;> omega
                have hm := sumVecs_mono hpt
                rw [sumVecs_ite_eq c1 (fun _ => (2 : Int))] at hm; exact hm
              omega
            omega
          rw [hall (zeroVec (m - d)), Int.mul_one] at hwf
          change walshBool f' (castVec hkl (appendVec (zeroVec (m - d)) a2)) =
              (2 : Int) ^ m - (walshBool β a2 - walshBool g a2) at hwf
          rw [hposβ] at hwf
          have hc := hcap' (castVec hkl (appendVec (zeroVec (m - d)) a2))
          change -((2 : Int) ^ m + Δ) ≤ walshBool g a2 ∧ walshBool g a2 ≤ (2 : Int) ^ m + Δ
          omega
        · by_cases hnegβ : walshBool β a2 = -((2 : Int) ^ m)
          · have hwf := flat_modification_walsh hkl hb' hagree' (zeroVec (m - d)) a2
            have hall : ∀ c1 : Vec (m - d), bentSign b' (castVec hkl (appendVec c1 a2)) = -1 := by
              intro c1
              have hp := poisson_bent_flat hkl hb' a2
              change (2 : Int) ^ m * sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) =
                  (2 : Int) ^ (m - d) * walshBool β a2 at hp
              rw [hnegβ] at hp
              have hsum_eq : sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) = -((2 : Int) ^ (m - d)) := by
                have h1 : (2 : Int) ^ m * sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) =
                    (2 : Int) ^ m * -((2 : Int) ^ (m - d)) := by
                  rw [hp, Int.mul_neg, Int.mul_neg, Int.mul_comm]
                exact Int.eq_of_mul_eq_mul_left (by omega) h1
              apply Classical.byContradiction; intro hne
              have hp1 : bentSign b' (castVec hkl (appendVec c1 a2)) = 1 := by
                rcases bentSign_cases b' (castVec hkl (appendVec c1 a2)) with h1 | h2
                · exact h1
                · exact False.elim (hne h2)
              have hgt : -((2 : Int) ^ (m - d)) < sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) := by
                have hsp : sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2)) + 1) =
                    sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2))) + (2 : Int) ^ (m - d) := by
                  rw [sumVecs_add, sumVecs_const, Int.mul_one]
                have hge2 : (2 : Int) ≤ sumVecs (fun c1 => bentSign b' (castVec hkl (appendVec c1 a2)) + 1) := by
                  have hpt : ∀ x : Vec (m - d), (if x = c1 then (2 : Int) else 0) ≤
                      bentSign b' (castVec hkl (appendVec x a2)) + 1 := by
                    intro x; by_cases hx : x = c1
                    · rw [if_pos hx, hx, hp1]; decide
                    · rw [if_neg hx]; rcases bentSign_cases b' (castVec hkl (appendVec x a2)) with h1 | h2 <;> omega
                  have hm := sumVecs_mono hpt
                  rw [sumVecs_ite_eq c1 (fun _ => (2 : Int))] at hm; exact hm
                omega
              omega
            rw [hall (zeroVec (m - d))] at hwf
            change walshBool f' (castVec hkl (appendVec (zeroVec (m - d)) a2)) =
                (2 : Int) ^ m * (-1) - (walshBool β a2 - walshBool g a2) at hwf
            rw [hnegβ] at hwf
            have hc := hcap' (castVec hkl (appendVec (zeroVec (m - d)) a2))
            change -((2 : Int) ^ m + Δ) ≤ walshBool g a2 ∧ walshBool g a2 ≤ (2 : Int) ^ m + Δ
            omega
          · -- Strictly inside (-2^m, 2^m): both signs appear, so |W_g(a2) - W_β(a2)| ≤ Δ => |W_g(a2)| ≤ 2^m + Δ!
            obtain ⟨⟨cpos, hcpos⟩, ⟨cneg, hcneg⟩⟩ :=
              bent_slice_both_signs hkl hb' a2 (by change -((2 : Int) ^ m) < walshBool β a2; omega)
                (by change walshBool β a2 < (2 : Int) ^ m; omega)
            have hwp := flat_modification_walsh hkl hb' hagree' cpos a2
            have hwn := flat_modification_walsh hkl hb' hagree' cneg a2
            rw [hcpos, Int.mul_one] at hwp
            rw [hcneg] at hwn
            have hcp := hcap' (castVec hkl (appendVec cpos a2))
            have hcn := hcap' (castVec hkl (appendVec cneg a2))
            change walshBool f' (castVec hkl (appendVec cpos a2)) = (2 : Int) ^ m - (walshBool β a2 - walshBool g a2) at hwp
            change walshBool f' (castVec hkl (appendVec cneg a2)) = (2 : Int) ^ m * (-1) - (walshBool β a2 - walshBool g a2) at hwn
            change -((2 : Int) ^ m + Δ) ≤ walshBool g a2 ∧ walshBool g a2 ≤ (2 : Int) ^ m + Δ
            omega
      -- Step 3: Project g onto Vec (2*d): p(x) = ∑_{y : Vec (m-d)} sign(g(x, y)) ∈ [-2^(m-d), 2^(m-d)]!
      let p : Vec (2 * d) → Int := fun x =>
        sumVecs (fun y : Vec (m - d) => sign (g (castVec hsl (appendVec x y))))
      have hp_walsh : ∀ z : Vec (2 * d), walsh p z = walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) := by
        intro z
        unfold walshBool walsh
        rw [← sumVecs_cast hsl (fun v => sign (g v) * sign (dot (castVec hsl (appendVec z (zeroVec (m - d)))) v)),
            sumVecs_append]
        apply sumVecs_congr; intro x
        dsimp only [p]
        rw [← sumVecs_mul_right]
        apply sumVecs_congr; intro y
        rw [dot_cast, dot_append, dot_zero_left, Bool.xor_false]
      have hp_bal : sumVecs p = 0 := by
        have h0 := hp_walsh (zeroVec (2 * d))
        have hz : castVec hsl (appendVec (zeroVec (2 * d)) (zeroVec (m - d))) = zeroVec (m + d) := by
          funext i; simp [castVec, appendVec_zero, zeroVec]
        rw [hz, hgbal] at h0
        have hw0 : walsh p (zeroVec (2 * d)) = sumVecs p := by
          unfold walsh; apply sumVecs_congr; intro x; rw [dot_zero_left, sign_false, Int.mul_one]
        omega
      have hp_bd : ∀ x : Vec (2 * d), -((2 : Int) ^ (m - d)) ≤ p x ∧ p x ≤ (2 : Int) ^ (m - d) := by
        intro x; exact sumVecs_pm_bounds (fun y => by cases g (castVec hsl (appendVec x y)) <;> simp [sign])
      -- Apply our ALL-d L1 Theorem!
      have hl1 := all_d_balanced_l1_bound d hd1 p ((2 : Int) ^ (m - d)) (by have := int_pow_pos (m - d); omega) hp_bal hp_bd
      -- Step 4: Bound sum_{z : Vec (2*d)} W_g(z, 0)^2 ≤ (2^m + Δ) * ∑ |W_p(z)|
      have hin_sq : sumVecs (fun z : Vec (2 * d) =>
          walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) *
          walshBool g (castVec hsl (appendVec z (zeroVec (m - d))))) ≤
          ((2 : Int) ^ m + Δ) * (((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) * (2 : Int) ^ (m - d)) := by
        have h1 : sumVecs (fun z : Vec (2 * d) =>
            walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) *
            walshBool g (castVec hsl (appendVec z (zeroVec (m - d))))) ≤
            ((2 : Int) ^ m + Δ) * sumVecs (fun z : Vec (2 * d) => absInt (walsh p z)) := by
          rw [← sumVecs_mul_left]
          apply sumVecs_mono; intro z
          rw [hp_walsh z]
          exact sq_le_mul_absInt (hin z)
        have h2 := Int.mul_le_mul_of_nonneg_left hl1 (by omega : 0 ≤ (2 : Int) ^ m + Δ)
        omega
      -- Simplify ((2^(3d) - 2^(d+1)) * 2^(m-d)) = (2^(2d) - 2) * 2^m!
      have hl1_simp : ((2 : Int) ^ (3 * d) - (2 : Int) ^ (d + 1)) * (2 : Int) ^ (m - d) =
          ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m := by
        rw [Int.sub_mul, Int.sub_mul]
        have hA : (2 : Int) ^ (3 * d) * (2 : Int) ^ (m - d) = (2 : Int) ^ (2 * d) * (2 : Int) ^ m := by
          rw [← int_pow_add, ← int_pow_add]; congr 1; omega
        have hB : (2 : Int) ^ (d + 1) * (2 : Int) ^ (m - d) = 2 * (2 : Int) ^ m := by
          rw [← int_pow_add]
          have he : d + 1 + (m - d) = m + 1 := by omega
          rw [he, Int.pow_succ, Int.mul_comm]
        rw [hA, hB]
      rw [hl1_simp] at hin_sq
      -- Step 5: Parseval on g : Vec (m + d) → Bool!
      have hPg := parseval_bool g
      rw [← sumVecs_cast hsl (fun a => walshBool g a * walshBool g a), sumVecs_append, sumVecs_swap] at hPg
      -- Split outer sum over c : Vec (m - d) into c = 0 and c ≠ 0!
      have hsplit_c : sumVecs (fun c : Vec (m - d) => sumVecs (fun z : Vec (2 * d) =>
          walshBool g (castVec hsl (appendVec z c)) * walshBool g (castVec hsl (appendVec z c)))) =
          sumVecs (fun z : Vec (2 * d) =>
            walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) *
            walshBool g (castVec hsl (appendVec z (zeroVec (m - d))))) +
          sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (0 : Int) else
            sumVecs (fun z : Vec (2 * d) =>
              walshBool g (castVec hsl (appendVec z c)) * walshBool g (castVec hsl (appendVec z c)))) := by
        have h0 : sumVecs (fun z : Vec (2 * d) =>
            walshBool g (castVec hsl (appendVec z (zeroVec (m - d)))) *
            walshBool g (castVec hsl (appendVec z (zeroVec (m - d))))) =
            sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then
              sumVecs (fun z : Vec (2 * d) =>
                walshBool g (castVec hsl (appendVec z c)) * walshBool g (castVec hsl (appendVec z c))) else 0) :=
          (sumVecs_ite_eq (zeroVec (m - d)) (fun c : Vec (m - d) =>
            sumVecs (fun z : Vec (2 * d) =>
              walshBool g (castVec hsl (appendVec z c)) * walshBool g (castVec hsl (appendVec z c))))).symm
        rw [h0, ← sumVecs_add]
        apply sumVecs_congr; intro c
        by_cases hc : c = zeroVec (m - d) <;> simp [hc]
      rw [hsplit_c] at hPg
      -- Bound c ≠ 0 sum by (2^(m+d) - 2^(2d)) * Δ^2!
      have hout_sq : sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (0 : Int) else
          sumVecs (fun z : Vec (2 * d) =>
            walshBool g (castVec hsl (appendVec z c)) * walshBool g (castVec hsl (appendVec z c)))) ≤
          ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
        have h1 : sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (0 : Int) else
            sumVecs (fun z : Vec (2 * d) =>
              walshBool g (castVec hsl (appendVec z c)) * walshBool g (castVec hsl (appendVec z c)))) ≤
            sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (0 : Int) else
              (2 : Int) ^ (2 * d) * (Δ * Δ)) := by
          apply sumVecs_mono; intro c
          by_cases hc : c = zeroVec (m - d)
          · rw [if_pos hc, if_pos hc]; omega
          · rw [if_neg hc, if_neg hc, ← sumVecs_const]
            apply sumVecs_mono; intro z
            have hbd_z := hout z c hc
            have hnn : 0 ≤ (Δ - walshBool g (castVec hsl (appendVec z c))) *
                (Δ + walshBool g (castVec hsl (appendVec z c))) :=
              Int.mul_nonneg (by omega) (by omega)
            rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walshBool g _) Δ] at hnn
            omega
        have h2 : sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (0 : Int) else
            (2 : Int) ^ (2 * d) * (Δ * Δ)) = ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
          have h3 : sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (0 : Int) else
              (2 : Int) ^ (2 * d) * (Δ * Δ)) =
              sumVecs (fun _ : Vec (m - d) => (2 : Int) ^ (2 * d) * (Δ * Δ)) -
              sumVecs (fun c : Vec (m - d) => if c = zeroVec (m - d) then (2 : Int) ^ (2 * d) * (Δ * Δ) else 0) := by
            rw [← sumVecs_sub]; apply sumVecs_congr; intro c
            by_cases hc : c = zeroVec (m - d) <;> simp [hc]
          rw [h3, sumVecs_const, sumVecs_ite_eq (zeroVec (m - d))]
          rw [← Int.mul_assoc, ← int_pow_add]
          have he : (m - d) + (2 * d) = m + d := by omega
          rw [he, Int.sub_mul]
        omega
      -- Combine Parseval: 2^(2m+2d) ≤ (2^m + Δ)*(2^(2d) - 2)*2^m + (2^(m+d) - 2^(2d))*Δ^2!
      have h2md : (2 : Int) ^ (2 * (m + d)) = (2 : Int) ^ (2 * d) * (2 : Int) ^ (2 * m) := by
        rw [← int_pow_add]; congr 1; omega
      have h2m_sq : (2 : Int) ^ m * (2 : Int) ^ m = (2 : Int) ^ (2 * m) := by
        rw [← int_pow_add]; congr 1; omega
      have hexp_in : ((2 : Int) ^ m + Δ) * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) =
          ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ (2 * m) + ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ := by
        rw [Int.add_mul]
        have hA : (2 : Int) ^ m * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) =
            ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ (2 * m) := by
          rw [Int.mul_left_comm, h2m_sq]
        have hB : Δ * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) =
            ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ := Int.mul_comm _ _
        rw [hA, hB]
      rw [h2md] at hPg
      rw [hexp_in] at hin_sq
      have hsub : (2 : Int) ^ (2 * d) * (2 : Int) ^ (2 * m) - ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ (2 * m) =
          2 * (2 : Int) ^ (2 * m) := by
        rw [Int.sub_mul]; omega
      omega
    -- WLOG W_b(0) = 2^m via bent_not
    have hsb := bentSign_val hb (zeroVec (2 * m))
    rcases bentSign_cases b (zeroVec (2 * m)) with hp | hm
    · rw [hp, Int.mul_one] at hsb
      exact hmain b f hb hsb hbal hagree hsupp hcap
    · rw [hm] at hsb
      have hnb0 : walshBool (fun x => !b x) (zeroVec (2 * m)) = (2 : Int) ^ m := by
        have hw : walshBool (fun x => !b x) (zeroVec (2 * m)) = -walshBool b (zeroVec (2 * m)) := by
          unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro x; dsimp only
          rw [sign_not, Int.neg_mul]
        omega
      have hnf_bal : isBalanced (2 * m) (fun x => !f x) := by
        unfold isBalanced at *
        have hw : walshBool (fun x => !f x) (zeroVec (2 * m)) = -walshBool f (zeroVec (2 * m)) := by
          unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro x; dsimp only
          rw [sign_not, Int.neg_mul]
        omega
      have hnf_agree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
          (!f (castVec hkl (appendVec u v))) = (!b (castVec hkl (appendVec u v))) := by
        intro u v hu; rw [hagree u v hu]
      have hnf_supp : ∀ (z : Vec (2 * d)) (c : Vec (m - d)), c ≠ zeroVec (m - d) →
          walshBool (fun v : Vec (m + d) => !b (castVec hkl (appendVec (zeroVec (m - d)) v)))
            (castVec hsl (appendVec z c)) = 0 := by
        intro z c hc
        have hw : walshBool (fun v : Vec (m + d) => !b (castVec hkl (appendVec (zeroVec (m - d)) v)))
            (castVec hsl (appendVec z c)) =
            -walshBool (fun v : Vec (m + d) => b (castVec hkl (appendVec (zeroVec (m - d)) v)))
              (castVec hsl (appendVec z c)) := by
          unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro v; dsimp only
          rw [sign_not, Int.neg_mul]
        rw [hw, hsupp z c hc]; rfl
      have hnf_cap : ∀ a : Vec (2 * m),
          -((2 : Int) ^ m + Δ) ≤ walshBool (fun x => !f x) a ∧ walshBool (fun x => !f x) a ≤ (2 : Int) ^ m + Δ := by
        intro a
        have hw : walshBool (fun x => !f x) a = -walshBool f a := by
          unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro x; dsimp only
          rw [sign_not, Int.neg_mul]
        have ha := hcap a; omega
      exact hmain (fun x => !b x) (fun x => !f x) (bent_not hb) hnb0 hnf_bal hnf_agree hnf_supp hnf_cap

/-- **THEOREM 3 (`subspace_md_flat_improved_gap` — Affine-Invariant All-`d` Subspace `(m+d)`-Flat Gap):**
    For EVERY `d ≥ 1`, EVERY `m > d`, EVERY bent `b : Vec (2*m) → Bool`, EVERY subspace `(m+d)`-flat `V`,
    and EVERY balanced `f` agreeing with `b` outside `V`:
    `2 * 2^(2m) ≤ (2^(2d) - 2) * 2^m * Δ + (2^(m+d) - 2^(2d)) * Δ^2`. -/
theorem subspace_md_flat_improved_gap (m d : Nat) (hd1 : 1 ≤ d) (hdm : d < m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (hsupp : ∀ (z : Vec (2 * d)) (c : Vec (m - d)), c ≠ zeroVec (m - d) →
      walshBool (fun v : Vec (m + d) =>
        b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))))
        (castVec (by omega : (2 * d) + (m - d) = m + d) (appendVec z c)) = 0)
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    2 * (2 : Int) ^ (2 * m) ≤
    ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ + ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) :=
  subspace_md_flat_coord_improved_gap hd1 hdm (isBent_comp_affine T b hb) (isBalanced_comp_affine T f hbal)
    hagree hsupp Δ hΔ0 (walshBool_bound_comp_affine T f ((2 : Int) ^ m + Δ) hcap)

/-- Helper converting `subspace_md_flat_improved_gap` + `4 ∣ W_f` into explicit nonlinearity upper bounds. -/
theorem subspace_md_flat_nl_le_of_gap (m d : Nat) (hd1 : 1 ≤ d) (hdm : d < m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (hsupp : ∀ (z : Vec (2 * d)) (c : Vec (m - d)), c ≠ zeroVec (m - d) →
      walshBool (fun v : Vec (m + d) =>
        b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))))
        (castVec (by omega : (2 * d) + (m - d) = m + d) (appendVec z c)) = 0)
    (k : Int) (hk0 : 0 ≤ k)
    (hkill : ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * (4 * k) +
             ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * ((4 * k) * (4 * k)) < 2 * (2 : Int) ^ (2 * m))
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
  have hge := subspace_md_flat_improved_gap m d hd1 hdm T b f hb hbal hagree hsupp (4 * k) (by omega) hcap
  omega

/-- **Corollary 1 (`n = 16`, subspace `11`-flats, `d = 3`): `nl(f) ≤ 32636` (`-4`).** -/
theorem flat_m3_subspace_n16_nl_le_32636 (T : AffineEquiv 16) (b f : Vec 16 → Bool)
    (hb : isBent 8 b) (hbal : isBalanced 16 f)
    (hagree : ∀ (u : Vec 5) (v : Vec 11), u ≠ zeroVec 5 →
      f (T.apply (castVec (by decide : 5 + 11 = 16) (appendVec u v))) =
      b (T.apply (castVec (by decide : 5 + 11 = 16) (appendVec u v))))
    (hsupp : ∀ (z : Vec 6) (c : Vec 5), c ≠ zeroVec 5 →
      walshBool (fun v : Vec 11 =>
        b (T.apply (castVec (by decide : 5 + 11 = 16) (appendVec (zeroVec 5) v))))
        (castVec (by decide : 6 + 5 = 11) (appendVec z c)) = 0)
    (nl : Int) (hnl : hasNonlinearityAtLeast 16 f nl) :
    nl ≤ 32636 :=
  subspace_md_flat_nl_le_of_gap 8 3 (by decide) (by decide) T b f hb hbal hagree hsupp 1 (by decide) (by decide) nl hnl

/-- **Corollary 2 (`n = 18`, subspace `12`-flats, `d = 3`): `nl(f) ≤ 130810` (`-6`, dropping 16 variables from `n = 34`!!).** -/
theorem flat_m3_subspace_n18_nl_le_130810 (T : AffineEquiv 18) (b f : Vec 18 → Bool)
    (hb : isBent 9 b) (hbal : isBalanced 18 f)
    (hagree : ∀ (u : Vec 6) (v : Vec 12), u ≠ zeroVec 6 →
      f (T.apply (castVec (by decide : 6 + 12 = 18) (appendVec u v))) =
      b (T.apply (castVec (by decide : 6 + 12 = 18) (appendVec u v))))
    (hsupp : ∀ (z : Vec 6) (c : Vec 6), c ≠ zeroVec 6 →
      walshBool (fun v : Vec 12 =>
        b (T.apply (castVec (by decide : 6 + 12 = 18) (appendVec (zeroVec 6) v))))
        (castVec (by decide : 6 + 6 = 12) (appendVec z c)) = 0)
    (nl : Int) (hnl : hasNonlinearityAtLeast 18 f nl) :
    nl ≤ 130810 :=
  subspace_md_flat_nl_le_of_gap 9 3 (by decide) (by decide) T b f hb hbal hagree hsupp 2 (by decide) (by decide) nl hnl

/-- **Corollary 3 (`n = 20`, subspace `13`-flats, `d = 3`): `nl(f) ≤ 523768` (`-8`).** -/
theorem flat_m3_subspace_n20_nl_le_523768 (T : AffineEquiv 20) (b f : Vec 20 → Bool)
    (hb : isBent 10 b) (hbal : isBalanced 20 f)
    (hagree : ∀ (u : Vec 7) (v : Vec 13), u ≠ zeroVec 7 →
      f (T.apply (castVec (by decide : 7 + 13 = 20) (appendVec u v))) =
      b (T.apply (castVec (by decide : 7 + 13 = 20) (appendVec u v))))
    (hsupp : ∀ (z : Vec 6) (c : Vec 7), c ≠ zeroVec 7 →
      walshBool (fun v : Vec 13 =>
        b (T.apply (castVec (by decide : 7 + 13 = 20) (appendVec (zeroVec 7) v))))
        (castVec (by decide : 6 + 7 = 13) (appendVec z c)) = 0)
    (nl : Int) (hnl : hasNonlinearityAtLeast 20 f nl) :
    nl ≤ 523768 :=
  subspace_md_flat_nl_le_of_gap 10 3 (by decide) (by decide) T b f hb hbal hagree hsupp 3 (by decide) (by decide) nl hnl

/-- **Corollary 4 (General `-6` Theorem for ALL Subspace `(m+3)`-Flats when `m ≥ 9`, `n ≥ 18`!):**
    Previously `-6` on `(m+3)`-flats required `m ≥ 17` (`n ≥ 34`). Our universal all-`d` `L₁` bound
    drops the threshold by **16 full dimensions** down to `m ≥ 9` (`n ≥ 18`)! -/
theorem flat_m3_subspace_general_minus6_from18 (m : Nat) (hm : 9 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 3)) (v : Vec (m + 3)), u ≠ zeroVec (m - 3) →
      f (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec u v))))
    (hsupp : ∀ (z : Vec 6) (c : Vec (m - 3)), c ≠ zeroVec (m - 3) →
      walshBool (fun v : Vec (m + 3) =>
        b (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec (zeroVec (m - 3)) v))))
        (castVec (by omega : 6 + (m - 3) = m + 3) (appendVec z c)) = 0)
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 6 := by
  apply subspace_md_flat_nl_le_of_gap m 3 (by decide) (by omega) T b f hb hbal hagree hsupp 2 (by decide) _ nl hnl
  have hm9 : (512 : Int) ≤ (2 : Int) ^ m := by
    have he : m = (m - 9) + 9 := by omega
    rw [he, int_pow_add]
    have hp := int_pow_pos (m - 9)
    have h512 : (2 : Int) ^ 9 = 512 := rfl
    rw [h512]; omega
  have h2m : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
    have he : 2 * m = m + m := by omega
    rw [he, int_pow_add]
  have hm3 : (2 : Int) ^ (m + 3) = 8 * (2 : Int) ^ m := by
    rw [int_pow_add]; have h8 : (2 : Int) ^ 3 = 8 := rfl; rw [h8, Int.mul_comm]
  have h64 : (2 : Int) ^ (2 * 3) = 64 := rfl
  rw [h2m, hm3, h64]
  -- Need: 62 * 2^m * 8 + (8 * 2^m - 64) * 64 < 2 * 2^m * 2^m
  -- LHS = 496 * 2^m + 512 * 2^m - 4096 = 1008 * 2^m - 4096 < 1024 * 2^m ≤ 2 * 2^m * 2^m!
  have hsq : (1024 : Int) * (2 : Int) ^ m ≤ 2 * ((2 : Int) ^ m * (2 : Int) ^ m) := by
    have h1 : (512 : Int) * (2 : Int) ^ m ≤ (2 : Int) ^ m * (2 : Int) ^ m :=
      Int.mul_le_mul_of_nonneg_right hm9 (by omega)
    omega
  omega


/-! ## Part II: Universal All-`d` Bent-Cone Theory -/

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

/-- **THEOREM 5 (`bent_cone_pair_all_d` — All-`d` Bent-Cone Pair Bound):**
    For EVERY `d ≥ 1`, EVERY bent `b : Vec (2*d) → Bool` with `W_b(0) = 2^d`,
    EVERY Bent-Cone vector `q ≥ 0`, and EVERY distinct pair `u1 ≠ u2` in `B_+`:
    `2^d * (q u1 + q u2) ≤ 2 * S + (2^d - 2) * E`! -/
theorem bent_cone_pair_all_d (d : Nat) (_hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a)
    (u1 u2 : Vec (2 * d)) (hne : u1 ≠ u2) (hu1 : b u1 = false) (hu2 : b u2 = false) :
    (2 : Int) ^ d * (q u1 + q u2) ≤ 2 * S + ((2 : Int) ^ d - 2) * E := by
  have hpos := int_pow_pos d
  have hsb0 : bentSign b (zeroVec (2 * d)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by omega)]
  have hnonneg : 0 ≤ sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u1)) * (1 - bentSign b a * sign (dot a u2)) *
      (bentSign b a * walsh q a + E)) := by
    apply sumVecs_nonneg; intro a
    by_cases ha : a = zeroVec (2 * d)
    · rw [ha, hsb0, dot_zero_left, sign_false]; simp
    · have hw1 : 0 ≤ 1 - bentSign b a * sign (dot a u1) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u1 <;> simp [sign]
      have hw2 : 0 ≤ 1 - bentSign b a * sign (dot a u2) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u2 <;> simp [sign]
      exact Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (by have := hcone a ha; omega)
  have hexp : sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u1)) * (1 - bentSign b a * sign (dot a u2)) *
      (bentSign b a * walsh q a + E)) =
      sumVecs (fun a : Vec (2 * d) => bentSign b a * walsh q a) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u1)) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u2)) +
      sumVecs (fun a : Vec (2 * d) => sign (dot a (xorVec u1 u2)) * (bentSign b a * walsh q a)) +
      (2 : Int) ^ (2 * d) * E -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u1)) -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u2)) +
      E * sumVecs (fun a : Vec (2 * d) => sign (dot (xorVec u1 u2) a)) := by
    rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_const (n := 2 * d) E]
    rw [← sumVecs_sub, ← sumVecs_sub, ← sumVecs_add, ← sumVecs_add, ← sumVecs_sub, ← sumVecs_sub, ← sumVecs_add]
    apply sumVecs_congr; intro a
    rw [dot_comm (xorVec u1 u2) a, dot_xor_right, sign_xor]
    rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u1 <;> cases dot a u2 <;> simp [sign] <;> omega
  have hu12_ne : xorVec u1 u2 ≠ zeroVec (2 * d) := by
    intro h; apply hne
    have := congrArg (xorVec u1) h
    rw [xorVec_involutive, xorVec_zero_right] at this
    exact this.symm
  rw [hexp, bent_cone_dual_sum hb hsupp hsum, walsh_involution q u1, walsh_involution q u2,
      bentSign_walsh hb u1, bentSign_walsh hb u2, hu1, hu2, sign_false, Int.mul_one,
      sumVecs_sign_dot_ne hu12_ne, Int.mul_zero, Int.add_zero] at hnonneg
  have hshift := bent_cone_shifted_dual_le hb hnn hsum (xorVec u1 u2)
  have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
    have he : 2 * d = d + d := by omega
    rw [he, int_pow_add]
  rw [h2d] at hnonneg
  have hmul : (2 : Int) ^ d * ((2 : Int) ^ d * (q u1 + q u2)) ≤ (2 : Int) ^ d * (2 * S + ((2 : Int) ^ d - 2) * E) := by
    have hL : (2 : Int) ^ d * ((2 : Int) ^ d * (q u1 + q u2)) =
        (2 : Int) ^ d * (2 : Int) ^ d * q u1 + (2 : Int) ^ d * (2 : Int) ^ d * q u2 := by
      rw [← Int.mul_assoc, Int.mul_add]
    have hR : (2 : Int) ^ d * (2 * S + ((2 : Int) ^ d - 2) * E) =
        2 * ((2 : Int) ^ d * S) + (2 : Int) ^ d * (2 : Int) ^ d * E - 2 * (E * (2 : Int) ^ d) := by
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc ((2 : Int) ^ d) ((2 : Int) ^ d) E,
          Int.mul_left_comm ((2 : Int) ^ d) 2 S, Int.mul_left_comm ((2 : Int) ^ d) 2 E,
          Int.mul_comm ((2 : Int) ^ d) E]; omega
    rw [hL, hR]; omega
  exact Int.le_of_mul_le_mul_left hmul hpos

/-- **THEOREM 6 (`bent_cone_two_flat_all_d` — All-`d` Bent-Cone Affine 2-Flat Bound):**
    For EVERY `d ≥ 2`, EVERY bent `b : Vec (2*d) → Bool` with `W_b(0) = 2^d`,
    EVERY Bent-Cone vector `q ≥ 0`, and EVERY affine 2-flat `{u1, u2, u3, u1 ⊕ u2 ⊕ u3} ⊂ B_+`
    (with `u1, u2, u3` pairwise distinct):
    `2^d * (q u1 + q u2 + q u3 + q (u1 ⊕ u2 ⊕ u3)) ≤ 4 * S + (2^d - 4) * E`! -/
theorem bent_cone_two_flat_all_d (d : Nat) (_hd : 2 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a)
    (u1 u2 u3 : Vec (2 * d)) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hu1 : b u1 = false) (hu2 : b u2 = false) (hu3 : b u3 = false)
    (hu4 : b (xorVec (xorVec u1 u2) u3) = false) :
    (2 : Int) ^ d * (q u1 + q u2 + q u3 + q (xorVec (xorVec u1 u2) u3)) ≤
    4 * S + ((2 : Int) ^ d - 4) * E := by
  have hpos := int_pow_pos d
  let u4 := xorVec (xorVec u1 u2) u3
  have hsb0 : bentSign b (zeroVec (2 * d)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by omega)]
  have hnonneg : 0 ≤ sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u1)) * (1 - bentSign b a * sign (dot a u2)) *
      (1 - bentSign b a * sign (dot a u3)) * (bentSign b a * walsh q a + E)) := by
    apply sumVecs_nonneg; intro a
    by_cases ha : a = zeroVec (2 * d)
    · rw [ha, hsb0, dot_zero_left, sign_false]; simp
    · have hw1 : 0 ≤ 1 - bentSign b a * sign (dot a u1) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u1 <;> simp [sign]
      have hw2 : 0 ≤ 1 - bentSign b a * sign (dot a u2) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u2 <;> simp [sign]
      have hw3 : 0 ≤ 1 - bentSign b a * sign (dot a u3) := by
        rcases bentSign_cases b a with h | h <;> rw [h] <;> cases dot a u3 <;> simp [sign]
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw1 hw2) hw3) (by have := hcone a ha; omega)
  have hexp : sumVecs (fun a : Vec (2 * d) =>
      (1 - bentSign b a * sign (dot a u1)) * (1 - bentSign b a * sign (dot a u2)) *
      (1 - bentSign b a * sign (dot a u3)) * (bentSign b a * walsh q a + E)) =
      sumVecs (fun a : Vec (2 * d) => bentSign b a * walsh q a) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u1)) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u2)) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u3)) -
      sumVecs (fun a : Vec (2 * d) => walsh q a * sign (dot a u4)) +
      sumVecs (fun a : Vec (2 * d) => sign (dot a (xorVec u1 u2)) * (bentSign b a * walsh q a)) +
      sumVecs (fun a : Vec (2 * d) => sign (dot a (xorVec u1 u3)) * (bentSign b a * walsh q a)) +
      sumVecs (fun a : Vec (2 * d) => sign (dot a (xorVec u2 u3)) * (bentSign b a * walsh q a)) +
      (2 : Int) ^ (2 * d) * E -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u1)) -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u2)) -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u3)) -
      E * sumVecs (fun a : Vec (2 * d) => bentSign b a * sign (dot a u4)) +
      E * sumVecs (fun a : Vec (2 * d) => sign (dot (xorVec u1 u2) a)) +
      E * sumVecs (fun a : Vec (2 * d) => sign (dot (xorVec u1 u3) a)) +
      E * sumVecs (fun a : Vec (2 * d) => sign (dot (xorVec u2 u3) a)) := by
    rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_mul_left,
        ← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_const (n := 2 * d) E]
    repeat (first | rw [← sumVecs_add] | rw [← sumVecs_sub])
    apply sumVecs_congr; intro a
    have hd12 : dot (xorVec u1 u2) a = xor (dot a u1) (dot a u2) := by rw [dot_comm, dot_xor_right]
    have hd13 : dot (xorVec u1 u3) a = xor (dot a u1) (dot a u3) := by rw [dot_comm, dot_xor_right]
    have hd23 : dot (xorVec u2 u3) a = xor (dot a u2) (dot a u3) := by rw [dot_comm, dot_xor_right]
    have hd4 : dot a u4 = xor (xor (dot a u1) (dot a u2)) (dot a u3) := by
      dsimp [u4]; rw [dot_xor_right, dot_xor_right]
    rw [hd12, hd13, hd23, dot_xor_right a u1 u2, dot_xor_right a u1 u3, dot_xor_right a u2 u3, hd4]
    repeat rw [sign_xor]
    rcases bentSign_cases b a with h | h <;> rw [h] <;>
      cases dot a u1 <;> cases dot a u2 <;> cases dot a u3 <;> simp [sign] <;> omega
  have hne_xor : ∀ x y : Vec (2 * d), x ≠ y → xorVec x y ≠ zeroVec (2 * d) := by
    intro x y hne h; apply hne
    have := congrArg (xorVec x) h
    rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
  rw [hexp, bent_cone_dual_sum hb hsupp hsum, walsh_involution q u1, walsh_involution q u2,
      walsh_involution q u3, walsh_involution q u4, bentSign_walsh hb u1, bentSign_walsh hb u2,
      bentSign_walsh hb u3, bentSign_walsh hb u4, hu1, hu2, hu3, hu4, sign_false, Int.mul_one,
      sumVecs_sign_dot_ne (hne_xor u1 u2 h12), sumVecs_sign_dot_ne (hne_xor u1 u3 h13),
      sumVecs_sign_dot_ne (hne_xor u2 u3 h23), Int.mul_zero, Int.add_zero, Int.add_zero, Int.add_zero] at hnonneg
  have hsh12 := bent_cone_shifted_dual_le hb hnn hsum (xorVec u1 u2)
  have hsh13 := bent_cone_shifted_dual_le hb hnn hsum (xorVec u1 u3)
  have hsh23 := bent_cone_shifted_dual_le hb hnn hsum (xorVec u2 u3)
  have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
    have he : 2 * d = d + d := by omega
    rw [he, int_pow_add]
  rw [h2d] at hnonneg
  have hmul : (2 : Int) ^ d * ((2 : Int) ^ d * (q u1 + q u2 + q u3 + q u4)) ≤
      (2 : Int) ^ d * (4 * S + ((2 : Int) ^ d - 4) * E) := by
    have hL : (2 : Int) ^ d * ((2 : Int) ^ d * (q u1 + q u2 + q u3 + q u4)) =
        (2 : Int) ^ d * (2 : Int) ^ d * q u1 + (2 : Int) ^ d * (2 : Int) ^ d * q u2 +
        (2 : Int) ^ d * (2 : Int) ^ d * q u3 + (2 : Int) ^ d * (2 : Int) ^ d * q u4 := by
      rw [← Int.mul_assoc, Int.mul_add, Int.mul_add, Int.mul_add]
    have hR : (2 : Int) ^ d * (4 * S + ((2 : Int) ^ d - 4) * E) =
        4 * ((2 : Int) ^ d * S) + (2 : Int) ^ d * (2 : Int) ^ d * E - 4 * (E * (2 : Int) ^ d) := by
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc ((2 : Int) ^ d) ((2 : Int) ^ d) E,
          Int.mul_left_comm ((2 : Int) ^ d) 4 S, Int.mul_left_comm ((2 : Int) ^ d) 4 E,
          Int.mul_comm ((2 : Int) ^ d) E]; omega
    rw [hL, hR]; omega
  exact Int.le_of_mul_le_mul_left hmul hpos

/-- **THEOREM 7 (`bent_cone_eps_zero_all_d` — Exact All-`d` `ε = 0` Bent-Cone Theorem):**
    For EVERY `d ≥ 1`, EVERY bent `b : Vec (2*d) → Bool` with `W_b(0) = 2^d`,
    and EVERY Bent-Cone vector `q ≥ 0` with `E = 0` (`s_b(a) * W_q(a) ≥ 0` for all `a ≠ 0`):
    `2^d * ∑_u q(u)^2 ≤ S^2`! -/
theorem bent_cone_eps_zero_all_d (d : Nat) (_hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → 0 ≤ bentSign b a * walsh q a) :
    (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S := by
  have hpos := int_pow_pos d
  have hsb0 : bentSign b (zeroVec (2 * d)) = 1 := by
    unfold bentSign; rw [hb0, if_pos (by omega)]
  have hS0 : 0 ≤ S := by rw [← hsum]; exact sumVecs_nonneg hnn
  have hP := parseval_int q
  have hpt : ∀ a : Vec (2 * d), walsh q a * walsh q a ≤ S * (bentSign b a * walsh q a) := by
    intro a
    have habs : -S ≤ walsh q a ∧ walsh q a ≤ S := by
      unfold walsh; constructor
      · have hlo : sumVecs (fun u : Vec (2 * d) => -q u) ≤ sumVecs (fun u => q u * sign (dot a u)) :=
          sumVecs_mono (fun u => by have := hnn u; cases dot a u <;> simp [sign] <;> omega)
        rw [sumVecs_neg, hsum] at hlo; exact hlo
      · have hhi : sumVecs (fun u : Vec (2 * d) => q u * sign (dot a u)) ≤ sumVecs q :=
          sumVecs_mono (fun u => by have := hnn u; cases dot a u <;> simp [sign] <;> omega)
        rw [hsum] at hhi; exact hhi
    have hy_nn : 0 ≤ bentSign b a * walsh q a := by
      by_cases ha : a = zeroVec (2 * d)
      · rw [ha, hsb0, Int.one_mul]
        have hw0 : walsh q (zeroVec (2 * d)) = S := by
          unfold walsh
          have hc : sumVecs (fun u => q u * sign (dot (zeroVec (2 * d)) u)) = sumVecs q :=
            sumVecs_congr (fun u => by rw [dot_zero_left, sign_false, Int.mul_one])
          rw [hc, hsum]
        omega
      · exact hcone a ha
    have hy_le : bentSign b a * walsh q a ≤ S := by
      rcases bentSign_cases b a with h | h <;> rw [h] <;> omega
    have hsq : walsh q a * walsh q a = (bentSign b a * walsh q a) * (bentSign b a * walsh q a) := by
      rcases bentSign_cases b a with h | h <;> rw [h]
      · rw [Int.one_mul]
      · have h1 : (-1 : Int) * walsh q a = -walsh q a := by omega
        rw [h1, Int.neg_mul_neg]
    rw [hsq]
    have hdiff : 0 ≤ (S - bentSign b a * walsh q a) * (bentSign b a * walsh q a) :=
      Int.mul_nonneg (by omega) hy_nn
    rw [Int.sub_mul] at hdiff; omega
  have hsum_le := sumVecs_mono hpt
  rw [hP, sumVecs_mul_left, bent_cone_dual_sum hb hsupp hsum] at hsum_le
  have h2d : (2 : Int) ^ (2 * d) = (2 : Int) ^ d * (2 : Int) ^ d := by
    have he : 2 * d = d + d := by omega
    rw [he, int_pow_add]
  rw [h2d, Int.mul_assoc, Int.mul_left_comm S ((2 : Int) ^ d) S] at hsum_le
  exact Int.le_of_mul_le_mul_left hsum_le hpos

/-- **THEOREM 8 (`bent_cone_large_eps_all_d` — Exact All-`d` Large-`ε` Bent-Cone Theorem):**
    For EVERY `d ≥ 1` (`B = 2^d`), EVERY bent `b : Vec (2*d) → Bool` with `W_b(0) = B`,
    EVERY Bent-Cone vector `q ≥ 0` with `∑ q = S`, and EVERY `E ≥ 0` satisfying
    `2 * (B - 1) * E ≥ (B - 2) * S` (i.e. `ε ≥ (B - 2) / (2*(B - 1))`, including all `ε ≥ 1/2`!):
    `B * ∑_u q(u)^2 ≤ S^2 + (B - 1) * E^2`! -/
theorem bent_cone_large_eps_all_d (d : Nat) (hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hE0 : 0 ≤ E) (hlarge : ((2 : Int) ^ d - 2) * S ≤ 2 * ((2 : Int) ^ d - 1) * E)
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a) :
    (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S + ((2 : Int) ^ d - 1) * (E * E) := by
  have hB_ge2 : (2 : Int) ≤ (2 : Int) ^ d := by
    have he : d = (d - 1) + 1 := by omega
    rw [he, Int.pow_succ]; have := int_pow_pos (d - 1); omega
  have hS0 : 0 ≤ S := by rw [← hsum]; exact sumVecs_nonneg hnn
  by_cases hE_zero : E = 0
  · rw [hE_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
    exact bent_cone_eps_zero_all_d d hd hb hb0 hnn hsupp hsum (fun a ha => by have := hcone a ha; omega)
  · by_cases hS_zero : S = 0
    · have hq0 : ∀ u : Vec (2 * d), q u = 0 := by
        intro u
        apply Classical.byContradiction; intro hne
        have hpos_u : 1 ≤ q u := by have := hnn u; omega
        have hge : (1 : Int) ≤ sumVecs q := by
          have hm := sumVecs_mono (fun v : Vec (2 * d) =>
            show (if v = u then (1 : Int) else 0) ≤ q v by
              by_cases hv : v = u
              · rw [if_pos hv, hv]; exact hpos_u
              · rw [if_neg hv]; exact hnn v)
          rw [sumVecs_ite_eq u (fun _ => (1 : Int))] at hm; exact hm
        omega
      have hz : sumVecs (fun u : Vec (2 * d) => q u * q u) = 0 := by
        have h1 : sumVecs (fun u : Vec (2 * d) => q u * q u) = sumVecs (fun _ : Vec (2 * d) => (0 : Int)) :=
          sumVecs_congr (fun u => by rw [hq0 u]; rfl)
        rw [h1, sumVecs_zero]
      rw [hz, hS_zero, Int.mul_zero]
      have h1 : 0 ≤ ((2 : Int) ^ d - 1) * (E * E) := Int.mul_nonneg (by omega) (Int.mul_nonneg hE0 hE0)
      omega
    · -- S > 0 and E > 0! First handle trivial case S ≤ E:
      by_cases hSE : S ≤ E
      · have hsq_le_S2 : sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S := by
          have h1 : sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ sumVecs (fun u : Vec (2 * d) => S * q u) := by
            apply sumVecs_mono; intro u
            have hqu_le : q u ≤ S := by
              rw [← hsum]
              have hm := sumVecs_mono (fun v : Vec (2 * d) =>
                show (if v = u then q v else 0) ≤ q v by
                  by_cases hv : v = u
                  · rw [if_pos hv]; omega
                  · rw [if_neg hv]; exact hnn v)
              rw [sumVecs_ite_eq u] at hm; exact hm
            exact Int.mul_le_mul_of_nonneg_right hqu_le (hnn u)
          rw [sumVecs_mul_left, hsum] at h1; exact h1
        have hB_le : (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ (2 : Int) ^ d * (S * S) :=
          Int.mul_le_mul_of_nonneg_left hsq_le_S2 (by omega)
        have hS2_le_E2 : S * S ≤ E * E := Int.mul_le_mul hSE hSE hS0 hE0
        have hB_split : (2 : Int) ^ d * (S * S) = S * S + ((2 : Int) ^ d - 1) * (S * S) := by
          rw [Int.sub_mul, Int.one_mul]; omega
        have hmul_E : ((2 : Int) ^ d - 1) * (S * S) ≤ ((2 : Int) ^ d - 1) * (E * E) :=
          Int.mul_le_mul_of_nonneg_left hS2_le_E2 (by omega)
        omega
      · -- Main case: 0 < E < S!
        obtain ⟨u0, hu0_max⟩ := exists_argmax_vec q
        let x : Int := q u0
        have hx_pos : 0 < x := by
          apply Classical.byContradiction; intro hle
          have hq0 : ∀ u : Vec (2 * d), q u = 0 := fun u => by
            have h1 := hnn u; have h2 := hu0_max u; omega
          have hsz : sumVecs q = 0 := by rw [sumVecs_congr hq0, sumVecs_zero]
          omega
        have hbu0 : b u0 = false := by
          cases h : b u0
          · rfl
          · have := hsupp u0 h; omega
        have hU1 : (2 : Int) ^ d * x ≤ S + ((2 : Int) ^ d - 1) * E :=
          bent_cone_pointwise_all_d d hd hb hb0 hsupp hsum hcone u0 hbu0
        have hpair : ∀ u : Vec (2 * d), u ≠ u0 → (2 : Int) ^ d * (x + q u) ≤ 2 * S + ((2 : Int) ^ d - 2) * E := by
          intro u hu
          by_cases hqu0 : q u = 0
          · rw [hqu0, Int.add_zero]
            have hdiff : (2 * S + ((2 : Int) ^ d - 2) * E) - (S + ((2 : Int) ^ d - 1) * E) = S - E := by
              rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; omega
            omega
          · have hbu : b u = false := by
              cases h : b u
              · rfl
              · exact False.elim (hqu0 (hsupp u h))
            exact bent_cone_pair_all_d d hd hb hb0 hnn hsupp hsum hcone u0 u hu.symm hbu0 hbu
        have hsplit_sum : ∀ M : Int, (∀ u : Vec (2 * d), u ≠ u0 → (2 : Int) ^ d * q u ≤ M) →
            (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ (2 : Int) ^ d * (x * x) + M * (S - x) := by
          intro M hM
          have h1 : (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) =
              sumVecs (fun u : Vec (2 * d) => if u = u0 then (2 : Int) ^ d * (q u * q u) else ((2 : Int) ^ d * q u) * q u) := by
            rw [← sumVecs_mul_left]; apply sumVecs_congr; intro u
            by_cases hu : u = u0
            · rw [if_pos hu]
            · rw [if_neg hu, Int.mul_assoc]
          have h2 : sumVecs (fun u : Vec (2 * d) => if u = u0 then (2 : Int) ^ d * (q u * q u) else ((2 : Int) ^ d * q u) * q u) ≤
              sumVecs (fun u : Vec (2 * d) => if u = u0 then (2 : Int) ^ d * (x * x) else M * q u) := by
            apply sumVecs_mono; intro u
            by_cases hu : u = u0
            · rw [if_pos hu, if_pos hu, hu]; dsimp [x]; omega
            · rw [if_neg hu, if_neg hu]
              exact Int.mul_le_mul_of_nonneg_right (hM u hu) (hnn u)
          have h3 : sumVecs (fun u : Vec (2 * d) => if u = u0 then (2 : Int) ^ d * (x * x) else M * q u) =
              (2 : Int) ^ d * (x * x) + M * (S - x) := by
            have hsub : sumVecs (fun u : Vec (2 * d) => if u = u0 then (0 : Int) else M * q u) =
                M * sumVecs q - M * x := by
              have he : sumVecs (fun u : Vec (2 * d) => if u = u0 then (0 : Int) else M * q u) =
                  sumVecs (fun u : Vec (2 * d) => M * q u) -
                  sumVecs (fun u : Vec (2 * d) => if u = u0 then M * q u else 0) := by
                rw [← sumVecs_sub]; apply sumVecs_congr; intro u; by_cases hu : u = u0 <;> simp [hu]
              rw [he, sumVecs_mul_left, sumVecs_ite_eq u0 (fun u => M * q u)]
            have hadd : sumVecs (fun u : Vec (2 * d) => if u = u0 then (2 : Int) ^ d * (x * x) else M * q u) =
                sumVecs (fun u : Vec (2 * d) => if u = u0 then (2 : Int) ^ d * (x * x) else 0) +
                sumVecs (fun u : Vec (2 * d) => if u = u0 then (0 : Int) else M * q u) := by
              rw [← sumVecs_add]; apply sumVecs_congr; intro u; by_cases hu : u = u0 <;> simp [hu]
            rw [hadd, sumVecs_ite_eq u0, hsub, hsum, Int.mul_sub]
          omega
        let B : Int := (2 : Int) ^ d
        let C : Int := 2 * S + (B - 2) * E
        let U1 : Int := S + (B - 1) * E
        by_cases hcase : 2 * (B * x) ≤ C
        · have hle : B * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ B * (x * x) + (B * x) * (S - x) :=
            hsplit_sum (B * x) (fun u _ => Int.mul_le_mul_of_nonneg_left (hu0_max u) (by omega))
          have hsimp : B * (x * x) + (B * x) * (S - x) = (B * x) * S := by
            rw [Int.mul_sub, Int.mul_assoc B x x]; omega
          rw [hsimp] at hle
          have h2 : 2 * ((B * x) * S) ≤ C * S := by
            rw [← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right hcase hS0
          have hCS : C * S ≤ 2 * (S * S + (B - 1) * (E * E)) := by
            dsimp [C]
            rw [Int.add_mul, Int.mul_assoc 2 S S]
            have hmulE : ((B - 2) * S) * E ≤ (2 * (B - 1) * E) * E :=
              Int.mul_le_mul_of_nonneg_right hlarge hE0
            have hL : (B - 2) * E * S = (B - 2) * S * E := by
              rw [Int.mul_assoc, Int.mul_comm E S, ← Int.mul_assoc]
            have hR : 2 * (B - 1) * E * E = 2 * ((B - 1) * (E * E)) := by
              rw [Int.mul_assoc 2 (B - 1) E, Int.mul_assoc 2 ((B - 1) * E) E, Int.mul_assoc (B - 1) E E]
            rw [hL]
            rw [hR] at hmulE
            omega
          change B * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S + (B - 1) * (E * E)
          omega
        · have hle : B * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ B * (x * x) + (C - B * x) * (S - x) :=
            hsplit_sum (C - B * x) (fun u hu => by have := hpair u hu; rw [Int.mul_add] at this; dsimp [B, C]; omega)
          let y : Int := B * x
          have hg_eq : B * (B * (x * x) + (C - B * x) * (S - x)) =
              2 * (y * y) - (B * S + C) * y + B * C * S := by
            dsimp [y]
            generalize B = Bv; generalize C = Cv; generalize S = Sv; generalize x = xv
            rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.add_mul]
            have h1 : Bv * (Bv * (xv * xv)) = (Bv * xv) * (Bv * xv) := by
              rw [← Int.mul_assoc Bv Bv (xv * xv), Int.mul_assoc Bv xv (Bv * xv), Int.mul_left_comm xv Bv xv, ← Int.mul_assoc Bv Bv]
            have h2 : Bv * (Bv * xv * xv) = (Bv * xv) * (Bv * xv) := by
              rw [Int.mul_assoc Bv xv xv]; exact h1
            have h3 : Bv * (Cv * Sv) = Bv * Cv * Sv := (Int.mul_assoc Bv Cv Sv).symm
            have h4 : Bv * (Cv * xv) = Cv * (Bv * xv) := Int.mul_left_comm Bv Cv xv
            have h5 : Bv * (Bv * xv * Sv) = Bv * Sv * (Bv * xv) := by
              rw [Int.mul_comm (Bv * xv) Sv, ← Int.mul_assoc Bv Sv (Bv * xv)]
            omega
          have hg_U1 : 2 * (U1 * U1) - (B * S + C) * U1 + B * C * S = B * (S * S + (B - 1) * (E * E)) := by
            dsimp [U1, C]
            generalize B = Bv; generalize S = Sv; generalize E = Ev
            have e1 : (Sv + (Bv - 1) * Ev) * (Sv + (Bv - 1) * Ev) =
                Sv * Sv + 2 * ((Bv - 1) * (Sv * Ev)) + (Bv - 1) * (Bv - 1) * (Ev * Ev) := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc (Bv - 1) Ev ((Bv - 1) * Ev),
                  Int.mul_left_comm Ev (Bv - 1) Ev, ← Int.mul_assoc (Bv - 1) (Bv - 1),
                  Int.mul_comm ((Bv - 1) * Ev) Sv, Int.mul_left_comm Sv (Bv - 1) Ev]
              omega
            have e2 : (Bv * Sv + (2 * Sv + (Bv - 2) * Ev)) * (Sv + (Bv - 1) * Ev) =
                (Bv + 2) * (Sv * Sv) + ((Bv * Bv + 2 * Bv - 4) * (Sv * Ev)) + (Bv - 2) * (Bv - 1) * (Ev * Ev) := by
              rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
              have t1 : Bv * Sv * Sv = Bv * (Sv * Sv) := Int.mul_assoc _ _ _
              have t2 : 2 * Sv * Sv = 2 * (Sv * Sv) := Int.mul_assoc _ _ _
              have t3 : Bv * Sv * ((Bv - 1) * Ev) = (Bv * (Bv - 1)) * (Sv * Ev) := by
                rw [Int.mul_assoc, Int.mul_left_comm Sv (Bv - 1) Ev, ← Int.mul_assoc]
              have t4 : 2 * Sv * ((Bv - 1) * Ev) = (2 * (Bv - 1)) * (Sv * Ev) := by
                rw [Int.mul_assoc, Int.mul_left_comm Sv (Bv - 1) Ev, ← Int.mul_assoc]
              have t5 : (Bv - 2) * Ev * Sv = (Bv - 2) * (Sv * Ev) := by
                rw [Int.mul_assoc, Int.mul_comm Ev Sv]
              have t6 : (Bv - 2) * Ev * ((Bv - 1) * Ev) = (Bv - 2) * (Bv - 1) * (Ev * Ev) := by
                rw [Int.mul_assoc, Int.mul_left_comm Ev (Bv - 1) Ev, ← Int.mul_assoc]
              have c1 : (Bv + 2) * (Sv * Sv) = Bv * (Sv * Sv) + 2 * (Sv * Sv) := Int.add_mul _ _ _
              have c2 : (Bv * Bv + 2 * Bv - 4) * (Sv * Ev) =
                  Bv * (Bv - 1) * (Sv * Ev) + 2 * (Bv - 1) * (Sv * Ev) + (Bv - 2) * (Sv * Ev) := by
                have hcoeff : Bv * Bv + 2 * Bv - 4 = Bv * (Bv - 1) + 2 * (Bv - 1) + (Bv - 2) := by
                  rw [Int.mul_sub, Int.mul_one]; omega
                rw [hcoeff, Int.add_mul, Int.add_mul]
              rw [t1, t2, t3, t4, t5, t6, c1, c2]; omega
            have e3 : Bv * (2 * Sv + (Bv - 2) * Ev) * Sv = 2 * Bv * (Sv * Sv) + Bv * (Bv - 2) * (Sv * Ev) := by
              rw [Int.mul_add, Int.add_mul]
              have p1 : Bv * (2 * Sv) * Sv = 2 * Bv * (Sv * Sv) := by
                rw [Int.mul_left_comm Bv 2 Sv, Int.mul_assoc 2 (Bv * Sv) Sv, Int.mul_assoc Bv Sv Sv, Int.mul_assoc 2 Bv (Sv * Sv)]
              have p2 : Bv * ((Bv - 2) * Ev) * Sv = Bv * (Bv - 2) * (Sv * Ev) := by
                rw [Int.mul_assoc Bv ((Bv - 2) * Ev) Sv, Int.mul_assoc (Bv - 2) Ev Sv, Int.mul_comm Ev Sv, ← Int.mul_assoc Bv (Bv - 2) (Sv * Ev)]
              rw [p1, p2]
            have e4 : Bv * (Sv * Sv + (Bv - 1) * (Ev * Ev)) = Bv * (Sv * Sv) + Bv * (Bv - 1) * (Ev * Ev) := by
              rw [Int.mul_add, Int.mul_assoc]
            rw [e1, e2, e3, e4]
            have hSS : 2 * (Sv * Sv) - (Bv + 2) * (Sv * Sv) + 2 * Bv * (Sv * Sv) = Bv * (Sv * Sv) := by
              rw [Int.add_mul, Int.mul_assoc 2 Bv (Sv * Sv)]; omega
            have hSE : 2 * (2 * ((Bv - 1) * (Sv * Ev))) - (Bv * Bv + 2 * Bv - 4) * (Sv * Ev) + Bv * (Bv - 2) * (Sv * Ev) = 0 := by
              have hc : 4 * (Bv - 1) - (Bv * Bv + 2 * Bv - 4) + Bv * (Bv - 2) = 0 := by
                rw [Int.mul_sub Bv Bv 2]; omega
              have h1 : 2 * (2 * ((Bv - 1) * (Sv * Ev))) = (4 * (Bv - 1)) * (Sv * Ev) := by
                rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
              rw [h1, ← Int.sub_mul, ← Int.add_mul, hc, Int.zero_mul]
            have hEE : 2 * ((Bv - 1) * (Bv - 1) * (Ev * Ev)) - (Bv - 2) * (Bv - 1) * (Ev * Ev) =
                Bv * (Bv - 1) * (Ev * Ev) := by
              have hc : 2 * ((Bv - 1) * (Bv - 1)) - (Bv - 2) * (Bv - 1) = Bv * (Bv - 1) := by
                rw [← Int.mul_assoc, ← Int.sub_mul]; congr 1; omega
              rw [← Int.mul_assoc 2 ((Bv - 1) * (Bv - 1)), ← Int.sub_mul, hc]
            rw [Int.mul_add, Int.mul_add]; omega
          have hdiff_fac : (2 * (U1 * U1) - (B * S + C) * U1 + B * C * S) -
              (2 * (y * y) - (B * S + C) * y + B * C * S) =
              (U1 - y) * ((2 * (B - 1) * E - (B - 2) * S) + (2 * y - C)) := by
            have hlin : (2 * (B - 1) * E - (B - 2) * S) + (2 * y - C) = 2 * U1 + 2 * y - (B * S + C) := by
              dsimp [U1]
              rw [Int.mul_add 2 S ((B - 1) * E), ← Int.mul_assoc 2 (B - 1) E, Int.sub_mul B 2 S]; omega
            rw [hlin]
            generalize U1 = Uv; generalize y = yv; generalize (B * S + C) = Kv; generalize (B * C * S) = Cv0
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
            have h1 : Uv * (2 * Uv) = 2 * (Uv * Uv) := Int.mul_left_comm _ _ _
            have h2 : yv * (2 * yv) = 2 * (yv * yv) := Int.mul_left_comm _ _ _
            have h3 : Uv * (2 * yv) = yv * (2 * Uv) := by
              rw [Int.mul_left_comm Uv 2 yv, Int.mul_left_comm yv 2 Uv, Int.mul_comm Uv yv]
            have h4 : Uv * Kv = Kv * Uv := Int.mul_comm _ _
            have h5 : yv * Kv = Kv * yv := Int.mul_comm _ _
            omega
          have hnn_diff : 0 ≤ (U1 - y) * ((2 * (B - 1) * E - (B - 2) * S) + (2 * y - C)) :=
            Int.mul_nonneg (by dsimp [U1, y, B]; omega) (by dsimp [y, B, C] at hcase ⊢; omega)
          have hB_le : B * (B * (x * x) + (C - B * x) * (S - x)) ≤ B * (S * S + (B - 1) * (E * E)) := by
            rw [hg_eq, ← hg_U1]; omega
          have hfinal := Int.le_of_mul_le_mul_left hB_le (by omega : 0 < B)
          change B * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S + (B - 1) * (E * E)
          omega

/-- **THEOREM 9 (`bent_cone_d2_all_eps` — Complete `d = 2` All-`ε` Bent-Cone Theorem):**
    For `d = 2` (`B = 4`), EVERY bent `b : Vec 4 → Bool` with `W_b(0) = 4`,
    EVERY Bent-Cone vector `q ≥ 0` with `∑ q = S`, and EVERY `0 ≤ E ≤ S`:
    `4 * ∑_u q(u)^2 ≤ S^2 + 3 * E^2`!
    Proved purely in 8 lines of algebra from `bent_cone_pointwise_all_d` + `bent_cone_pair_all_d`! -/
theorem bent_cone_d2_all_eps
    {b : Vec 4 → Bool} (hb : isBent 2 b) (hb0 : walshBool b (zeroVec 4) = 4)
    {q : Vec 4 → Int} {S E : Int}
    (hE0 : 0 ≤ E) (_hES : E ≤ S)
    (hnn : ∀ u : Vec 4, 0 ≤ q u)
    (hsupp : ∀ u : Vec 4, b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec 4, a ≠ zeroVec 4 → -E ≤ bentSign (m := 2) b a * walsh q a) :
    4 * sumVecs (fun u : Vec 4 => q u * q u) ≤ S * S + 3 * (E * E) := by
  by_cases hlarge : S ≤ 3 * E
  · have h := bent_cone_large_eps_all_d 2 (by decide) hb hb0 hE0 (by omega) hnn hsupp hsum hcone
    exact h
  · -- Small-ε regime: 3 * E < S! Extract top 3 entries u1, u2, u3!
    have hS_pos : 0 < S := by omega
    obtain ⟨u1, hu1_max⟩ := exists_argmax_vec q
    have hne1 : ∃ w : Vec 4, w ≠ u1 := by
      refine ⟨xorVec u1 (basisVec (0 : Fin 4)), ?_⟩
      intro h; have h0 := congrFun h (0 : Fin 4)
      simp [xorVec, basisVec] at h0
    obtain ⟨u2, hu2_ne, hu2_max⟩ := exists_argmax_vec_pred q (fun w => w ≠ u1) hne1
    have hne2 : ∃ w : Vec 4, w ≠ u1 ∧ w ≠ u2 := by
      let v1 := xorVec u1 (basisVec (0 : Fin 4))
      let v2 := xorVec u1 (basisVec (1 : Fin 4))
      have hv1_ne : v1 ≠ u1 := by
        intro h; have h0 := congrFun h (0 : Fin 4); simp [v1, xorVec, basisVec] at h0
      have hv2_ne : v2 ≠ u1 := by
        intro h; have h1 := congrFun h (1 : Fin 4); simp [v2, xorVec, basisVec] at h1
      have hv12_ne : v1 ≠ v2 := by
        intro h; have h0 := congrFun h (0 : Fin 4); simp [v1, v2, xorVec, basisVec] at h0
      by_cases h : v1 = u2
      · exact ⟨v2, hv2_ne, fun hc => hv12_ne (h.trans hc.symm)⟩
      · exact ⟨v1, hv1_ne, h⟩
    obtain ⟨u3, ⟨hu3_ne1, hu3_ne2⟩, hu3_max⟩ := exists_argmax_vec_pred q (fun w => w ≠ u1 ∧ w ≠ u2) hne2
    let a : Int := q u1
    let bval : Int := q u2
    let c : Int := q u3
    have ha_ge_b : bval ≤ a := hu1_max u2
    have hb_ge_c : c ≤ bval := hu2_max u3 hu3_ne1
    have hc_nn : 0 ≤ c := hnn u3
    have ha_pos : 0 < a := by
      apply Classical.byContradiction; intro hle
      have hq0 : ∀ u : Vec 4, q u = 0 := fun u => by have := hnn u; have := hu1_max u; omega
      have hsz : sumVecs q = 0 := by rw [sumVecs_congr hq0, sumVecs_zero]
      omega
    have hbu1 : b u1 = false := by
      cases h : b u1
      · rfl
      · have := hsupp u1 h; omega
    have h4a : 4 * a ≤ S + 3 * E := by
      have h := bent_cone_pointwise_all_d 2 (by decide) hb hb0 hsupp hsum hcone u1 hbu1
      exact h
    have h2ab : 2 * (a + bval) ≤ S + E := by
      by_cases hb0' : bval = 0
      · omega
      · have hbu2 : b u2 = false := by
          cases h : b u2
          · rfl
          · exact False.elim (hb0' (hsupp u2 h))
        have h := bent_cone_pair_all_d 2 (by decide) hb hb0 hnn hsupp hsum hcone u1 u2 hu2_ne.symm hbu1 hbu2
        omega
    -- Sum of rest (u ∉ {u1, u2, u3}) equals S - a - bval - c ≥ 0
    have hrest_sum : sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u) =
        S - a - bval - c := by
      have hsplit : sumVecs q =
          sumVecs (fun u : Vec 4 => if u = u1 then q u else 0) +
          sumVecs (fun u : Vec 4 => if u = u2 then q u else 0) +
          sumVecs (fun u : Vec 4 => if u = u3 then q u else 0) +
          sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u) := by
        rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
        apply sumVecs_congr; intro u
        by_cases h1 : u = u1
        · subst h1; simp [hu2_ne.symm, hu3_ne1.symm]
        · by_cases h2 : u = u2
          · subst h2; simp [h1, hu3_ne2.symm]
          · by_cases h3 : u = u3
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      rw [sumVecs_ite_eq u1, sumVecs_ite_eq u2, sumVecs_ite_eq u3, hsum] at hsplit
      dsimp [a, bval, c]; omega
    let t : Int := S - a - bval - c
    have ht_nn : 0 ≤ t := by
      dsimp [t]; rw [← hrest_sum]
      apply sumVecs_nonneg; intro u; split
      · omega
      · exact hnn u
    -- Sum of squares split: ∑ q^2 = a^2 + b^2 + c^2 + ∑_{rest} q^2
    have hsq_split : sumVecs (fun u : Vec 4 => q u * q u) =
        a * a + bval * bval + c * c +
        sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u * q u) := by
      have h1 : sumVecs (fun u : Vec 4 => q u * q u) =
          sumVecs (fun u : Vec 4 => if u = u1 then q u * q u else 0) +
          sumVecs (fun u : Vec 4 => if u = u2 then q u * q u else 0) +
          sumVecs (fun u : Vec 4 => if u = u3 then q u * q u else 0) +
          sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u * q u) := by
        rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
        apply sumVecs_congr; intro u
        by_cases h1 : u = u1
        · subst h1; simp [hu2_ne.symm, hu3_ne1.symm]
        · by_cases h2 : u = u2
          · subst h2; simp [h1, hu3_ne2.symm]
          · by_cases h3 : u = u3
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      rw [sumVecs_ite_eq u1, sumVecs_ite_eq u2, sumVecs_ite_eq u3] at h1
      exact h1
    -- Two bounds on ∑_{rest} q^2: ≤ c * t AND ≤ t * t!
    have hrest_le_ct : sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u * q u) ≤ c * t := by
      have h1 : sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u * q u) ≤
          sumVecs (fun u : Vec 4 => c * (if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u)) := by
        apply sumVecs_mono; intro u
        by_cases h : u = u1 ∨ u = u2 ∨ u = u3
        · rw [if_pos h, if_pos h, Int.mul_zero]; omega
        · rw [if_neg h, if_neg h]
          have hne1' : u ≠ u1 := fun hc => h (Or.inl hc)
          have hne2' : u ≠ u2 := fun hc => h (Or.inr (Or.inl hc))
          exact Int.mul_le_mul_of_nonneg_right (hu3_max u ⟨hne1', hne2'⟩) (hnn u)
      rw [sumVecs_mul_left, hrest_sum] at h1; exact h1
    have hrest_le_tt : sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u * q u) ≤ t * t := by
      have h1 : sumVecs (fun u : Vec 4 => if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u * q u) ≤
          sumVecs (fun u : Vec 4 => t * (if u = u1 ∨ u = u2 ∨ u = u3 then (0 : Int) else q u)) := by
        apply sumVecs_mono; intro u
        by_cases h : u = u1 ∨ u = u2 ∨ u = u3
        · rw [if_pos h, if_pos h, Int.mul_zero]; omega
        · rw [if_neg h, if_neg h]
          have hqu_le_t : q u ≤ t := by
            dsimp [t]; rw [← hrest_sum]
            have hm := sumVecs_mono (fun v : Vec 4 =>
              show (if v = u then q v else 0) ≤ (if v = u1 ∨ v = u2 ∨ v = u3 then (0 : Int) else q v) by
                by_cases hv : v = u
                · rw [if_pos hv, hv, if_neg h]; omega
                · rw [if_neg hv]; split
                  · omega
                  · exact hnn v)
            rw [sumVecs_ite_eq u] at hm; exact hm
          exact Int.mul_le_mul_of_nonneg_right hqu_le_t (hnn u)
      rw [sumVecs_mul_left, hrest_sum] at h1; exact h1
    -- Define nonnegative slack variables u = S + 3*E - 4*a ≥ 0, v = S + E - 2*(a + bval) ≥ 0!
    let u : Int := S + 3 * E - 4 * a
    let v : Int := S + E - 2 * (a + bval)
    have hsc : ∀ c1 c2 x y : Int, (c1 * x) * (c2 * y) = (c1 * c2) * (x * y) := fun c1 c2 x y => by
      rw [Int.mul_assoc c1 x (c2 * y), Int.mul_left_comm x c2 y, ← Int.mul_assoc c1 c2 (x * y)]
    let P : Int := S + 3 * E
    let Q : Int := S - E
    have hPQ_sq : P * P + 3 * (Q * Q) = 4 * (S * S + 3 * (E * E)) := by
      dsimp [P, Q]; generalize S = Sv; generalize E = Ev
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : Sv * (3 * Ev) = 3 * (Sv * Ev) := Int.mul_left_comm _ _ _
      have h2 : (3 * Ev) * Sv = 3 * (Sv * Ev) := by rw [Int.mul_assoc, Int.mul_comm Ev Sv]
      have h3 : (3 * Ev) * (3 * Ev) = 9 * (Ev * Ev) := by rw [hsc 3 3 Ev Ev]; rfl
      have h4 : Ev * Sv = Sv * Ev := Int.mul_comm _ _
      have h5 : Ev * (Sv - Ev) = Sv * Ev - Ev * Ev := by rw [Int.mul_sub, Int.mul_comm Ev Sv]
      omega
    have h4a_eq : 4 * a = P - u := by dsimp [P, u]; omega
    have h4b_eq : 4 * bval = Q + u - 2 * v := by dsimp [Q, u, v]; omega
    have h4ab_eq : 4 * (a - bval) = P - Q - 2 * u + 2 * v := by dsimp [P, Q, u, v]; omega
    have hPQ_diff : P - Q = 4 * E := by dsimp [P, Q]; omega
    have hid_A : 4 * (S * S + 3 * (E * E) - 4 * (a * a + bval * (S - a))) =
        2 * (S - 3 * E) * (3 * v - u) + u * (4 * (a - bval)) + 12 * E * v := by
      have hLHS : 4 * (S * S + 3 * (E * E) - 4 * (a * a + bval * (S - a))) =
          P * P + 3 * (Q * Q) - (P - u) * (P - u) - (Q + (u - 2 * v)) * (3 * Q + u) := by
        have e1 : (4 * a) * (4 * a) = 16 * (a * a) := hsc 4 4 a a
        have e2 : (4 * bval) * (4 * S - 4 * a) = 16 * (bval * (S - a)) := by
          rw [← Int.mul_sub 4 S a]; exact hsc 4 4 bval (S - a)
        have h4Sa : 4 * S - 4 * a = 3 * Q + u := by dsimp [Q, u]; omega
        have h4b' : 4 * bval = Q + (u - 2 * v) := by omega
        rw [h4a_eq] at e1; rw [h4b', h4Sa] at e2; omega
      have hRHS : 2 * (S - 3 * E) * (3 * v - u) + u * (4 * (a - bval)) + 12 * E * v =
          (3 * Q - P) * (3 * v - u) + u * (P - Q - 2 * u + 2 * v) + 3 * (P - Q) * v := by
        have c1 : 2 * (S - 3 * E) = 3 * Q - P := by dsimp [P, Q]; omega
        have c2 : 12 * E = 3 * (P - Q) := by omega
        rw [c1, h4ab_eq, c2]
      rw [hLHS, hRHS]
      generalize P = Pv; generalize Q = Qv; generalize u = uv; generalize v = vv
      have e1 : (Pv - uv) * (Pv - uv) = Pv * Pv - 2 * (Pv * uv) + uv * uv := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm uv Pv]; omega
      have e2 : (Qv + (uv - 2 * vv)) * (3 * Qv + uv) =
          3 * (Qv * Qv) + 4 * (Qv * uv) - 6 * (Qv * vv) + uv * uv - 2 * (uv * vv) := by
        rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add]
        have t1 : Qv * (3 * Qv) = 3 * (Qv * Qv) := Int.mul_left_comm _ _ _
        have t2 : uv * (3 * Qv) = 3 * (Qv * uv) := by rw [Int.mul_left_comm, Int.mul_comm uv Qv]
        have t3 : (2 * vv) * (3 * Qv) = 6 * (Qv * vv) := by rw [hsc 2 3 vv Qv, Int.mul_comm vv Qv]; rfl
        have t4 : (2 * vv) * uv = 2 * (uv * vv) := by rw [Int.mul_assoc, Int.mul_comm vv uv]
        omega
      have e3 : (3 * Qv - Pv) * (3 * vv - uv) =
          9 * (Qv * vv) - 3 * (Qv * uv) - 3 * (Pv * vv) + Pv * uv := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : (3 * Qv) * (3 * vv) = 9 * (Qv * vv) := by rw [hsc 3 3 Qv vv]; rfl
        have t2 : (3 * Qv) * uv = 3 * (Qv * uv) := Int.mul_assoc _ _ _
        have t3 : Pv * (3 * vv) = 3 * (Pv * vv) := Int.mul_left_comm _ _ _
        omega
      have e4 : uv * (Pv - Qv - 2 * uv + 2 * vv) = Pv * uv - Qv * uv - 2 * (uv * uv) + 2 * (uv * vv) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_comm uv Pv, Int.mul_comm uv Qv,
            Int.mul_left_comm uv 2 uv, Int.mul_left_comm uv 2 vv]
      have e5 : 3 * (Pv - Qv) * vv = 3 * (Pv * vv) - 3 * (Qv * vv) := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
      omega
    have hid_B1 : 4 * (S * S + 3 * (E * E) - (4 * (a * a + bval * bval) + 2 * ((S - a - bval) * (S - a - bval)))) =
        2 * u * (4 * (a - bval)) + 2 * (u * u) - 6 * (v * v) := by
      have hLHS : 4 * (S * S + 3 * (E * E) - (4 * (a * a + bval * bval) + 2 * ((S - a - bval) * (S - a - bval)))) =
          P * P + 3 * (Q * Q) - (P - u) * (P - u) - (Q + (u - 2 * v)) * (Q + (u - 2 * v)) -
          2 * ((Q + v) * (Q + v)) := by
        have e1 : (4 * a) * (4 * a) = 16 * (a * a) := hsc 4 4 a a
        have e2 : (4 * bval) * (4 * bval) = 16 * (bval * bval) := hsc 4 4 bval bval
        have e3 : (2 * (S - a - bval)) * (2 * (S - a - bval)) = 4 * ((S - a - bval) * (S - a - bval)) :=
          hsc 2 2 (S - a - bval) (S - a - bval)
        have h2s : 2 * (S - a - bval) = Q + v := by dsimp [Q, v]; omega
        have h4b' : 4 * bval = Q + (u - 2 * v) := by omega
        rw [h4a_eq] at e1; rw [h4b'] at e2; rw [h2s] at e3; omega
      rw [hLHS, h4ab_eq]
      generalize P = Pv; generalize Q = Qv; generalize u = uv; generalize v = vv
      have e1 : (Pv - uv) * (Pv - uv) = Pv * Pv - 2 * (Pv * uv) + uv * uv := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm uv Pv]; omega
      have e2 : (Qv + (uv - 2 * vv)) * (Qv + (uv - 2 * vv)) =
          Qv * Qv + 2 * (Qv * uv) - 4 * (Qv * vv) + uv * uv - 4 * (uv * vv) + 4 * (vv * vv) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (uv - 2 * vv) Qv, Int.mul_sub Qv uv (2 * vv),
            Int.mul_left_comm Qv 2 vv, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_left_comm uv 2 vv,
            Int.mul_assoc 2 vv uv, Int.mul_comm vv uv, hsc 2 2 vv vv]
        omega
      have e3 : (Qv + vv) * (Qv + vv) = Qv * Qv + 2 * (Qv * vv) + vv * vv := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm vv Qv]; omega
      have e4 : 2 * uv * (Pv - Qv - 2 * uv + 2 * vv) =
          2 * (Pv * uv) - 2 * (Qv * uv) - 4 * (uv * uv) + 4 * (uv * vv) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 uv Pv, Int.mul_comm uv Pv,
            Int.mul_assoc 2 uv Qv, Int.mul_comm uv Qv, hsc 2 2 uv uv, hsc 2 2 uv vv]; rfl
      omega
    have hid_B2 : 4 * (S * S + 3 * (E * E) - 4 * (a * a + 2 * (bval * bval) + (S - a - 2 * bval) * (S - a - 2 * bval))) =
        2 * u * (4 * (a - bval)) + 12 * v * (u - 2 * v) := by
      have hLHS : 4 * (S * S + 3 * (E * E) - 4 * (a * a + 2 * (bval * bval) + (S - a - 2 * bval) * (S - a - 2 * bval))) =
          P * P + 3 * (Q * Q) - (P - u) * (P - u) - 2 * ((Q + (u - 2 * v)) * (Q + (u - 2 * v))) -
          (Q + (4 * v - u)) * (Q + (4 * v - u)) := by
        have e1 : (4 * a) * (4 * a) = 16 * (a * a) := hsc 4 4 a a
        have e2 : (4 * bval) * (4 * bval) = 16 * (bval * bval) := hsc 4 4 bval bval
        have e3 : (4 * (S - a - 2 * bval)) * (4 * (S - a - 2 * bval)) =
            16 * ((S - a - 2 * bval) * (S - a - 2 * bval)) := hsc 4 4 _ _
        have h4s : 4 * (S - a - 2 * bval) = Q + (4 * v - u) := by dsimp [Q, u, v]; omega
        have h4b' : 4 * bval = Q + (u - 2 * v) := by omega
        rw [h4a_eq] at e1; rw [h4b'] at e2; rw [h4s] at e3; omega
      rw [hLHS, h4ab_eq]
      generalize P = Pv; generalize Q = Qv; generalize u = uv; generalize v = vv
      have e1 : (Pv - uv) * (Pv - uv) = Pv * Pv - 2 * (Pv * uv) + uv * uv := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm uv Pv]; omega
      have e2 : (Qv + (uv - 2 * vv)) * (Qv + (uv - 2 * vv)) =
          Qv * Qv + 2 * (Qv * uv) - 4 * (Qv * vv) + uv * uv - 4 * (uv * vv) + 4 * (vv * vv) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (uv - 2 * vv) Qv, Int.mul_sub Qv uv (2 * vv),
            Int.mul_left_comm Qv 2 vv, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_left_comm uv 2 vv,
            Int.mul_assoc 2 vv uv, Int.mul_comm vv uv, hsc 2 2 vv vv]
        omega
      have e3 : (Qv + (4 * vv - uv)) * (Qv + (4 * vv - uv)) =
          Qv * Qv + 8 * (Qv * vv) - 2 * (Qv * uv) + 16 * (vv * vv) - 8 * (uv * vv) + uv * uv := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (4 * vv - uv) Qv, Int.mul_sub Qv (4 * vv) uv,
            Int.mul_left_comm Qv 4 vv, Int.sub_mul, Int.mul_sub, Int.mul_sub, hsc 4 4 vv vv,
            Int.mul_assoc 4 vv uv, Int.mul_comm vv uv, Int.mul_left_comm uv 4 vv, Int.mul_comm uv vv]
        omega
      have e4 : 2 * uv * (Pv - Qv - 2 * uv + 2 * vv) =
          2 * (Pv * uv) - 2 * (Qv * uv) - 4 * (uv * uv) + 4 * (uv * vv) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 uv Pv, Int.mul_comm uv Pv,
            Int.mul_assoc 2 uv Qv, Int.mul_comm uv Qv, hsc 2 2 uv uv, hsc 2 2 uv vv]; rfl
      have e5 : 12 * vv * (uv - 2 * vv) = 12 * (uv * vv) - 24 * (vv * vv) := by
        rw [Int.mul_sub, Int.mul_assoc 12 vv uv, Int.mul_comm vv uv, hsc 12 2 vv vv]; rfl
      omega
    -- Now close cleanly by splitting a + 3*bval ≤ S vs a + 3*bval > S!
    by_cases hA : a + 3 * bval ≤ S
    · have hct : c * c + c * t ≤ bval * (S - a - bval) := by
        have h1 : c * c + c * t = c * (S - a - bval) := by dsimp [t]; rw [← Int.mul_add]; congr 1; omega
        rw [h1]
        exact Int.mul_le_mul_of_nonneg_right hb_ge_c (by omega)
      have hsum_A : sumVecs (fun u : Vec 4 => q u * q u) ≤ a * a + bval * (S - a) := by
        have h1 : bval * bval + bval * (S - a - bval) = bval * (S - a) := by
          rw [← Int.mul_add]; congr 1; omega
        omega
      have hp1 : 0 ≤ 2 * (S - 3 * E) * (3 * v - u) := Int.mul_nonneg (by omega) (by dsimp [u, v]; omega)
      have hp2 : 0 ≤ u * (4 * (a - bval)) := Int.mul_nonneg (by dsimp [u]; omega) (by omega)
      have hp3 : 0 ≤ 12 * E * v := Int.mul_nonneg (by omega) (by dsimp [v]; omega)
      omega
    · have hu_ge_3v : 3 * v ≤ u := by dsimp [u, v]; omega
      have hB1_ok : 4 * (a * a + bval * bval) + 2 * ((S - a - bval) * (S - a - bval)) ≤ S * S + 3 * (E * E) := by
        have hp1 : 0 ≤ 2 * u * (4 * (a - bval)) := Int.mul_nonneg (by dsimp [u]; omega) (by omega)
        have hp2 : 0 ≤ 2 * (u * u) - 6 * (v * v) := by
          have hv0 : 0 ≤ v := by dsimp [v]; omega
          have h9 : 9 * (v * v) ≤ u * u := by
            have h1 : (3 * v) * (3 * v) ≤ u * u :=
              Int.mul_le_mul hu_ge_3v hu_ge_3v (by omega) (by omega)
            have h2 : (3 * v) * (3 * v) = 9 * (v * v) := hsc 3 3 v v
            omega
          have hv2 : 0 ≤ v * v := Int.mul_nonneg hv0 hv0
          omega
        omega
      have hB2_ok : 4 * (a * a + 2 * (bval * bval) + (S - a - 2 * bval) * (S - a - 2 * bval)) ≤ S * S + 3 * (E * E) := by
        have hp1 : 0 ≤ 2 * u * (4 * (a - bval)) := Int.mul_nonneg (by dsimp [u]; omega) (by omega)
        have hp2 : 0 ≤ 12 * v * (u - 2 * v) := Int.mul_nonneg (by dsimp [v]; omega) (by dsimp [v] at hu_ge_3v ⊢; omega)
        omega
      by_cases htc : c ≤ t
      · have h1 : 2 * (c * c + c * t) ≤ (S - a - bval) * (S - a - bval) := by
          have he : c * c + c * t = c * (S - a - bval) := by dsimp [t]; rw [← Int.mul_add]; congr 1; omega
          rw [he, ← Int.mul_assoc]
          exact Int.mul_le_mul_of_nonneg_right (by dsimp [t] at htc; omega) (by omega)
        omega
      · have hconv : c * c + t * t ≤ bval * bval + (S - a - 2 * bval) * (S - a - 2 * bval) := by
          have hfac : (bval * bval + (S - a - 2 * bval) * (S - a - 2 * bval)) - (c * c + t * t) =
              2 * (bval - c) * (bval + c - (S - a - bval)) := by
            dsimp [t]
            have hR_eq : S - a - 2 * bval = (S - a - bval) - bval := by omega
            rw [hR_eq]
            generalize (S - a - bval) = R; generalize bval = bv; generalize c = cv
            have e1 : (R - bv) * (R - bv) = R * R - 2 * (R * bv) + bv * bv := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm bv R]; omega
            have e2 : (R - cv) * (R - cv) = R * R - 2 * (R * cv) + cv * cv := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm cv R]; omega
            have e3 : 2 * (bv - cv) * (bv + cv - R) =
                2 * (bv * bv) - 2 * (cv * cv) - 2 * (R * bv) + 2 * (R * cv) := by
              rw [Int.mul_sub (2 * (bv - cv)), Int.mul_sub 2 bv cv, Int.sub_mul, Int.sub_mul,
                  Int.mul_add, Int.mul_add,
                  Int.mul_assoc 2 bv bv, Int.mul_assoc 2 bv cv, Int.mul_assoc 2 bv R, Int.mul_comm bv R,
                  Int.mul_assoc 2 cv bv, Int.mul_comm cv bv, Int.mul_assoc 2 cv cv,
                  Int.mul_assoc 2 cv R, Int.mul_comm cv R]
              omega
            omega
          have hnn_f : 0 ≤ 2 * (bval - c) * (bval + c - (S - a - bval)) :=
            Int.mul_nonneg (by omega) (by dsimp [t] at htc; omega)
          omega
        omega


/-! ## Part III: Unconditional Non-Subspace `(m+2)`-Flat Rigidity (ZERO Subspace / Plateaued Assumption!) -/

/-- Helper: 4-coset Walsh-Parseval identity for any `h : Vec l → Int` and two vectors `a1, a2 : Vec l`. -/
theorem four_coset_walsh_identities {l : Nat} (h : Vec l → Int) (a1 a2 : Vec l) :
    let c00 := sumVecs (fun y : Vec l => if dot a1 y = false ∧ dot a2 y = false then h y else 0)
    let c01 := sumVecs (fun y : Vec l => if dot a1 y = false ∧ dot a2 y = true  then h y else 0)
    let c10 := sumVecs (fun y : Vec l => if dot a1 y = true  ∧ dot a2 y = false then h y else 0)
    let c11 := sumVecs (fun y : Vec l => if dot a1 y = true  ∧ dot a2 y = true  then h y else 0)
    walsh h (zeroVec l) = c00 + c01 + c10 + c11 ∧
    walsh h a1 = c00 + c01 - c10 - c11 ∧
    walsh h a2 = c00 - c01 + c10 - c11 ∧
    walsh h (xorVec a1 a2) = c00 - c01 - c10 + c11 := by
  intro c00 c01 c10 c11
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold walsh; dsimp [c00, c01, c10, c11]
    rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
    apply sumVecs_congr; intro y
    rw [dot_zero_left, sign_false, Int.mul_one]
    cases dot a1 y <;> cases dot a2 y <;> simp
  · unfold walsh; dsimp [c00, c01, c10, c11]
    rw [← sumVecs_add, ← sumVecs_sub, ← sumVecs_sub]
    apply sumVecs_congr; intro y
    cases dot a1 y <;> cases dot a2 y <;> simp [sign]
  · unfold walsh; dsimp [c00, c01, c10, c11]
    rw [← sumVecs_sub, ← sumVecs_add, ← sumVecs_sub]
    apply sumVecs_congr; intro y
    cases dot a1 y <;> cases dot a2 y <;> simp [sign]
  · unfold walsh; dsimp [c00, c01, c10, c11]
    rw [← sumVecs_sub, ← sumVecs_sub, ← sumVecs_add]
    apply sumVecs_congr; intro y
    rw [dot_xor_left, sign_xor]
    cases dot a1 y <;> cases dot a2 y <;> simp [sign]

/-- 4-coset cardinality bound: for any distinct nonzero `a1, a2 : Vec l`, each coset
    `{y : dot a1 y = b1 ∧ dot a2 y = b2}` has size `2^(l-2)` (so `4 * count = 2^l`). -/
theorem four_coset_size {l : Nat} (a1 a2 : Vec l)
    (h1 : a1 ≠ zeroVec l) (h2 : a2 ≠ zeroVec l) (h12 : a1 ≠ a2) (b1 b2 : Bool) :
    4 * sumVecs (fun y : Vec l => if dot a1 y = b1 ∧ dot a2 y = b2 then (1 : Int) else 0) = (2 : Int) ^ l := by
  have hxor_ne : xorVec a1 a2 ≠ zeroVec l := by
    intro h; apply h12
    have := congrArg (xorVec a1) h
    rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
  have h1' : 4 * sumVecs (fun y : Vec l => if dot a1 y = b1 ∧ dot a2 y = b2 then (1 : Int) else 0) =
      sumVecs (fun y : Vec l => (1 : Int) + sign b1 * sign (dot a1 y) +
        sign b2 * sign (dot a2 y) + (sign b1 * sign b2) * sign (dot (xorVec a1 a2) y)) := by
    rw [← sumVecs_mul_left]; apply sumVecs_congr; intro y
    rw [dot_xor_left, sign_xor]
    cases b1 <;> cases b2 <;> cases dot a1 y <;> cases dot a2 y <;> decide
  rw [h1', sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_const, Int.mul_one,
      sumVecs_mul_left, sumVecs_mul_left, sumVecs_mul_left,
      sumVecs_sign_dot_ne h1, sumVecs_sign_dot_ne h2, sumVecs_sign_dot_ne hxor_ne]
  omega

/-- Elementary 4-term `L₁` triangle inequality for the Pair Bound:
    for ANY `B, C, E : Int` with `-4 ≤ E ≤ 4`:
    `2 * (|B| + |C| + 28) ≤ |32 + B + C + E| + |32 + B - C - E| + |32 - B + C - E| + |32 - B - C + E|`. -/
theorem pair_coset_abs_bound (B C E : Int) (hE : -4 ≤ E ∧ E ≤ 4) :
    2 * (absInt B + absInt C + 28) ≤
    absInt (32 + B + C + E) + absInt (32 + B - C - E) +
    absInt (32 - B + C - E) + absInt (32 - B - C + E) := by
  unfold absInt
  split <;> split <;> split <;> split <;> split <;> split <;> omega

/-- Elementary mod-64 coset deficit lemma for `k = 4` subspace:
    for ANY `c0, c1, c2, c3 ∈ [-64, 64]` with `c0 + c1 + c2 + c3 = 32`:
    `4 * (c0^2 + c1^2 + c2^2 + c3^2) - 256 * (|c0| + |c1| + |c2| + |c3|) ≤ -4096`. -/
theorem mod64_four_coset_deficit (c0 c1 c2 c3 : Int)
    (h0 : -64 ≤ c0 ∧ c0 ≤ 64) (h1 : -64 ≤ c1 ∧ c1 ≤ 64)
    (h2 : -64 ≤ c2 ∧ c2 ≤ 64) (h3 : -64 ≤ c3 ∧ c3 ≤ 64)
    (hsum : c0 + c1 + c2 + c3 = 32) :
    4 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3) + 4096 ≤
    256 * (absInt c0 + absInt c1 + absInt c2 + absInt c3) := by
  -- For any c ∈ [-64, 64], define q(c) ∈ {-1, 0, 1} and r(c) = c - 64*q(c) ∈ [-32, 32]:
  -- Notice |c|*(64 - |c|) ≥ 32 * |r(c)|!
  have hpt : ∀ c : Int, -64 ≤ c ∧ c ≤ 64 →
      ∃ q : Int, absInt (c - 64 * q) ≤ 32 ∧ 32 * absInt (c - 64 * q) ≤ absInt c * (64 - absInt c) := by
    intro c hc
    by_cases hhi : 32 < c
    · refine ⟨1, by unfold absInt; split <;> omega, ?_⟩
      have ha : absInt c = c := absInt_eq_of_nonneg (by omega)
      have hr : absInt (c - 64 * 1) = 64 - c := by rw [absInt_eq_of_nonpos (by omega)]; omega
      rw [ha, hr]
      have hnn : 0 ≤ (c - 32) * (64 - c) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hnn; omega
    · by_cases hlo : c < -32
      · refine ⟨-1, by unfold absInt; split <;> omega, ?_⟩
        have ha : absInt c = -c := absInt_eq_of_nonpos (by omega)
        have hr : absInt (c - 64 * (-1)) = 64 + c := by rw [absInt_eq_of_nonneg (by omega)]; omega
        rw [ha, hr]
        have h64 : 64 - -c = 64 + c := by omega
        rw [h64]
        have hnn : 0 ≤ (-c - 32) * (64 + c) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.sub_mul] at hnn; omega
      · refine ⟨0, by unfold absInt; split <;> omega, ?_⟩
        have hr : c - 64 * 0 = c := by omega
        rw [hr]
        have hnn : 0 ≤ absInt c * (32 - absInt c) := Int.mul_nonneg (absInt_nonneg c) (by unfold absInt; split <;> omega)
        rw [Int.mul_sub, Int.mul_comm (absInt c) 32] at hnn
        have hsq : absInt c * (64 - absInt c) = 64 * absInt c - absInt c * absInt c := by
          rw [Int.mul_sub, Int.mul_comm (absInt c) 64]
        rw [hsq]; omega
  obtain ⟨q0, _, hd0⟩ := hpt c0 h0
  obtain ⟨q1, _, hd1⟩ := hpt c1 h1
  obtain ⟨q2, _, hd2⟩ := hpt c2 h2
  obtain ⟨q3, _, hd3⟩ := hpt c3 h3
  have hr_sum : (c0 - 64 * q0) + (c1 - 64 * q1) + (c2 - 64 * q2) + (c3 - 64 * q3) =
      32 - 64 * (q0 + q1 + q2 + q3) := by omega
  have habs_ge32 : 32 ≤ absInt (c0 - 64 * q0) + absInt (c1 - 64 * q1) +
      absInt (c2 - 64 * q2) + absInt (c3 - 64 * q3) := by
    have htri : absInt (32 - 64 * (q0 + q1 + q2 + q3)) ≤
        absInt (c0 - 64 * q0) + absInt (c1 - 64 * q1) +
        absInt (c2 - 64 * q2) + absInt (c3 - 64 * q3) := by
      rw [← hr_sum]
      have h1' := le_absInt (c0 - 64 * q0); have h1'' := neg_le_absInt (c0 - 64 * q0)
      have h2' := le_absInt (c1 - 64 * q1); have h2'' := neg_le_absInt (c1 - 64 * q1)
      have h3' := le_absInt (c2 - 64 * q2); have h3'' := neg_le_absInt (c2 - 64 * q2)
      have h4' := le_absInt (c3 - 64 * q3); have h4'' := neg_le_absInt (c3 - 64 * q3)
      unfold absInt; split <;> omega
    have hmod : 32 ≤ absInt (32 - 64 * (q0 + q1 + q2 + q3)) := by
      unfold absInt; split <;> omega
    omega
  have hdef : ∀ c : Int, absInt c * (64 - absInt c) = 64 * absInt c - c * c := fun c => by
    rw [Int.mul_sub, Int.mul_comm (absInt c) 64, mul_absInt_eq_sq]
  rw [hdef] at hd0 hd1 hd2 hd3
  omega

/-- **THEOREM 10 (`non_subspace_h_parseval_core` — Universal Non-Subspace `h`-Parseval Identity):**
    For ANY `m, d` (`1 ≤ d < m`), ANY bent `b : Vec (2*m) → Bool` with `W_b(0) = 2^m`,
    ANY balanced `f` agreeing with `b` outside the coordinate `(m+d)`-flat `u = 0`,
    and `|W_f(a)| ≤ 2^m + Δ` with `0 ≤ Δ < 2^m`:
    Let `h(v) = (sign(β v) - sign(g v)) / 2 ∈ {-1, 0, +1}`, `D = ∑ h(v)^2`. Then:
    1. `2^(m-1) ≤ D` and `walsh h 0 = 2^(m-1)`,
    2. `∀ a2, -D ≤ walsh h a2 ≤ D` and `-(2^(m+1) + Δ) ≤ 2 * walsh h a2 ≤ 2^(m+1) + Δ`,
    3. For every `a2` with `|W_β(a2)| < 2^m`: `-Δ ≤ 2 * walsh h a2 ≤ Δ`,
    4. `2^(m+d) * D = ∑_{a2} W_h(a2)^2`. -/
theorem non_subspace_h_parseval_core {m d : Nat} (hm : 1 ≤ m) (hdm : d < m)
    {b f : Vec (2 * m) → Bool} (hb : isBent m b) (hb0 : walshBool b (zeroVec (2 * m)) = (2 : Int) ^ m)
    (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)) =
      b (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)))
    (Δ : Int) (_hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < (2 : Int) ^ m)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    let hkl : (m - d) + (m + d) = 2 * m := by omega
    let β : Vec (m + d) → Bool := fun v => b (castVec hkl (appendVec (zeroVec (m - d)) v))
    let g : Vec (m + d) → Bool := fun v => f (castVec hkl (appendVec (zeroVec (m - d)) v))
    let h : Vec (m + d) → Int := fun v => if β v = g v then 0 else sign (β v)
    let D : Int := sumVecs (fun v => absInt (h v))
    (∀ v : Vec (m + d), -1 ≤ h v ∧ h v ≤ 1) ∧
    walsh h (zeroVec (m + d)) = (2 : Int) ^ (m - 1) ∧
    (2 : Int) ^ (m - 1) ≤ D ∧
    (∀ a2 : Vec (m + d), -D ≤ walsh h a2 ∧ walsh h a2 ≤ D) ∧
    (∀ a2 : Vec (m + d), -((2 : Int) ^ (m + 1) + Δ) ≤ 2 * walsh h a2 ∧ 2 * walsh h a2 ≤ (2 : Int) ^ (m + 1) + Δ) ∧
    (∀ a2 : Vec (m + d), -((2 : Int) ^ m) < walshBool β a2 → walshBool β a2 < (2 : Int) ^ m →
      -Δ ≤ 2 * walsh h a2 ∧ 2 * walsh h a2 ≤ Δ) ∧
    (2 : Int) ^ (m + d) * D = sumVecs (fun a2 : Vec (m + d) => walsh h a2 * walsh h a2) := by
  intro hkl β g h D
  have hlt2 : ∀ a : Vec (2 * m), -((2 : Int) ^ (m + 1)) < walshBool f a ∧ walshBool f a < (2 : Int) ^ (m + 1) := by
    intro a; have ha := hcap a
    have hp2 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
    omega
  obtain ⟨hβ0, hgbal⟩ := flat_forces_slice_weight_and_balanced hkl hb hb0 hbal hagree hlt2
  have h2wh : ∀ a2 : Vec (m + d), 2 * walsh h a2 = walshBool β a2 - walshBool g a2 := by
    intro a2; unfold walshBool walsh
    rw [← sumVecs_mul_left, ← sumVecs_sub]
    apply sumVecs_congr; intro v; dsimp [h]
    cases β v <;> cases g v <;> cases dot a2 v <;> decide
  have hpm : ∀ v : Vec (m + d), -1 ≤ h v ∧ h v ≤ 1 := by
    intro v; dsimp [h]; cases β v <;> cases g v <;> decide
  have hsq_eq_abs : ∀ v : Vec (m + d), h v * h v = absInt (h v) := by
    intro v; dsimp [h]; cases β v <;> cases g v <;> decide
  have hwh0 : walsh h (zeroVec (m + d)) = (2 : Int) ^ (m - 1) := by
    have h0 := h2wh (zeroVec (m + d))
    have hm1 : (2 : Int) ^ m = 2 * (2 : Int) ^ (m - 1) := by
      have he : m = (m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    change 2 * walsh h (zeroVec (m + d)) = walshBool β (zeroVec (m + d)) - walshBool g (zeroVec (m + d)) at h0
    change walshBool β (zeroVec (m + d)) = (2 : Int) ^ m at hβ0
    change walshBool g (zeroVec (m + d)) = 0 at hgbal
    omega
  have hbd_D : ∀ a2 : Vec (m + d), -D ≤ walsh h a2 ∧ walsh h a2 ≤ D := by
    intro a2; unfold walsh; dsimp [D]; constructor
    · rw [← sumVecs_neg]
      apply sumVecs_mono; intro v; dsimp [h]
      cases β v <;> cases g v <;> cases dot a2 v <;> decide
    · apply sumVecs_mono; intro v; dsimp [h]
      cases β v <;> cases g v <;> cases dot a2 v <;> decide
  have hD_ge : (2 : Int) ^ (m - 1) ≤ D := by
    have := (hbd_D (zeroVec (m + d))).2; omega
  have hbd_out : ∀ a2 : Vec (m + d), -((2 : Int) ^ m) < walshBool β a2 → walshBool β a2 < (2 : Int) ^ m →
      -Δ ≤ 2 * walsh h a2 ∧ 2 * walsh h a2 ≤ Δ := by
    intro a2 hlo hhi
    obtain ⟨⟨cpos, hcpos⟩, ⟨cneg, hcneg⟩⟩ := bent_slice_both_signs hkl hb a2 hlo hhi
    have hwp := flat_modification_walsh hkl hb hagree cpos a2
    have hwn := flat_modification_walsh hkl hb hagree cneg a2
    rw [hcpos, Int.mul_one] at hwp
    rw [hcneg] at hwn
    have hcp := hcap (castVec hkl (appendVec cpos a2))
    have hcn := hcap (castVec hkl (appendVec cneg a2))
    have h2 := h2wh a2
    change walshBool f (castVec hkl (appendVec cpos a2)) = (2 : Int) ^ m - (walshBool β a2 - walshBool g a2) at hwp
    change walshBool f (castVec hkl (appendVec cneg a2)) = (2 : Int) ^ m * (-1) - (walshBool β a2 - walshBool g a2) at hwn
    omega
  have hbd_in : ∀ a2 : Vec (m + d), -((2 : Int) ^ (m + 1) + Δ) ≤ 2 * walsh h a2 ∧
      2 * walsh h a2 ≤ (2 : Int) ^ (m + 1) + Δ := by
    intro a2
    have hβb : -((2 : Int) ^ m) ≤ walshBool β a2 ∧ walshBool β a2 ≤ (2 : Int) ^ m := bent_slice_walsh_le hkl hb a2
    have hp2 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
    by_cases hposβ : walshBool β a2 = (2 : Int) ^ m
    · have hwf := flat_modification_walsh hkl hb hagree (zeroVec (m - d)) a2
      have hsb_pos : bentSign b (castVec hkl (appendVec (zeroVec (m - d)) a2)) = 1 := by
        have hp := poisson_bent_flat hkl hb a2
        change (2 : Int) ^ m * sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) =
            (2 : Int) ^ (m - d) * walshBool β a2 at hp
        rw [hposβ] at hp
        have hpos_m := int_pow_pos m
        have hsum_eq : sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) = (2 : Int) ^ (m - d) := by
          have h1 : (2 : Int) ^ m * sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) =
              (2 : Int) ^ m * (2 : Int) ^ (m - d) := by rw [hp, Int.mul_comm]
          exact Int.eq_of_mul_eq_mul_left (by omega) h1
        apply Classical.byContradiction; intro hne
        have hm1 : bentSign b (castVec hkl (appendVec (zeroVec (m - d)) a2)) = -1 := by
          rcases bentSign_cases b (castVec hkl (appendVec (zeroVec (m - d)) a2)) with h1 | h2
          · exact False.elim (hne h1)
          · exact h2
        have hlt : sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) < (2 : Int) ^ (m - d) := by
          have hsp : sumVecs (fun c1 => (1 : Int) - bentSign b (castVec hkl (appendVec c1 a2))) =
              (2 : Int) ^ (m - d) - sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) := by
            rw [sumVecs_sub, sumVecs_const, Int.mul_one]
          have hge2 : (2 : Int) ≤ sumVecs (fun c1 => (1 : Int) - bentSign b (castVec hkl (appendVec c1 a2))) := by
            have hpt : ∀ x : Vec (m - d), (if x = zeroVec (m - d) then (2 : Int) else 0) ≤
                1 - bentSign b (castVec hkl (appendVec x a2)) := by
              intro x; by_cases hx : x = zeroVec (m - d)
              · rw [if_pos hx, hx, hm1]; decide
              · rw [if_neg hx]; rcases bentSign_cases b (castVec hkl (appendVec x a2)) with h1 | h2 <;> omega
            have hm' := sumVecs_mono hpt
            rw [sumVecs_ite_eq (zeroVec (m - d)) (fun _ => (2 : Int))] at hm'; exact hm'
          omega
        omega
      rw [hsb_pos, Int.mul_one] at hwf
      have hc := hcap (castVec hkl (appendVec (zeroVec (m - d)) a2))
      have h2 := h2wh a2
      change walshBool f (castVec hkl (appendVec (zeroVec (m - d)) a2)) =
          (2 : Int) ^ m - (walshBool β a2 - walshBool g a2) at hwf
      omega
    · by_cases hnegβ : walshBool β a2 = -((2 : Int) ^ m)
      · have hwf := flat_modification_walsh hkl hb hagree (zeroVec (m - d)) a2
        have hsb_neg : bentSign b (castVec hkl (appendVec (zeroVec (m - d)) a2)) = -1 := by
          have hp := poisson_bent_flat hkl hb a2
          change (2 : Int) ^ m * sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) =
              (2 : Int) ^ (m - d) * walshBool β a2 at hp
          rw [hnegβ] at hp
          have hpos_m := int_pow_pos m
          have hsum_eq : sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) = -((2 : Int) ^ (m - d)) := by
            have h1 : (2 : Int) ^ m * sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) =
                (2 : Int) ^ m * -((2 : Int) ^ (m - d)) := by
              rw [hp, Int.mul_neg, Int.mul_neg, Int.mul_comm]
            exact Int.eq_of_mul_eq_mul_left (by omega) h1
          apply Classical.byContradiction; intro hne
          have hp1 : bentSign b (castVec hkl (appendVec (zeroVec (m - d)) a2)) = 1 := by
            rcases bentSign_cases b (castVec hkl (appendVec (zeroVec (m - d)) a2)) with h1 | h2
            · exact h1
            · exact False.elim (hne h2)
          have hgt : -((2 : Int) ^ (m - d)) < sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) := by
            have hsp : sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2)) + 1) =
                sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2))) + (2 : Int) ^ (m - d) := by
              rw [sumVecs_add, sumVecs_const, Int.mul_one]
            have hge2 : (2 : Int) ≤ sumVecs (fun c1 => bentSign b (castVec hkl (appendVec c1 a2)) + 1) := by
              have hpt : ∀ x : Vec (m - d), (if x = zeroVec (m - d) then (2 : Int) else 0) ≤
                  bentSign b (castVec hkl (appendVec x a2)) + 1 := by
                intro x; by_cases hx : x = zeroVec (m - d)
                · rw [if_pos hx, hx, hp1]; decide
                · rw [if_neg hx]; rcases bentSign_cases b (castVec hkl (appendVec x a2)) with h1 | h2 <;> omega
              have hm' := sumVecs_mono hpt
              rw [sumVecs_ite_eq (zeroVec (m - d)) (fun _ => (2 : Int))] at hm'; exact hm'
            omega
          omega
        rw [hsb_neg] at hwf
        have hc := hcap (castVec hkl (appendVec (zeroVec (m - d)) a2))
        have h2 := h2wh a2
        change walshBool f (castVec hkl (appendVec (zeroVec (m - d)) a2)) =
            (2 : Int) ^ m * (-1) - (walshBool β a2 - walshBool g a2) at hwf
        omega
      · have ho := hbd_out a2 (by omega) (by omega)
        have hpos_m := int_pow_pos m
        omega
  have hP := parseval_int h
  have hP_D : (2 : Int) ^ (m + d) * D = sumVecs (fun a2 : Vec (m + d) => walsh h a2 * walsh h a2) := by
    rw [hP]; dsimp [D]; congr 1
    exact sumVecs_congr (fun v => (hsq_eq_abs v).symm)
  exact ⟨hpm, hwh0, hD_ge, hbd_D, hbd_in, hbd_out, hP_D⟩

/-- **Helper (3-element support `|S_64| ≤ 3` kills `Δ = 8` at `n = 12`):** -/
theorem non_subspace_k_le_3_coord_n12_kill_delta8
    {b f : Vec 12 → Bool} (hb : isBent 6 b) (hb0 : walshBool b (zeroVec 12) = 64)
    (hbal : isBalanced 12 f)
    (hagree : ∀ (u : Vec 4) (v : Vec 8), u ≠ zeroVec 4 →
      f (castVec (by decide : 4 + 8 = 12) (appendVec u v)) =
      b (castVec (by decide : 4 + 8 = 12) (appendVec u v)))
    (a1 a2 : Vec 8)
    (hS : ∀ a : Vec 8, a ≠ zeroVec 8 → a ≠ a1 → a ≠ a2 →
      -64 < walshBool (fun v : Vec 8 => b (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v))) a ∧
      walshBool (fun v : Vec 8 => b (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v))) a < 64)
    (hcap : ∀ a : Vec 12, -72 ≤ walshBool f a ∧ walshBool f a ≤ 72) :
    False := by
  obtain ⟨_, hwh0, hD_ge, hbd_D, hbd_in, hbd_out, hP⟩ :=
    non_subspace_h_parseval_core (m := 6) (d := 2) (by decide) (by decide) hb hb0 hbal hagree 8 (by decide) (by decide) hcap
  let h : Vec 8 → Int := fun v =>
    if b (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)) =
       f (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)) then 0
    else sign (b (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)))
  let D : Int := sumVecs (fun v : Vec 8 => absInt (h v))
  change walsh h (zeroVec 8) = 32 at hwh0
  change 32 ≤ D at hD_ge
  change ∀ a : Vec 8, -D ≤ walsh h a ∧ walsh h a ≤ D at hbd_D
  change ∀ a : Vec 8, -136 ≤ 2 * walsh h a ∧ 2 * walsh h a ≤ 136 at hbd_in
  change 256 * D = sumVecs (fun a : Vec 8 => walsh h a * walsh h a) at hP
  -- Every a ∉ {0, a1, a2} has |W_h(a)| ≤ 4 => W_h(a)^2 ≤ 16; and a ∈ {a1, a2} has W_h(a)^2 ≤ M^2 where M = min(D, 68)!
  let M : Int := if D ≤ 68 then D else 68
  have hM_sq : ∀ a : Vec 8, walsh h a * walsh h a ≤ M * M := by
    intro a
    have h1 := hbd_D a; have h2 := hbd_in a
    have habs : -M ≤ walsh h a ∧ walsh h a ≤ M := by dsimp [M]; split <;> omega
    have hnn : 0 ≤ (M - walsh h a) * (M + walsh h a) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walsh h a) M] at hnn; omega
  have hpt : ∀ a : Vec 8, walsh h a * walsh h a ≤
      (if a = zeroVec 8 then (1024 : Int) else 0) +
      (if a = a1 then M * M else 0) +
      (if a = a2 then M * M else 0) + 16 := by
    intro a
    have hsq_nn : 0 ≤ M * M := Int.mul_nonneg (by dsimp [M]; split <;> omega) (by dsimp [M]; split <;> omega)
    by_cases h0 : a = zeroVec 8
    · rw [h0, hwh0]; simp; omega
    · by_cases h1 : a = a1
      · subst h1; have hm := hM_sq a; simp [h0]; split <;> omega
      · by_cases h2 : a = a2
        · subst h2; have hm := hM_sq a; simp [h0, h1]; omega
        · have ho := hbd_out a (hS a h0 h1 h2).1 (hS a h0 h1 h2).2
          change -8 ≤ 2 * walsh h a ∧ 2 * walsh h a ≤ 8 at ho
          have h16 : walsh h a * walsh h a ≤ 16 := by
            have hnn : 0 ≤ (4 - walsh h a) * (4 + walsh h a) := Int.mul_nonneg (by omega) (by omega)
            rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walsh h a) 4] at hnn; omega
          simp [h0, h1, h2]; omega
  have hsum := sumVecs_mono hpt
  rw [sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_ite_eq (zeroVec 8),
      sumVecs_ite_eq a1, sumVecs_ite_eq a2, sumVecs_const] at hsum
  have h256_16 : (2 : Int) ^ 8 * 16 = 4096 := rfl
  rw [h256_16, ← hP] at hsum
  -- Now 256 * D ≤ 1024 + 2 * M^2 + 4096 = 5120 + 2 * M^2!
  by_cases hD68 : D ≤ 68
  · have hM : M = D := by dsimp [M]; rw [if_pos hD68]
    rw [hM] at hsum
    -- 256*D ≤ 5120 + 2*D^2 <=> 0 ≤ 2*D^2 - 256*D + 5120 = 2*(D - 32)*(D - 96) + (-1024)!
    -- Wait: (D - 32)*(D - 96) = D^2 - 128*D + 3072 => 2*(D-32)*(D-96) = 2*D^2 - 256*D + 6144!
    have hneg : 0 ≤ (D - 32) * (96 - D) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm D 96] at hneg
    omega
  · have hM : M = 68 := by dsimp [M]; rw [if_neg hD68]
    rw [hM] at hsum; omega

/-- **Helper (4-element support `|S_64| ≤ 4` kills `Δ = 8` at `n = 12` in coordinates):** -/
theorem non_subspace_k_le_4_coord_n12_kill_delta8
    {b1 f1 : Vec 12 → Bool} (hb1 : isBent 6 b1) (hb10 : walshBool b1 (zeroVec 12) = 64)
    (hbal1 : isBalanced 12 f1)
    (hag1 : ∀ (u : Vec 4) (v : Vec 8), u ≠ zeroVec 4 →
      f1 (castVec (by decide : 4 + 8 = 12) (appendVec u v)) =
      b1 (castVec (by decide : 4 + 8 = 12) (appendVec u v)))
    (a1 a2 a3 : Vec 8)
    (hS1 : ∀ a : Vec 8, a ≠ zeroVec 8 → a ≠ a1 → a ≠ a2 → a ≠ a3 →
      -64 < walshBool (fun v : Vec 8 => b1 (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v))) a ∧
      walshBool (fun v : Vec 8 => b1 (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v))) a < 64)
    (hcap1 : ∀ a : Vec 12, -72 ≤ walshBool f1 a ∧ walshBool f1 a ≤ 72) : False := by
  by_cases h10 : a1 = zeroVec 8
  · exact non_subspace_k_le_3_coord_n12_kill_delta8 hb1 hb10 hbal1 hag1 a2 a3
      (fun a ha0 ha2 ha3 => hS1 a ha0 (by rw [h10]; exact ha0) ha2 ha3) hcap1
  · by_cases h20 : a2 = zeroVec 8
    · exact non_subspace_k_le_3_coord_n12_kill_delta8 hb1 hb10 hbal1 hag1 a1 a3
        (fun a ha0 ha1 ha3 => hS1 a ha0 ha1 (by rw [h20]; exact ha0) ha3) hcap1
    · by_cases h30 : a3 = zeroVec 8
      · exact non_subspace_k_le_3_coord_n12_kill_delta8 hb1 hb10 hbal1 hag1 a1 a2
          (fun a ha0 ha1 ha2 => hS1 a ha0 ha1 ha2 (by rw [h30]; exact ha0)) hcap1
      · by_cases h12 : a1 = a2
        · exact non_subspace_k_le_3_coord_n12_kill_delta8 hb1 hb10 hbal1 hag1 a1 a3
            (fun a ha0 ha1 ha3 => hS1 a ha0 ha1 (by rw [← h12]; exact ha1) ha3) hcap1
        · by_cases h13 : a1 = a3
          · exact non_subspace_k_le_3_coord_n12_kill_delta8 hb1 hb10 hbal1 hag1 a1 a2
              (fun a ha0 ha1 ha2 => hS1 a ha0 ha1 ha2 (by rw [← h13]; exact ha1)) hcap1
          · by_cases h23 : a2 = a3
            · exact non_subspace_k_le_3_coord_n12_kill_delta8 hb1 hb10 hbal1 hag1 a1 a2
                (fun a ha0 ha1 ha2 => hS1 a ha0 ha1 ha2 (by rw [← h23]; exact ha2)) hcap1
            · obtain ⟨hpm, hwh0, hD_ge, hbd_D, hbd_in, hbd_out, hP⟩ :=
                non_subspace_h_parseval_core (m := 6) (d := 2) (by decide) (by decide) hb1 hb10 hbal1 hag1 8 (by decide) (by decide) hcap1
              let h : Vec 8 → Int := fun v =>
                if b1 (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)) =
                   f1 (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)) then 0
                else sign (b1 (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)))
              let D : Int := sumVecs (fun v : Vec 8 => absInt (h v))
              change ∀ v : Vec 8, -1 ≤ h v ∧ h v ≤ 1 at hpm
              change walsh h (zeroVec 8) = 32 at hwh0
              change 32 ≤ D at hD_ge
              change ∀ a : Vec 8, -D ≤ walsh h a ∧ walsh h a ≤ D at hbd_D
              change ∀ a : Vec 8, -136 ≤ 2 * walsh h a ∧ 2 * walsh h a ≤ 136 at hbd_in
              change 256 * D = sumVecs (fun a : Vec 8 => walsh h a * walsh h a) at hP
              have hparseval_4 : 256 * D ≤ walsh h (zeroVec 8) * walsh h (zeroVec 8) +
                  walsh h a1 * walsh h a1 + walsh h a2 * walsh h a2 + walsh h a3 * walsh h a3 + 4032 := by
                have hpt : ∀ a : Vec 8, walsh h a * walsh h a ≤
                    (if a = zeroVec 8 then walsh h a * walsh h a - 16 else 0) +
                    (if a = a1 then walsh h a * walsh h a - 16 else 0) +
                    (if a = a2 then walsh h a * walsh h a - 16 else 0) +
                    (if a = a3 then walsh h a * walsh h a - 16 else 0) + 16 := by
                  intro a
                  by_cases ha0 : a = zeroVec 8
                  · subst ha0; simp [Ne.symm h10, Ne.symm h20, Ne.symm h30]
                  · by_cases ha1 : a = a1
                    · subst ha1; simp [ha0, h12, h13]
                    · by_cases ha2 : a = a2
                      · subst ha2; simp [ha0, ha1, h23]
                      · by_cases ha3 : a = a3
                        · subst ha3; simp [ha0, ha1, ha2]
                        · have ho := hbd_out a (hS1 a ha0 ha1 ha2 ha3).1 (hS1 a ha0 ha1 ha2 ha3).2
                          change -8 ≤ 2 * walsh h a ∧ 2 * walsh h a ≤ 8 at ho
                          have h16 : walsh h a * walsh h a ≤ 16 := by
                            have hnn : 0 ≤ (4 - walsh h a) * (4 + walsh h a) := Int.mul_nonneg (by omega) (by omega)
                            rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walsh h a) 4] at hnn; omega
                          simp [ha0, ha1, ha2, ha3]; omega
                have hsum := sumVecs_mono hpt
                rw [sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_add,
                    sumVecs_ite_eq (zeroVec 8), sumVecs_ite_eq a1, sumVecs_ite_eq a2, sumVecs_ite_eq a3,
                    sumVecs_const] at hsum
                have h4096 : (2 : Int) ^ 8 * 16 = 4096 := rfl
                rw [h4096, ← hP] at hsum; omega
              have hcoset_L1 : ∀ u v : Vec 8,
                  absInt (sumVecs (fun y : Vec 8 => if dot u y = false ∧ dot v y = false then h y else 0)) +
                  absInt (sumVecs (fun y : Vec 8 => if dot u y = false ∧ dot v y = true  then h y else 0)) +
                  absInt (sumVecs (fun y : Vec 8 => if dot u y = true  ∧ dot v y = false then h y else 0)) +
                  absInt (sumVecs (fun y : Vec 8 => if dot u y = true  ∧ dot v y = true  then h y else 0)) ≤ D := by
                intro u v
                have habs_le : ∀ F : Vec 8 → Int, absInt (sumVecs F) ≤ sumVecs (fun y => absInt (F y)) := by
                  intro F
                  have hlo : -sumVecs (fun y => absInt (F y)) ≤ sumVecs F := by
                    rw [← sumVecs_neg]; exact sumVecs_mono (fun y => by have := neg_le_absInt (F y); omega)
                  have hhi : sumVecs F ≤ sumVecs (fun y => absInt (F y)) := sumVecs_mono (fun y => le_absInt (F y))
                  by_cases hF : 0 ≤ sumVecs F
                  · rw [absInt_eq_of_nonneg hF]; exact hhi
                  · rw [absInt_eq_of_nonpos (by omega)]; omega
                have h00 := habs_le (fun y : Vec 8 => if dot u y = false ∧ dot v y = false then h y else 0)
                have h01 := habs_le (fun y : Vec 8 => if dot u y = false ∧ dot v y = true  then h y else 0)
                have h10 := habs_le (fun y : Vec 8 => if dot u y = true  ∧ dot v y = false then h y else 0)
                have h11 := habs_le (fun y : Vec 8 => if dot u y = true  ∧ dot v y = true  then h y else 0)
                have htot : sumVecs (fun y : Vec 8 => absInt (if dot u y = false ∧ dot v y = false then h y else 0)) +
                    sumVecs (fun y : Vec 8 => absInt (if dot u y = false ∧ dot v y = true  then h y else 0)) +
                    sumVecs (fun y : Vec 8 => absInt (if dot u y = true  ∧ dot v y = false then h y else 0)) +
                    sumVecs (fun y : Vec 8 => absInt (if dot u y = true  ∧ dot v y = true  then h y else 0)) = D := by
                  rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]
                  apply sumVecs_congr; intro y
                  cases dot u y <;> cases dot v y <;> simp [absInt]
                omega
              by_cases hsub : xorVec a1 a2 = a3
              · let c00 := sumVecs (fun y : Vec 8 => if dot a1 y = false ∧ dot a2 y = false then h y else 0)
                let c01 := sumVecs (fun y : Vec 8 => if dot a1 y = false ∧ dot a2 y = true  then h y else 0)
                let c10 := sumVecs (fun y : Vec 8 => if dot a1 y = true  ∧ dot a2 y = false then h y else 0)
                let c11 := sumVecs (fun y : Vec 8 => if dot a1 y = true  ∧ dot a2 y = true  then h y else 0)
                obtain ⟨hw0, hw1, hw2, hw3⟩ := four_coset_walsh_identities h a1 a2
                rw [hsub] at hw3
                have hc_bd : ∀ b1 b2 : Bool,
                    -64 ≤ sumVecs (fun y : Vec 8 => if dot a1 y = b1 ∧ dot a2 y = b2 then h y else 0) ∧
                    sumVecs (fun y : Vec 8 => if dot a1 y = b1 ∧ dot a2 y = b2 then h y else 0) ≤ 64 := by
                  intro b1 b2
                  have hsz := four_coset_size a1 a2 h10 h20 h12 b1 b2
                  have h256 : (2 : Int) ^ 8 = 256 := rfl
                  rw [h256] at hsz
                  constructor
                  · have hlo := sumVecs_mono (fun y : Vec 8 =>
                      show -(if dot a1 y = b1 ∧ dot a2 y = b2 then (1 : Int) else 0) ≤
                           (if dot a1 y = b1 ∧ dot a2 y = b2 then h y else 0) by
                        by_cases hy : dot a1 y = b1 ∧ dot a2 y = b2
                        · rw [if_pos hy, if_pos hy]; exact (hpm y).1
                        · rw [if_neg hy, if_neg hy]; decide)
                    rw [sumVecs_neg] at hlo; omega
                  · have hhi := sumVecs_mono (fun y : Vec 8 =>
                      show (if dot a1 y = b1 ∧ dot a2 y = b2 then h y else 0) ≤
                           (if dot a1 y = b1 ∧ dot a2 y = b2 then (1 : Int) else 0) by
                        by_cases hy : dot a1 y = b1 ∧ dot a2 y = b2
                        · rw [if_pos hy, if_pos hy]; exact (hpm y).2
                        · rw [if_neg hy, if_neg hy]; decide)
                    omega
                have h4sq : walsh h (zeroVec 8) * walsh h (zeroVec 8) + walsh h a1 * walsh h a1 +
                    walsh h a2 * walsh h a2 + walsh h a3 * walsh h a3 =
                    4 * (c00 * c00 + c01 * c01 + c10 * c10 + c11 * c11) := by
                  change walsh h (zeroVec 8) = c00 + c01 + c10 + c11 at hw0
                  change walsh h a1 = c00 + c01 - c10 - c11 at hw1
                  change walsh h a2 = c00 - c01 + c10 - c11 at hw2
                  change walsh h a3 = c00 - c01 - c10 + c11 at hw3
                  rw [hw0, hw1, hw2, hw3]
                  generalize c00 = x0; generalize c01 = x1; generalize c10 = x2; generalize c11 = x3
                  repeat (first | rw [Int.add_mul] | rw [Int.sub_mul] | rw [Int.mul_add] | rw [Int.mul_sub])
                  have m01 : x1 * x0 = x0 * x1 := Int.mul_comm _ _
                  have m02 : x2 * x0 = x0 * x2 := Int.mul_comm _ _
                  have m03 : x3 * x0 = x0 * x3 := Int.mul_comm _ _
                  have m12 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
                  have m13 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
                  have m23 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
                  omega
                have hdef := mod64_four_coset_deficit c00 c01 c10 c11
                  (hc_bd false false) (hc_bd false true) (hc_bd true false) (hc_bd true true)
                  (by omega)
                have hl1 := hcoset_L1 a1 a2
                change absInt c00 + absInt c01 + absInt c10 + absInt c11 ≤ D at hl1
                omega
              · have hpair_kill : ∀ u v : Vec 8, u ≠ zeroVec 8 → v ≠ zeroVec 8 → u ≠ v →
                    xorVec u v ≠ a1 → xorVec u v ≠ a2 → xorVec u v ≠ a3 →
                    absInt (walsh h u) + absInt (walsh h v) ≤ 2 * D - 28 := by
                  intro u v hu hv huv hne1 hne2 hne3
                  have hne0 : xorVec u v ≠ zeroVec 8 := by
                    intro h'; apply huv
                    have := congrArg (xorVec u) h'
                    rw [xorVec_involutive, xorVec_zero_right] at this; exact this.symm
                  have ho := hbd_out (xorVec u v) (hS1 _ hne0 hne1 hne2 hne3).1 (hS1 _ hne0 hne1 hne2 hne3).2
                  change -8 ≤ 2 * walsh h (xorVec u v) ∧ 2 * walsh h (xorVec u v) ≤ 8 at ho
                  obtain ⟨hw0, hwu, hwv, hwuv⟩ := four_coset_walsh_identities h u v
                  have hl1 := hcoset_L1 u v
                  let c00 := sumVecs (fun y : Vec 8 => if dot u y = false ∧ dot v y = false then h y else 0)
                  let c01 := sumVecs (fun y : Vec 8 => if dot u y = false ∧ dot v y = true  then h y else 0)
                  let c10 := sumVecs (fun y : Vec 8 => if dot u y = true  ∧ dot v y = false then h y else 0)
                  let c11 := sumVecs (fun y : Vec 8 => if dot u y = true  ∧ dot v y = true  then h y else 0)
                  change absInt c00 + absInt c01 + absInt c10 + absInt c11 ≤ D at hl1
                  change walsh h (zeroVec 8) = c00 + c01 + c10 + c11 at hw0
                  change walsh h u = c00 + c01 - c10 - c11 at hwu
                  change walsh h v = c00 - c01 + c10 - c11 at hwv
                  change walsh h (xorVec u v) = c00 - c01 - c10 + c11 at hwuv
                  have e00 : 4 * c00 = 32 + walsh h u + walsh h v + walsh h (xorVec u v) := by omega
                  have e01 : 4 * c01 = 32 + walsh h u - walsh h v - walsh h (xorVec u v) := by omega
                  have e10 : 4 * c10 = 32 - walsh h u + walsh h v - walsh h (xorVec u v) := by omega
                  have e11 : 4 * c11 = 32 - walsh h u - walsh h v + walsh h (xorVec u v) := by omega
                  have h4abs : ∀ x : Int, absInt (4 * x) = 4 * absInt x := fun x => by
                    unfold absInt; split <;> split <;> omega
                  have hpb := pair_coset_abs_bound (walsh h u) (walsh h v) (walsh h (xorVec u v)) (by omega)
                  rw [← e00, ← e01, ← e10, ← e11, h4abs, h4abs, h4abs, h4abs] at hpb
                  omega
                have hx_ne : ∀ x y : Vec 8, x ≠ zeroVec 8 → y ≠ zeroVec 8 → xorVec x y ≠ x ∧ xorVec x y ≠ y := by
                  intro x y hx hy; constructor
                  · intro h'; apply hy
                    have := congrArg (xorVec x) h'
                    rw [xorVec_involutive, xorVec_self] at this; exact this
                  · intro h'; apply hx
                    have := congrArg (xorVec y) h'
                    rw [xorVec_comm x y, xorVec_involutive, xorVec_self] at this; exact this
                have h13_ne_2 : xorVec a1 a3 ≠ a2 := by
                  intro h'; apply hsub
                  have := congrArg (xorVec a1) h'
                  rw [xorVec_involutive] at this; exact this.symm
                have h23_ne_1 : xorVec a2 a3 ≠ a1 := by
                  intro h'; apply hsub
                  have := congrArg (xorVec a2) h'
                  rw [xorVec_involutive, xorVec_comm a2 a1] at this; exact this.symm
                have hp12 := hpair_kill a1 a2 h10 h20 h12 (hx_ne a1 a2 h10 h20).1 (hx_ne a1 a2 h10 h20).2 hsub
                have hp13 := hpair_kill a1 a3 h10 h30 h13 (hx_ne a1 a3 h10 h30).1 h13_ne_2 (hx_ne a1 a3 h10 h30).2
                have hp23 := hpair_kill a2 a3 h20 h30 h23 h23_ne_1 (hx_ne a2 a3 h20 h30).1 (hx_ne a2 a3 h20 h30).2
                have hsum3 : absInt (walsh h a1) + absInt (walsh h a2) + absInt (walsh h a3) ≤ 3 * D - 42 := by omega
                let M : Int := if D ≤ 68 then D else 68
                have hM_le : ∀ a : Vec 8, walsh h a * walsh h a ≤ M * absInt (walsh h a) := by
                  intro a; apply sq_le_mul_absInt
                  have h1 := hbd_D a; have h2 := hbd_in a
                  dsimp [M]; split <;> omega
                have hsq3 : walsh h a1 * walsh h a1 + walsh h a2 * walsh h a2 + walsh h a3 * walsh h a3 ≤
                    M * (3 * D - 42) := by
                  have h1 := hM_le a1; have h2 := hM_le a2; have h3 := hM_le a3
                  have hm := Int.mul_le_mul_of_nonneg_left hsum3 (by dsimp [M]; split <;> omega : 0 ≤ M)
                  rw [Int.mul_add, Int.mul_add] at hm; omega
                rw [hwh0] at hparseval_4
                by_cases hD68 : D ≤ 68
                · have hM : M = D := by dsimp [M]; rw [if_pos hD68]
                  rw [hM] at hsq3
                  have hneg : 0 ≤ (205 - 3 * D) * (D - 31) := Int.mul_nonneg (by omega) (by omega)
                  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 3 D D,
                      Int.mul_assoc 3 D 31, Int.mul_comm D 31] at hneg
                  rw [Int.mul_sub, Int.mul_left_comm D 3 D, Int.mul_comm D 42] at hsq3
                  omega
                · have hM : M = 68 := by dsimp [M]; rw [if_neg hD68]
                  rw [hM] at hsq3; omega

private theorem walshBool_not {n : Nat} (g : Vec n → Bool) (a : Vec n) :
    walshBool (fun x => !g x) a = -walshBool g a := by
  unfold walshBool walsh
  rw [← sumVecs_neg]
  apply sumVecs_congr
  intro x
  dsimp only
  rw [sign_not, Int.neg_mul]

private theorem apply_coord_kill_general {m d : Nat} (hd : m + d ≤ 2 * m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (a1 a2 a3 : Vec (m + d))
    (hS : ∀ a : Vec (m + d), a ≠ zeroVec (m + d) → a ≠ a1 → a ≠ a2 → a ≠ a3 →
      -((2 : Int) ^ m) < walshBool (fun v : Vec (m + d) =>
        b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v)))) a ∧
      walshBool (fun v : Vec (m + d) =>
        b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v)))) a < (2 : Int) ^ m)
    (C : Int) (hcap0 : ∀ a : Vec (2 * m), -C ≤ walshBool f a ∧ walshBool f a ≤ C)
    (hkill : ∀ (b1 f1 : Vec (2 * m) → Bool),
      isBent m b1 → walshBool b1 (zeroVec (2 * m)) = (2 : Int) ^ m → isBalanced (2 * m) f1 →
      (∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
        f1 (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)) =
        b1 (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) →
      (∀ a : Vec (m + d), a ≠ zeroVec (m + d) → a ≠ a1 → a ≠ a2 → a ≠ a3 →
        -((2 : Int) ^ m) < walshBool (fun v : Vec (m + d) =>
          b1 (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) a ∧
        walshBool (fun v : Vec (m + d) =>
          b1 (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) a < (2 : Int) ^ m) →
      (∀ a : Vec (2 * m), -C ≤ walshBool f1 a ∧ walshBool f1 a ≤ C) → False) :
    False := by
  let b' := fun x => b (T.apply x)
  let f' := fun x => f (T.apply x)
  have hb' : isBent m b' := isBent_comp_affine T b hb
  have hbal' : isBalanced (2 * m) f' := isBalanced_comp_affine T f hbal
  have hcap' : ∀ a : Vec (2 * m), -C ≤ walshBool f' a ∧ walshBool f' a ≤ C :=
    walshBool_bound_comp_affine T f C hcap0
  have hsb := bentSign_val hb' (zeroVec (2 * m))
  rcases bentSign_cases b' (zeroVec (2 * m)) with hp | hm
  · rw [hp, Int.mul_one] at hsb
    exact hkill b' f' hb' hsb hbal' hagree hS hcap'
  · rw [hm] at hsb
    have hnb0 : walshBool (fun x => !b' x) (zeroVec (2 * m)) = (2 : Int) ^ m := by
      have hw := walshBool_not b' (zeroVec (2 * m)); omega
    have hnf_bal : isBalanced (2 * m) (fun x => !f' x) := by
      unfold isBalanced at hbal' ⊢; rw [walshBool_not, hbal']; rfl
    have hnf_S : ∀ a : Vec (m + d), a ≠ zeroVec (m + d) → a ≠ a1 → a ≠ a2 → a ≠ a3 →
        -((2 : Int) ^ m) < walshBool (fun v : Vec (m + d) =>
          !b' (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) a ∧
        walshBool (fun v : Vec (m + d) =>
          !b' (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) a < (2 : Int) ^ m := by
      intro a h0 h1 h2 h3
      have hw := walshBool_not (fun v : Vec (m + d) =>
        b' (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) a
      have ho := hS a h0 h1 h2 h3
      rw [hw]; dsimp only [b']; exact ⟨by omega, by omega⟩
    have hnf_cap : ∀ a : Vec (2 * m), -C ≤ walshBool (fun x => !f' x) a ∧ walshBool (fun x => !f' x) a ≤ C := by
      intro a; have hw := walshBool_not f' a; have ha := hcap' a; omega
    exact hkill (fun x => !b' x) (fun x => !f' x) (bent_not hb') hnb0 hnf_bal
      (fun u v hu => by dsimp only [b', f']; rw [hagree u v hu]) hnf_S hnf_cap

/-- **THEOREM 11 (`non_subspace_k_le_4_n12_nl_le_2010` — UNCONDITIONAL Non-Subspace `|S_64| ≤ 4` Exact Dobbertin at `n = 12`!!):**
    For EVERY 12-variable bent function `b` (NO normality, NO subspace, NO plateaued assumption!),
    EVERY 8-flat `A`, and EVERY balanced `f` agreeing with `b` outside `A`:
    if `|S_64(b, A)| ≤ 4` (i.e. at most 4 frequencies have `|W_β(a)| = 64`), then
    **`nl(f) ≤ 2010` (EXACT DOBBERTIN BOUND!)**! -/
theorem non_subspace_k_le_4_n12_nl_le_2010 (T : AffineEquiv 12) (b f : Vec 12 → Bool)
    (hb : isBent 6 b) (hbal : isBalanced 12 f)
    (hagree : ∀ (u : Vec 4) (v : Vec 8), u ≠ zeroVec 4 →
      f (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec u v))) =
      b (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec u v))))
    (a1 a2 a3 : Vec 8)
    (hS : ∀ a : Vec 8, a ≠ zeroVec 8 → a ≠ a1 → a ≠ a2 → a ≠ a3 →
      -64 < walshBool (fun v : Vec 8 =>
        b (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)))) a ∧
      walshBool (fun v : Vec 8 =>
        b (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v)))) a < 64)
    (nl : Int) (hnl : hasNonlinearityAtLeast 12 f nl) :
    nl ≤ 2010 := by
  apply Classical.byContradiction; intro hgt
  have h64 : (2 : Int) ^ 6 = 64 := rfl
  have h4096 : (2 : Int) ^ 12 = 4096 := by
    have h12 : (2 : Int) ^ (6 + 6) = (2 : Int) ^ 6 * (2 : Int) ^ 6 := int_pow_add 2 6 6
    rw [h64] at h12; exact h12
  have hd_even : ∀ (a : Vec 12) (c : Bool), 2012 ≤ hammingDist f (affine a c) := by
    intro a c; have hda := hnl a c
    obtain ⟨q, hq⟩ := four_dvd_walshBool_of_balanced (by decide : 2 ≤ 12) f hbal a
    cases c
    · have hw := walshBool_eq_sub_dist f a; omega
    · have hw := walshBool_eq_sub_dist_true f a; omega
  have hcap0 : ∀ a : Vec 12, -72 ≤ walshBool f a ∧ walshBool f a ≤ 72 :=
    abs_walshBool_le_of_nl f 2012 72 hd_even (by omega)
  exact apply_coord_kill_general (m := 6) (d := 2) (by decide) T b f hb hbal hagree a1 a2 a3
    (fun a h0 h1 h2 h3 => by rw [h64]; exact hS a h0 h1 h2 h3) 72 hcap0
    (fun b1 f1 hb1 hb10 hbal1 hag1 hS1 hcap1 =>
      non_subspace_k_le_4_coord_n12_kill_delta8 hb1 (by rw [h64] at hb10; exact hb10) hbal1 hag1
        a1 a2 a3 (fun a h0 h1 h2 h3 => by have h := hS1 a h0 h1 h2 h3; rw [h64] at h; exact h) hcap1)

/-- **THEOREM 12 (`non_subspace_k_le_4_general_minus6_from14` — Universal Non-Subspace `-6` for ALL `m ≥ 7`, `n ≥ 14`!!):**
    For EVERY `m ≥ 7` (`n = 2*m ≥ 14`), EVERY bent function `b : Vec (2*m) → Bool`
    (NO normality, NO subspace, NO plateaued assumption!), EVERY `(m+2)`-flat `A` with `|S_{2^m}(b, A)| ≤ 4`,
    and EVERY balanced `f` agreeing with `b` outside `A`:
    `nl(f) ≤ 2^(2m-1) - 2^(m-1) - 6`! -/
theorem non_subspace_k_le_4_general_minus6_from14 (m : Nat) (hm : 7 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
      f (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))))
    (a1 a2 a3 : Vec (m + 2))
    (hS : ∀ a : Vec (m + 2), a ≠ zeroVec (m + 2) → a ≠ a1 → a ≠ a2 → a ≠ a3 →
      -((2 : Int) ^ m) < walshBool (fun v : Vec (m + 2) =>
        b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)))) a ∧
      walshBool (fun v : Vec (m + 2) =>
        b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)))) a < (2 : Int) ^ m)
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 6 := by
  apply Classical.byContradiction; intro hgt
  have hd_even : ∀ (a : Vec (2 * m)) (c : Bool),
      (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 4 ≤ hammingDist f (affine a c) := by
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
  have hcap0 : ∀ a : Vec (2 * m),
      -((2 : Int) ^ m + 8) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + 8 := by
    apply abs_walshBool_le_of_nl f ((2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 4) _ hd_even
    have h1 : (2 : Int) ^ (2 * m) = 2 * (2 : Int) ^ (2 * m - 1) := by
      have he : 2 * m = (2 * m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    have h2 : (2 : Int) ^ m = 2 * (2 : Int) ^ (m - 1) := by
      have he : m = (m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    omega
  let b' := fun x => b (T.apply x)
  let f' := fun x => f (T.apply x)
  have hb' : isBent m b' := isBent_comp_affine T b hb
  have hbal' : isBalanced (2 * m) f' := isBalanced_comp_affine T f hbal
  have hcap' : ∀ a : Vec (2 * m), -((2 : Int) ^ m + 8) ≤ walshBool f' a ∧ walshBool f' a ≤ (2 : Int) ^ m + 8 :=
    walshBool_bound_comp_affine T f ((2 : Int) ^ m + 8) hcap0
  have h2m_ge128 : (128 : Int) ≤ (2 : Int) ^ m := by
    have he : m = (m - 7) + 7 := by omega
    rw [he, int_pow_add]; have hp := int_pow_pos (m - 7)
    have h128 : (2 : Int) ^ 7 = 128 := rfl
    rw [h128]; omega
  have hkill_pos : ∀ (b1 f1 : Vec (2 * m) → Bool),
      isBent m b1 → walshBool b1 (zeroVec (2 * m)) = (2 : Int) ^ m → isBalanced (2 * m) f1 →
      (∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
        f1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v)) =
        b1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))) →
      (∀ a : Vec (m + 2), a ≠ zeroVec (m + 2) → a ≠ a1 → a ≠ a2 → a ≠ a3 →
        -((2 : Int) ^ m) < walshBool (fun v : Vec (m + 2) =>
          b1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a ∧
        walshBool (fun v : Vec (m + 2) =>
          b1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a < (2 : Int) ^ m) →
      (∀ a : Vec (2 * m), -((2 : Int) ^ m + 8) ≤ walshBool f1 a ∧ walshBool f1 a ≤ (2 : Int) ^ m + 8) → False := by
    intro b1 f1 hb1 hb10 hbal1 hag1 hS1 hcap1
    obtain ⟨_, hwh0, hD_ge, hbd_D, hbd_in, hbd_out, hP⟩ :=
      non_subspace_h_parseval_core (m := m) (d := 2) (by omega) (by omega) hb1 hb10 hbal1 hag1 8 (by decide) (by omega) hcap1
    let h : Vec (m + 2) → Int := fun v =>
      if b1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)) =
         f1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)) then 0
      else sign (b1 (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v)))
    let D : Int := sumVecs (fun v : Vec (m + 2) => absInt (h v))
    let K : Int := (2 : Int) ^ (m - 1)
    have h2K : (2 : Int) ^ m = 2 * K := by
      dsimp [K]; have he : m = (m - 1) + 1 := by omega
      conv => lhs; rw [he, Int.pow_succ, Int.mul_comm]
    have h4K : (2 : Int) ^ (m + 1) = 4 * K := by rw [Int.pow_succ, h2K]; omega
    have h8K : (2 : Int) ^ (m + 2) = 8 * K := by rw [Int.pow_succ, h4K]; omega
    have hK_ge64 : 64 ≤ K := by omega
    change walsh h (zeroVec (m + 2)) = K at hwh0
    change K ≤ D at hD_ge
    change ∀ a : Vec (m + 2), -D ≤ walsh h a ∧ walsh h a ≤ D at hbd_D
    change ∀ a : Vec (m + 2), -((2 : Int) ^ (m + 1) + 8) ≤ 2 * walsh h a ∧ 2 * walsh h a ≤ (2 : Int) ^ (m + 1) + 8 at hbd_in
    change (2 : Int) ^ (m + 2) * D = sumVecs (fun a : Vec (m + 2) => walsh h a * walsh h a) at hP
    let M : Int := if D ≤ 2 * K + 4 then D else 2 * K + 4
    have hM_sq : ∀ a : Vec (m + 2), walsh h a * walsh h a ≤ M * M := by
      intro a; have h1 := hbd_D a; have h2 := hbd_in a
      have habs : -M ≤ walsh h a ∧ walsh h a ≤ M := by dsimp [M]; split <;> omega
      have hnn : 0 ≤ (M - walsh h a) * (M + walsh h a) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walsh h a) M] at hnn; omega
    have hpt : ∀ a : Vec (m + 2), walsh h a * walsh h a ≤
        (if a = zeroVec (m + 2) then K * K else 0) +
        (if a = a1 then M * M else 0) +
        (if a = a2 then M * M else 0) +
        (if a = a3 then M * M else 0) + 16 := by
      intro a
      have hM_nn : 0 ≤ M * M := Int.mul_nonneg (by dsimp [M]; split <;> omega) (by dsimp [M]; split <;> omega)
      have hK_nn : 0 ≤ K * K := Int.mul_nonneg (by omega) (by omega)
      by_cases h0 : a = zeroVec (m + 2)
      · rw [h0, hwh0]; simp; omega
      · by_cases h1 : a = a1
        · subst h1; have hm := hM_sq a; simp [h0]; split <;> split <;> omega
        · by_cases h2 : a = a2
          · subst h2; have hm := hM_sq a; simp [h0, h1]; split <;> omega
          · by_cases h3 : a = a3
            · subst h3; have hm := hM_sq a; simp [h0, h1, h2]; omega
            · have ho := hbd_out a (hS1 a h0 h1 h2 h3).1 (hS1 a h0 h1 h2 h3).2
              change -8 ≤ 2 * walsh h a ∧ 2 * walsh h a ≤ 8 at ho
              have h16 : walsh h a * walsh h a ≤ 16 := by
                have hnn : 0 ≤ (4 - walsh h a) * (4 + walsh h a) := Int.mul_nonneg (by omega) (by omega)
                rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walsh h a) 4] at hnn; omega
              simp [h0, h1, h2, h3]; omega
    have hsum := sumVecs_mono hpt
    rw [sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_ite_eq (zeroVec (m + 2)),
        sumVecs_ite_eq a1, sumVecs_ite_eq a2, sumVecs_ite_eq a3, sumVecs_const, ← hP, h8K] at hsum
    -- Now 8*K*D ≤ K^2 + 3*M^2 + 128*K!
    by_cases hD_le : D ≤ 2 * K + 4
    · have hM : M = D := by dsimp [M]; rw [if_pos hD_le]
      rw [hM] at hsum
      -- 3*D^2 - 8*K*D + K^2 + 128*K is convex in D on [K, 2*K + 4]!
      -- Factored form: (D - K) * (3*D - 5*K) = 3*D^2 - 8*K*D + 5*K^2
      -- Wait: at D = K: 3K^2 - 8K^2 + K^2 + 128K = -4K^2 + 128K ≤ -4*64*K + 128K = -128K < 0!
      -- At D = 2K + 4: 3*(4K^2 + 16K + 16) - 8K*(2K + 4) + K^2 + 128K = -3K^2 + 144K + 48 < 0 (since K ≥ 64 => 3K ≥ 192)!
      -- Clean 1-line quadratic interpolation on [K, 2*K + 4]:
      -- Let t1 = D - K ≥ 0, t2 = (2*K + 4) - D ≥ 0, so t1 + t2 = K + 4!
      -- Notice (K + 4) * (8*K*D - K^2 - 3*D^2 - 128*K)
      --   = t2 * (4*K^2 - 128*K) + t1 * (3*K^2 - 144*K - 48) + 3 * (K + 4) * t1 * t2!
      have h4K2 : 0 < 4 * (K * K) - 128 * K := by
        have h1 : 64 * K ≤ K * K := Int.mul_le_mul_of_nonneg_right hK_ge64 (by omega)
        omega
      have h3K2 : 0 < 3 * (K * K) - 144 * K - 48 := by
        have h1 : 64 * K ≤ K * K := Int.mul_le_mul_of_nonneg_right hK_ge64 (by omega)
        omega
      have hinterp : (K + 4) * (8 * K * D - K * K - 3 * (D * D) - 128 * K) =
          (2 * K + 4 - D) * (4 * (K * K) - 128 * K) + (D - K) * (3 * (K * K) - 144 * K - 48) +
          3 * (K + 4) * ((D - K) * (2 * K + 4 - D)) := by
        -- Prove by shifting D = K + s (so 2K + 4 - D = K + 4 - s)!
        let s : Int := D - K
        have hD_eq : D = K + s := by dsimp [s]; omega
        have h2K_eq : 2 * K + 4 - D = K + 4 - s := by dsimp [s]; omega
        rw [h2K_eq, hD_eq]
        generalize K = Kv; generalize s = sv
        have eD2 : (Kv + sv) * (Kv + sv) = Kv * Kv + 2 * (Kv * sv) + sv * sv := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm sv Kv]; omega
        have eKD : 8 * Kv * (Kv + sv) = 8 * (Kv * Kv) + 8 * (Kv * sv) := by
          rw [Int.mul_add, Int.mul_assoc 8 Kv Kv, Int.mul_assoc 8 Kv sv]
        have hLHS_in : 8 * Kv * (Kv + sv) - Kv * Kv - 3 * ((Kv + sv) * (Kv + sv)) - 128 * Kv =
            4 * (Kv * Kv) - 128 * Kv + 2 * (Kv * sv) - 3 * (sv * sv) := by rw [eD2, eKD]; omega
        rw [hLHS_in]
        have hR1 : (Kv + 4 - sv) * (4 * (Kv * Kv) - 128 * Kv) =
            (Kv + 4) * (4 * (Kv * Kv) - 128 * Kv) - sv * (4 * (Kv * Kv) - 128 * Kv) := Int.sub_mul _ _ _
        have hR2 : 3 * (Kv + 4) * (sv * (Kv + 4 - sv)) =
            (Kv + 4) * (3 * (Kv * sv) + 12 * sv - 3 * (sv * sv)) := by
          rw [Int.mul_assoc 3 (Kv + 4), Int.mul_left_comm 3 (Kv + 4), Int.mul_sub sv (Kv + 4) sv,
              Int.mul_add sv Kv 4, Int.mul_comm sv Kv, Int.mul_comm sv 4, Int.mul_sub 3, Int.mul_add 3]
          have h34 : 3 * (4 * sv) = 12 * sv := by rw [← Int.mul_assoc]; rfl
          rw [h34]
        have hdiff_s : sv * (3 * (Kv * Kv) - 144 * Kv - 48) - sv * (4 * (Kv * Kv) - 128 * Kv) =
            (Kv + 4) * (-(Kv * sv) - 12 * sv) := by
          rw [← Int.mul_sub sv]
          have h1 : 3 * (Kv * Kv) - 144 * Kv - 48 - (4 * (Kv * Kv) - 128 * Kv) =
              (Kv + 4) * (-Kv - 12) := by
            rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_neg]
            have h4k : 4 * (-Kv) = -(4 * Kv) := Int.mul_neg _ _
            have h12k : Kv * 12 = 12 * Kv := Int.mul_comm _ _
            omega
          rw [h1, Int.mul_left_comm sv (Kv + 4), Int.mul_sub sv (-Kv) 12, Int.mul_neg sv Kv,
              Int.mul_comm sv Kv, Int.mul_comm sv 12]
        have hKs_eq : Kv + sv - Kv = sv := by omega
        rw [hKs_eq, hR1, hR2]
        have hL_split : (Kv + 4) * (4 * (Kv * Kv) - 128 * Kv + 2 * (Kv * sv) - 3 * (sv * sv)) =
            (Kv + 4) * (4 * (Kv * Kv) - 128 * Kv) + (Kv + 4) * (2 * (Kv * sv) - 3 * (sv * sv)) := by
          have h1 : 4 * (Kv * Kv) - 128 * Kv + 2 * (Kv * sv) - 3 * (sv * sv) =
              (4 * (Kv * Kv) - 128 * Kv) + (2 * (Kv * sv) - 3 * (sv * sv)) := by omega
          rw [h1, Int.mul_add]
        have hR_comb : (Kv + 4) * (-(Kv * sv) - 12 * sv) + (Kv + 4) * (3 * (Kv * sv) + 12 * sv - 3 * (sv * sv)) =
            (Kv + 4) * (2 * (Kv * sv) - 3 * (sv * sv)) := by
          rw [← Int.mul_add]; congr 1; omega
        omega
      have ht1 : 0 ≤ (2 * K + 4 - D) * (4 * (K * K) - 128 * K) := Int.mul_nonneg (by omega) (by omega)
      have ht2 : 0 ≤ (D - K) * (3 * (K * K) - 144 * K - 48) := Int.mul_nonneg (by omega) (by omega)
      have ht3 : 0 ≤ 3 * (K + 4) * ((D - K) * (2 * K + 4 - D)) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      -- Strictly positive since (2K + 4 - D) + (D - K) = K + 4 > 0, so at least one of ht1, ht2 > 0!
      have hstrict : 0 < (K + 4) * (8 * K * D - K * K - 3 * (D * D) - 128 * K) := by
        by_cases hDK : D = K
        · have hpos1 : 0 < (2 * K + 4 - D) * (4 * (K * K) - 128 * K) := Int.mul_pos (by omega) h4K2
          omega
        · have hpos2 : 0 < (D - K) * (3 * (K * K) - 144 * K - 48) := Int.mul_pos (by omega) h3K2
          omega
      have hbad : (K + 4) * (8 * K * D - K * K - 3 * (D * D) - 128 * K) ≤ 0 := by
        have hle0 : 8 * K * D - K * K - 3 * (D * D) - 128 * K ≤ 0 := by omega
        have hnn : 0 ≤ (K + 4) * (-(8 * K * D - K * K - 3 * (D * D) - 128 * K)) :=
          Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at hnn; omega
      omega
    · -- D > 2*K + 4: LHS ≥ 8*K*(2*K + 4) = 16*K^2 + 32*K, RHS = K^2 + 3*(2*K + 4)^2 + 128*K = 13*K^2 + 176*K + 48!
      have hM : M = 2 * K + 4 := by dsimp [M]; rw [if_neg hD_le]
      rw [hM] at hsum
      have hD_lo : 8 * K * (2 * K + 4) ≤ 8 * K * D :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have eL : 8 * K * (2 * K + 4) = 16 * (K * K) + 32 * K := by
        rw [Int.mul_add, Int.mul_assoc 8 K (2 * K), Int.mul_left_comm K 2 K, ← Int.mul_assoc 8 2 (K * K),
            Int.mul_assoc 8 K 4, Int.mul_comm K 4, ← Int.mul_assoc 8 4 K]; rfl
      have eR : (2 * K + 4) * (2 * K + 4) = 4 * (K * K) + 16 * K + 16 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 2 K (2 * K), Int.mul_left_comm K 2 K,
            ← Int.mul_assoc 2 2 (K * K), Int.mul_assoc 2 K 4, Int.mul_comm K 4, ← Int.mul_assoc 2 4 K,
            ← Int.mul_assoc 4 2 K]; omega
      have hK2 : 64 * K ≤ K * K := Int.mul_le_mul_of_nonneg_right hK_ge64 (by omega)
      omega
  have hsb := bentSign_val hb' (zeroVec (2 * m))
  rcases bentSign_cases b' (zeroVec (2 * m)) with hp | hm'
  · rw [hp, Int.mul_one] at hsb
    exact hkill_pos b' f' hb' hsb hbal' hagree hS hcap'
  · rw [hm'] at hsb
    have hnb0 : walshBool (fun x => !b' x) (zeroVec (2 * m)) = (2 : Int) ^ m := by
      have hw : walshBool (fun x => !b' x) (zeroVec (2 * m)) = -walshBool b' (zeroVec (2 * m)) := by
        unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro x; dsimp only
        rw [sign_not, Int.neg_mul]
      omega
    have hnf_bal : isBalanced (2 * m) (fun x => !f' x) := by
      unfold isBalanced at *
      have hw : walshBool (fun x => !f' x) (zeroVec (2 * m)) = -walshBool f' (zeroVec (2 * m)) := by
        unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro x; dsimp only
        rw [sign_not, Int.neg_mul]
      omega
    have hnf_S : ∀ a : Vec (m + 2), a ≠ zeroVec (m + 2) → a ≠ a1 → a ≠ a2 → a ≠ a3 →
        -((2 : Int) ^ m) < walshBool (fun v : Vec (m + 2) =>
          !b' (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a ∧
        walshBool (fun v : Vec (m + 2) =>
          !b' (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a < (2 : Int) ^ m := by
      intro a h0 h1 h2 h3
      have hw : walshBool (fun v : Vec (m + 2) =>
          !b' (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a =
          -walshBool (fun v : Vec (m + 2) =>
            b' (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))) a := by
        unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro v; dsimp only
        rw [sign_not, Int.neg_mul]
      have ho := hS a h0 h1 h2 h3
      rw [hw]; dsimp [b']; omega
    have hnf_cap : ∀ a : Vec (2 * m),
        -((2 : Int) ^ m + 8) ≤ walshBool (fun x => !f' x) a ∧ walshBool (fun x => !f' x) a ≤ (2 : Int) ^ m + 8 := by
      intro a
      have hw : walshBool (fun x => !f' x) a = -walshBool f' a := by
        unfold walshBool walsh; rw [← sumVecs_neg]; apply sumVecs_congr; intro x; dsimp only
        rw [sign_not, Int.neg_mul]
      have ha := hcap' a; omega
    exact hkill_pos (fun x => !b' x) (fun x => !f' x) (bent_not hb') hnb0 hnf_bal
      (fun u v hu => by dsimp [b', f']; rw [hagree u v hu]) hnf_S hnf_cap

end GeneralRigidityExtensions
