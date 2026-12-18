/-
  AllDPlateauedRigidity.lean
  ==========================
  Complete, standalone, zero-Mathlib Lean 4.15.0 formalization of
  UNIVERSAL ALL-d, ALL-RANK NON-SUBSPACE m-PLATEAUED (m+d)-FLAT RIGIDITY:

    For EVERY d ≥ 1, EVERY m > d, EVERY bent function b : F_2^(2m) → F_2,
    EVERY affine (m + d)-flat A on which b|_A is m-plateaued (ZERO subspace
    assumption on supp(W_{b|_A}), ANY support rank!), and EVERY balanced
    function f agreeing with b outside A with |W_f(a)| ≤ 2^m + Δ (Δ ≥ 0):

      (1) All-d All-Rank Sign-Sum Congruence Mod 4 (`m_plateaued_all_d_sign_sum_mod4`):
          For EVERY sign assignment s on supp(W_β), G_s(x) = ∑ s(a)(-1)^(a·x)
          is either uniformly ≡ 0 (mod 4) or uniformly ≡ 2 (mod 4).

      (2) All-d All-Rank L_1 Fourier Bound (`m_plateaued_all_d_all_rank_l1_bound`):
          For every balanced p : F_2^(m+d) → Int with |p(x)| ≤ M:
            ∑_{a ∈ supp(W_β) \ {0}} |W_p(a)| ≤ (2^(2d) - 2) * 2^m * M.

      (3) All-d All-Rank Non-Subspace (m+d)-Flat Gap (`non_subspace_m_plateaued_all_d_gap`):
            2 * 2^(2m) ≤ (2^(2d) - 2) * 2^m * Δ + (2^(m + d) - 2^(2d)) * Δ^2,
          completely eliminating the subspace assumption from GeneralRigidityExtensions.lean!

      (4) Concrete All-Rank d = 3 Non-Subspace Corollaries (n = 16, 18, 20, and all n ≥ 18)
          plus general all-d all-rank nonlinearity bridge!

  Zero external imports, zero custom axioms, zero unchecked reductions.
  All public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace AllDPlateauedRigidity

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

/-! ## Section 1: All-`d` `m`-Plateaued Functions & Normalized Walsh Sign `platSignD` -/

/-- A Boolean function `β : F_2^(m + d) → F_2` is `m`-plateaued if `W_β(a) ∈ {0, ±2^m}` for all `a`.
    NO subspace assumption is placed on `supp(W_β)`. -/
def isMPlateauedD (m d : Nat) (β : Vec (m + d) → Bool) : Prop :=
  ∀ a : Vec (m + d),
    walshBool β a = 0 ∨ walshBool β a = (2 : Int) ^ m ∨ walshBool β a = -((2 : Int) ^ m)

/-- Normalized Walsh sign `σ_β(a) ∈ {-1, 0, +1}` of an `m`-plateaued function on `m + d` variables. -/
def platSignD (m d : Nat) (β : Vec (m + d) → Bool) (a : Vec (m + d)) : Int :=
  if walshBool β a = (2 : Int) ^ m then 1
  else if walshBool β a = -((2 : Int) ^ m) then -1
  else 0

theorem platSignD_mul {m d : Nat} {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β) (a : Vec (m + d)) :
    walshBool β a = (2 : Int) ^ m * platSignD m d β a := by
  have hpos := int_pow_pos m
  unfold platSignD
  rcases hβ a with h0 | hp | hm
  · rw [if_neg (by omega), if_neg (by omega), Int.mul_zero]; exact h0
  · rw [if_pos hp, Int.mul_one]; exact hp
  · rw [if_neg (by omega), if_pos hm]; omega

theorem platSignD_cases (m d : Nat) (β : Vec (m + d) → Bool) (a : Vec (m + d)) :
    platSignD m d β a = 0 ∨ platSignD m d β a = 1 ∨ platSignD m d β a = -1 := by
  unfold platSignD; split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

theorem platSignD_ne_zero_iff {m d : Nat} {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β) (a : Vec (m + d)) :
    platSignD m d β a ≠ 0 ↔ walshBool β a ≠ 0 := by
  have hpos := int_pow_pos m
  rw [platSignD_mul hβ a]
  rcases platSignD_cases m d β a with h | h | h <;> rw [h] <;> constructor <;> intro h' <;> omega

/-- Support size identity for ALL `d`: `∑_a (platSignD m d β a)^2 = 2^(2d)`. -/
theorem m_plateaued_all_d_support_size {m d : Nat} {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β) :
    sumVecs (fun a : Vec (m + d) => platSignD m d β a * platSignD m d β a) = (2 : Int) ^ (2 * d) := by
  have hpos := int_pow_pos m
  have hp := parseval_bool β
  have hL : sumVecs (fun a : Vec (m + d) => walshBool β a * walshBool β a) =
      ((2 : Int) ^ m * (2 : Int) ^ m) * sumVecs (fun a : Vec (m + d) => platSignD m d β a * platSignD m d β a) := by
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro a
    rw [platSignD_mul hβ a]
    have h4 : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
      rw [Int.mul_assoc, Int.mul_left_comm y x y, ← Int.mul_assoc]
    exact h4 ((2 : Int) ^ m) (platSignD m d β a)
  have hR : (2 : Int) ^ (2 * (m + d)) = ((2 : Int) ^ m * (2 : Int) ^ m) * (2 : Int) ^ (2 * d) := by
    have he : 2 * (m + d) = (m + m) + 2 * d := by omega
    rw [he, int_pow_add, int_pow_add]
  rw [hL, hR] at hp
  have hpos2 : 0 < (2 : Int) ^ m * (2 : Int) ^ m := Int.mul_pos hpos hpos
  exact Int.eq_of_mul_eq_mul_left (by omega) hp

/-- Exact inverse Fourier identity for ALL `d`:
    `∑_a platSignD m d β a * (-1)^(a · x) = 2^d * sign (β x)` for ALL `x : Vec (m + d)`. -/
theorem platSignD_walsh {m d : Nat} {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β) (x : Vec (m + d)) :
    sumVecs (fun a : Vec (m + d) => platSignD m d β a * sign (dot a x)) = (2 : Int) ^ d * sign (β x) := by
  have hpos := int_pow_pos m
  have hinv := walsh_involution (fun y : Vec (m + d) => sign (β y)) x
  have hL : (2 : Int) ^ m * sumVecs (fun a : Vec (m + d) => platSignD m d β a * sign (dot a x)) =
      sumVecs (fun a : Vec (m + d) => walshBool β a * sign (dot a x)) := by
    rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro a
    rw [platSignD_mul hβ a, Int.mul_assoc]
  have hR : (2 : Int) ^ (m + d) = (2 : Int) ^ m * (2 : Int) ^ d := int_pow_add 2 m d
  have heq : (2 : Int) ^ m * sumVecs (fun a : Vec (m + d) => platSignD m d β a * sign (dot a x)) =
      (2 : Int) ^ m * ((2 : Int) ^ d * sign (β x)) := by
    rw [hL]
    change sumVecs (fun a : Vec (m + d) => walsh (fun y => sign (β y)) a * sign (dot a x)) = _
    rw [hinv, hR, Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_left (by omega) heq

private theorem sumVecs_dvd_four {n : Nat} {F : Vec n → Int} (h : ∀ a : Vec n, (4 : Int) ∣ F a) :
    (4 : Int) ∣ sumVecs F := by
  induction n with
  | zero => unfold sumVecs; exact h (zeroVec 0)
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
  | zero => unfold sumVecs; exact h (zeroVec 0)
  | succ k ih =>
    unfold sumVecs
    have h1 := ih (F := fun v => F (consVec false v)) (fun v => h (consVec false v))
    have h2 := ih (F := fun v => F (consVec true v)) (fun v => h (consVec true v))
    obtain ⟨q1, hq1⟩ := h1
    obtain ⟨q2, hq2⟩ := h2
    exact ⟨q1 + q2, by omega⟩

/-! ## Section 2: All-`d` All-Rank Sign-Sum Congruence Mod 4 & `L₁` Fourier Bound -/

/-- **THEOREM 1 (`m_plateaued_all_d_sign_sum_mod4` — All-`d`, All-Rank Sign-Sum Congruence Mod 4):**
    For EVERY `m`, EVERY `d ≥ 1`, EVERY `m`-plateaued `β : Vec (m + d) → Bool` (ANY support rank,
    ZERO subspace assumption!), and EVERY sign assignment `s : Vec (m + d) → Int` supported on
    `supp(W_β)` with `s a ∈ {±1}` on `supp(W_β)`:
    `G_s(x) = ∑_a s(a) * (-1)^(a · x)` is EITHER uniformly `≡ 0 (mod 4)` OR uniformly `≡ 2 (mod 4)`! -/
theorem m_plateaued_all_d_sign_sum_mod4 (m d : Nat) (hd : 1 ≤ d)
    {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β)
    (s : Vec (m + d) → Int)
    (hs_supp : ∀ a : Vec (m + d), walshBool β a = 0 → s a = 0)
    (hs_pm : ∀ a : Vec (m + d), walshBool β a ≠ 0 → s a = 1 ∨ s a = -1) :
    (∀ x : Vec (m + d), (4 : Int) ∣ sumVecs (fun a : Vec (m + d) => s a * sign (dot a x))) ∨
    (∀ x : Vec (m + d), (4 : Int) ∣ (sumVecs (fun a : Vec (m + d) => s a * sign (dot a x)) - 2)) := by
  have hdiff_even : ∀ a : Vec (m + d), (2 : Int) ∣ (s a - platSignD m d β a) := by
    intro a
    by_cases h0 : walshBool β a = 0
    · have hsa := hs_supp a h0
      have hpa : platSignD m d β a = 0 := by
        apply Classical.byContradiction; intro hne
        exact ((platSignD_ne_zero_iff hβ a).mp hne) h0
      rw [hsa, hpa]; exact ⟨0, by omega⟩
    · have hpa : platSignD m d β a = 1 ∨ platSignD m d β a = -1 := by
        rcases platSignD_cases m d β a with h | h | h
        · exfalso; exact ((platSignD_ne_zero_iff hβ a).mpr h0) h
        · exact Or.inl h
        · exact Or.inr h
      rcases hs_pm a h0 with h1 | h1 <;> rcases hpa with h2 | h2 <;> rw [h1, h2]
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
      · exact ⟨0, by omega⟩
  have htot_even : (2 : Int) ∣ sumVecs (fun a : Vec (m + d) => s a - platSignD m d β a) :=
    sumVecs_dvd_two hdiff_even
  obtain ⟨k, hk⟩ := htot_even
  have h4step : ∀ x : Vec (m + d),
      (4 : Int) ∣ (sumVecs (fun a : Vec (m + d) => s a * sign (dot a x)) -
                   (2 : Int) ^ d * sign (β x) - 2 * k) := by
    intro x
    have hdx := platSignD_walsh hβ x
    have h4div : (4 : Int) ∣ sumVecs (fun a : Vec (m + d) => (s a - platSignD m d β a) * (sign (dot a x) - 1)) := by
      apply sumVecs_dvd_four; intro a
      obtain ⟨q, hq⟩ := hdiff_even a
      cases dot a x
      · rw [sign_false]; exact ⟨0, by omega⟩
      · rw [sign_true]; exact ⟨-q, by omega⟩
    have hexp : sumVecs (fun a : Vec (m + d) => (s a - platSignD m d β a) * (sign (dot a x) - 1)) =
        sumVecs (fun a : Vec (m + d) => s a * sign (dot a x)) -
        sumVecs (fun a : Vec (m + d) => platSignD m d β a * sign (dot a x)) -
        sumVecs (fun a : Vec (m + d) => s a - platSignD m d β a) := by
      rw [← sumVecs_sub, ← sumVecs_sub]
      apply sumVecs_congr; intro a
      cases dot a x <;> simp [sign] <;> omega
    rw [hexp, hdx, hk] at h4div
    exact h4div
  by_cases hd1 : d = 1
  · subst hd1
    -- For d = 1: 2^1 * sign(β x) ∈ {-2, +2} ≡ 2 (mod 4), so G_s(x) ≡ 2*(k + 1) (mod 4)!
    have hcongr : ∀ x : Vec (m + 1),
        (4 : Int) ∣ (sumVecs (fun a : Vec (m + 1) => s a * sign (dot a x)) - (2 * k + 2)) := by
      intro x
      obtain ⟨r, hr⟩ := h4step x
      have h21 : (2 : Int) ^ 1 = 2 := rfl
      rw [h21] at hr
      cases hbx : β x with
      | false => rw [hbx, sign_false] at hr; exact ⟨r, by omega⟩
      | true => rw [hbx, sign_true] at hr; exact ⟨r - 1, by omega⟩
    by_cases hke : (k + 1) % 2 = 0
    · left; intro x
      obtain ⟨r, hr⟩ := hcongr x
      exact ⟨r + (k + 1) / 2, by omega⟩
    · right; intro x
      obtain ⟨r, hr⟩ := hcongr x
      exact ⟨r + k / 2, by omega⟩
  · -- For d ≥ 2: 4 ∣ 2^d, so G_s(x) ≡ 2 * k (mod 4)!
    have h4_2d : (4 : Int) ∣ (2 : Int) ^ d := by
      have he : d = (d - 2) + 2 := by omega
      rw [he, int_pow_add]; exact ⟨(2 : Int) ^ (d - 2), by rw [Int.mul_comm]; rfl⟩
    obtain ⟨q2d, hq2d⟩ := h4_2d
    have hcongr : ∀ x : Vec (m + d),
        (4 : Int) ∣ (sumVecs (fun a : Vec (m + d) => s a * sign (dot a x)) - 2 * k) := by
      intro x
      obtain ⟨r, hr⟩ := h4step x
      rw [hq2d] at hr
      exact ⟨r + q2d * sign (β x), by rw [Int.mul_add, ← Int.mul_assoc]; omega⟩
    by_cases hke : k % 2 = 0
    · left; intro x
      obtain ⟨r, hr⟩ := hcongr x
      exact ⟨r + k / 2, by omega⟩
    · right; intro x
      obtain ⟨r, hr⟩ := hcongr x
      exact ⟨r + (k - 1) / 2, by omega⟩

/-- **THEOREM 2 (`m_plateaued_all_d_all_rank_l1_bound` — Universal All-`d`, All-Rank `m`-Plateaued `L₁` Bound):**
    For EVERY `m ≥ 1`, EVERY `d ≥ 1`, EVERY `m`-plateaued `β : Vec (m + d) → Bool` with `W_β(0) = 2^m`
    (**ZERO** subspace assumption, **ANY** support rank!), and EVERY balanced `p : Vec (m + d) → Int`
    with `|p(x)| ≤ M` (`M ≥ 0`):
    `∑_{a ∈ supp(W_β) \ {0}} |W_p(a)| ≤ (2^(2d) - 2) * 2^m * M`! -/
theorem m_plateaued_all_d_all_rank_l1_bound (m d : Nat) (_hm : 1 ≤ m) (hd : 1 ≤ d)
    {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β) (hβ0 : walshBool β (zeroVec (m + d)) = (2 : Int) ^ m)
    (p : Vec (m + d) → Int) (M : Int) (hM : 0 ≤ M)
    (hp_bal : sumVecs p = 0)
    (hp_bd : ∀ x : Vec (m + d), -M ≤ p x ∧ p x ≤ M) :
    sumVecs (fun a : Vec (m + d) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walsh p a) else 0) ≤
      ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * M := by
  have hpos := int_pow_pos m
  let s : Vec (m + d) → Int := fun a =>
    if walshBool β a = 0 then 0
    else if a = zeroVec (m + d) then 1
    else if 0 ≤ walsh p a then 1 else -1
  have hs_supp : ∀ a, walshBool β a = 0 → s a = 0 := fun a h => by dsimp [s]; rw [if_pos h]
  have hs_pm : ∀ a, walshBool β a ≠ 0 → s a = 1 ∨ s a = -1 := by
    intro a h; dsimp [s]; rw [if_neg h]
    by_cases ha0 : a = zeroVec (m + d)
    · rw [if_pos ha0]; exact Or.inl rfl
    · rw [if_neg ha0]; split
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hs0 : s (zeroVec (m + d)) = 1 := by
    dsimp [s]; rw [if_neg (by omega), if_pos rfl]
  let G : Vec (m + d) → Int := fun x => sumVecs (fun a : Vec (m + d) => s a * sign (dot a x))
  have hL_eq : ∀ c : Int,
      sumVecs (fun a : Vec (m + d) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walsh p a) else 0) =
      sumVecs (fun x : Vec (m + d) => p x * (G x - c)) := by
    intro c
    have h1 : sumVecs (fun a : Vec (m + d) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walsh p a) else 0) =
        sumVecs (fun a : Vec (m + d) => s a * walsh p a) := by
      apply sumVecs_congr; intro a
      by_cases h0 : walshBool β a = 0
      · rw [if_neg (by intro hc; exact hc.1 h0), hs_supp a h0, Int.zero_mul]
      · by_cases ha0 : a = zeroVec (m + d)
        · rw [if_neg (by intro hc; exact hc.2 ha0), ha0]
          have hwp0 : walsh p (zeroVec (m + d)) = 0 := by
            unfold walsh
            rw [sumVecs_congr (fun x => by rw [dot_zero_left, sign_false, Int.mul_one]), hp_bal]
          rw [hwp0, Int.mul_zero]
        · rw [if_pos ⟨h0, ha0⟩]
          dsimp [s]; rw [if_neg h0, if_neg ha0]
          by_cases hnn : 0 ≤ walsh p a
          · rw [if_pos hnn, absInt_eq_of_nonneg hnn, Int.one_mul]
          · rw [if_neg hnn, absInt_eq_of_nonpos (by omega)]; omega
    rw [h1]
    have h2 : sumVecs (fun a : Vec (m + d) => s a * walsh p a) =
        sumVecs (fun x : Vec (m + d) => p x * G x) := by
      unfold walsh
      have h3 : sumVecs (fun a : Vec (m + d) => s a * sumVecs (fun x => p x * sign (dot a x))) =
          sumVecs (fun a : Vec (m + d) => sumVecs (fun x => p x * (s a * sign (dot a x)))) := by
        apply sumVecs_congr; intro a
        rw [← sumVecs_mul_left]
        apply sumVecs_congr; intro x; rw [Int.mul_left_comm]
      rw [h3, sumVecs_swap]
      apply sumVecs_congr; intro x
      rw [sumVecs_mul_left]
    rw [h2]
    have h3 : sumVecs (fun x : Vec (m + d) => p x * (G x - c)) =
        sumVecs (fun x : Vec (m + d) => p x * G x) - c * sumVecs p := by
      rw [← sumVecs_mul_left, ← sumVecs_sub]
      apply sumVecs_congr; intro x; rw [Int.mul_sub, Int.mul_comm c (p x)]
    rw [h3, hp_bal, Int.mul_zero, Int.sub_zero]
  have hL_le : ∀ c : Int,
      sumVecs (fun a : Vec (m + d) => if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walsh p a) else 0) ≤
      M * sumVecs (fun x : Vec (m + d) => absInt (G x - c)) := by
    intro c
    rw [hL_eq c, ← sumVecs_mul_left]
    apply sumVecs_mono; intro x
    exact mul_le_mul_absInt (hp_bd x)
  have hsumG : sumVecs G = (2 : Int) ^ (m + d) := by
    change sumVecs (fun x : Vec (m + d) => sumVecs (fun a : Vec (m + d) => s a * sign (dot a x))) = _
    rw [sumVecs_swap]
    have h1 : sumVecs (fun a : Vec (m + d) => sumVecs (fun x : Vec (m + d) => s a * sign (dot a x))) =
        sumVecs (fun a : Vec (m + d) => if a = zeroVec (m + d) then s a * (2 : Int) ^ (m + d) else 0) := by
      apply sumVecs_congr; intro a
      rw [sumVecs_mul_left, sumVecs_sign_dot a]
      split <;> simp
    rw [h1, sumVecs_ite_eq (zeroVec (m + d)), hs0, Int.one_mul]
  have hsumG2 : sumVecs (fun x : Vec (m + d) => G x * G x) = (2 : Int) ^ (2 * d) * (2 : Int) ^ (m + d) := by
    have hpG := parseval_int s
    have hG_eq : ∀ x : Vec (m + d), G x = walsh s x := by
      intro x; unfold walsh; apply sumVecs_congr; intro a; rw [dot_comm]
    rw [sumVecs_congr (fun x => by rw [hG_eq x]), hpG]
    have hs_sq : sumVecs (fun a : Vec (m + d) => s a * s a) =
        sumVecs (fun a : Vec (m + d) => platSignD m d β a * platSignD m d β a) := by
      apply sumVecs_congr; intro a
      by_cases h0 : walshBool β a = 0
      · have hpa : platSignD m d β a = 0 := by
          apply Classical.byContradiction; intro hne
          exact ((platSignD_ne_zero_iff hβ a).mp hne) h0
        rw [hs_supp a h0, hpa]
      · have hpa : platSignD m d β a = 1 ∨ platSignD m d β a = -1 := by
          rcases platSignD_cases m d β a with h | h | h
          · exfalso; exact ((platSignD_ne_zero_iff hβ a).mpr h0) h
          · exact Or.inl h
          · exact Or.inr h
        rcases hs_pm a h0 with h1 | h1 <;> rcases hpa with h2 | h2 <;> rw [h1, h2] <;> rfl
    rw [hs_sq, m_plateaued_all_d_support_size hβ, Int.mul_comm]
  -- Find a shift c with sumVecs |G x - c| ≤ (2^(2d) - 2) * 2^m!
  have hex_shift : ∃ c : Int,
      sumVecs (fun x : Vec (m + d) => absInt (G x - c)) ≤ ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m := by
    have hmod4 := m_plateaued_all_d_sign_sum_mod4 m d hd hβ s hs_supp hs_pm
    by_cases hd1 : d = 1
    · subst hd1
      have h2m1 : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by rw [Int.pow_succ, Int.mul_comm]
      have h22 : (2 : Int) ^ (2 * 1) = 4 := rfl
      rcases hmod4 with h40 | h42
      · refine ⟨0, ?_⟩
        have hpt : ∀ x : Vec (m + 1), 4 * absInt (G x - 0) ≤ G x * G x := by
          intro x; obtain ⟨k, hk⟩ := h40 x
          change G x = 4 * k at hk
          rw [Int.sub_zero, hk]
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
        rw [sumVecs_mul_left, hsumG2, h22, h2m1] at hsum
        rw [h22]; omega
      · refine ⟨2, ?_⟩
        have hpt : ∀ x : Vec (m + 1), 4 * absInt (G x - 2) ≤ G x * G x - 4 * G x + 4 := by
          intro x; obtain ⟨k, hk⟩ := h42 x
          change G x - 2 = 4 * k at hk
          have hsq : (G x - 2) * (G x - 2) = G x * G x - 4 * G x + 4 := by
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
        rw [sumVecs_mul_left, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_const,
            hsumG2, hsumG, h22, h2m1] at hsum
        rw [h22]; omega
    · -- d ≥ 2: H = 2^(d - 2) ≥ 1, 2^d = 4 * H, 2^(2d) = 16 * H^2!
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
      have h2d_eq : (2 : Int) ^ (2 * d) = 16 * ((H : Int) * (H : Int)) := by
        have he : 2 * d = d + d := by omega
        rw [he, int_pow_add, hB_eq]
        rw [Int.mul_assoc, Int.mul_left_comm (H : Int) 4 (H : Int), ← Int.mul_assoc]; rfl
      have hmd_eq : (2 : Int) ^ (m + d) = 4 * (H : Int) * (2 : Int) ^ m := by
        rw [int_pow_add, hB_eq, Int.mul_comm]
      have htarget_eq : (2 * (H : Int)) * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) =
          (8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ (m + d) := by
        rw [h2d_eq, hmd_eq]
        have hfac : 16 * ((H : Int) * (H : Int)) - 2 = 2 * (8 * ((H : Int) * (H : Int)) - 1) := by omega
        rw [hfac]
        have h22 : 2 * (H : Int) * (2 * (8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ m) =
            (8 * ((H : Int) * (H : Int)) - 1) * (4 * (H : Int) * (2 : Int) ^ m) := by
          have h4 : (4 : Int) = 2 * 2 := rfl
          rw [h4]
          simp only [Int.mul_assoc, Int.mul_left_comm]
        exact h22
      have hmul_out : ∀ (a : Int) (n : Nat) (f : Int → Int),
          sumRange a n (fun j => 4 * f j) = 4 * sumRange a n f := by
        intro a n f
        induction n generalizing a with
        | zero => simp [sumRange]
        | succ k ih => simp only [sumRange, ih (a + 1), Int.mul_add]
      rcases hmod4 with h40 | h42
      · -- Case 0: 4 ∣ G x everywhere
        have hpt : ∀ x : Vec (m + d),
            4 * sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (G x - 4 * j)) ≤
            G x * G x - 4 * G x + 16 * ((H : Int) * (H : Int)) := by
          intro x; obtain ⟨k, hk⟩ := h40 x
          change G x = 4 * k at hk
          have hcongr : sumRange (1 - (H : Int)) (2 * H) (fun j => absInt (G x - 4 * j)) =
              sumRange (1 - (H : Int)) (2 * H) (fun j => 4 * absInt (k - j)) := by
            apply sumRange_congr; intro i _
            rw [hk]
            have hsub : 4 * k - 4 * (1 - (H : Int) + (i : Int)) = 4 * (k - (1 - (H : Int) + (i : Int))) := by
              rw [Int.mul_sub]
            rw [hsub]; unfold absInt; split <;> split <;> omega
          rw [hcongr, hmul_out]
          have hmaj := sumRange_abs_le_case0 H k
          rw [hk]
          have h16 : (4 * k) * (4 * k) = 16 * (k * k) := by
            rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc]; rfl
          rw [h16]; omega
        have hsum := sumVecs_mono hpt
        rw [sumVecs_mul_left, sumVecs_add, sumVecs_sub, sumVecs_mul_left, sumVecs_const,
            hsumG2, hsumG, ← sumRange_swap_sumVecs] at hsum
        have hrhs : (2 : Int) ^ (2 * d) * (2 : Int) ^ (m + d) - 4 * (2 : Int) ^ (m + d) +
            (2 : Int) ^ (m + d) * (16 * ((H : Int) * (H : Int))) =
            4 * ((8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ (m + d)) := by
          rw [h2d_eq, Int.mul_comm ((2 : Int) ^ (m + d)) (16 * ((H : Int) * (H : Int)))]
          generalize (H : Int) * (H : Int) = H2
          generalize (2 : Int) ^ (m + d) = N
          rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
          have h32 : 4 * (8 * H2 * N) = 16 * H2 * N + 16 * H2 * N := by
            rw [← Int.mul_assoc 4 (8 * H2), ← Int.mul_assoc 4 8]
            have h : (4 * 8 : Int) = 16 + 16 := rfl
            rw [h, Int.add_mul, Int.add_mul]
          omega
        rw [hrhs] at hsum
        have hsum_div : sumRange (1 - (H : Int)) (2 * H) (fun j => sumVecs (fun x => absInt (G x - 4 * j))) ≤
            ((2 * H : Nat) : Int) * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) := by
          have h2H_cast : ((2 * H : Nat) : Int) = 2 * (H : Int) := by omega
          rw [h2H_cast, htarget_eq]; omega
        obtain ⟨j, hj⟩ := sumRange_exists_le (1 - (H : Int)) (2 * H) h2H_pos
          (fun j => sumVecs (fun x => absInt (G x - 4 * j)))
          (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) hsum_div
        exact ⟨4 * j, hj⟩
      · -- Case 2: 4 ∣ (G x - 2) everywhere
        have hpt : ∀ x : Vec (m + d),
            4 * sumRange (-(H : Int)) (2 * H) (fun j => absInt (G x - (4 * j + 2))) ≤
            G x * G x - 4 + 16 * ((H : Int) * (H : Int)) := by
          intro x; obtain ⟨k, hk⟩ := h42 x
          change G x - 2 = 4 * k at hk
          have hgx : G x = 4 * k + 2 := by omega
          have hcongr : sumRange (-(H : Int)) (2 * H) (fun j => absInt (G x - (4 * j + 2))) =
              sumRange (-(H : Int)) (2 * H) (fun j => 4 * absInt (k - j)) := by
            apply sumRange_congr; intro i _
            rw [hgx]
            have hsub : 4 * k + 2 - (4 * (-(H : Int) + (i : Int)) + 2) = 4 * (k - (-(H : Int) + (i : Int))) := by
              rw [Int.mul_sub]; omega
            rw [hsub]; unfold absInt; split <;> split <;> omega
          rw [hcongr, hmul_out]
          have hmaj := sumRange_abs_le_case2 H k
          rw [hgx]
          have hsq : (4 * k + 2) * (4 * k + 2) - 4 = 16 * (k * k + k) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add 16 (k * k) k]
            have h1 : 4 * k * (4 * k) = 16 * (k * k) := by
              rw [Int.mul_assoc, Int.mul_left_comm k 4 k, ← Int.mul_assoc]; rfl
            omega
          omega
        have hsum := sumVecs_mono hpt
        rw [sumVecs_mul_left, sumVecs_add, sumVecs_sub, sumVecs_const, sumVecs_const,
            hsumG2, ← sumRange_swap_sumVecs] at hsum
        have hrhs : (2 : Int) ^ (2 * d) * (2 : Int) ^ (m + d) - (2 : Int) ^ (m + d) * 4 +
            (2 : Int) ^ (m + d) * (16 * ((H : Int) * (H : Int))) =
            4 * ((8 * ((H : Int) * (H : Int)) - 1) * (2 : Int) ^ (m + d)) := by
          rw [h2d_eq, Int.mul_comm ((2 : Int) ^ (m + d)) (16 * ((H : Int) * (H : Int))),
              Int.mul_comm ((2 : Int) ^ (m + d)) 4]
          generalize (H : Int) * (H : Int) = H2
          generalize (2 : Int) ^ (m + d) = N
          rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
          have h32 : 4 * (8 * H2 * N) = 16 * H2 * N + 16 * H2 * N := by
            rw [← Int.mul_assoc 4 (8 * H2), ← Int.mul_assoc 4 8]
            have h : (4 * 8 : Int) = 16 + 16 := rfl
            rw [h, Int.add_mul, Int.add_mul]
          omega
        rw [hrhs] at hsum
        have hsum_div : sumRange (-(H : Int)) (2 * H) (fun j => sumVecs (fun x => absInt (G x - (4 * j + 2)))) ≤
            ((2 * H : Nat) : Int) * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) := by
          have h2H_cast : ((2 * H : Nat) : Int) = 2 * (H : Int) := by omega
          rw [h2H_cast, htarget_eq]; omega
        obtain ⟨j, hj⟩ := sumRange_exists_le (-(H : Int)) (2 * H) h2H_pos
          (fun j => sumVecs (fun x => absInt (G x - (4 * j + 2))))
          (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) hsum_div
        exact ⟨4 * j + 2, hj⟩
  obtain ⟨c, hc⟩ := hex_shift
  have h1 := hL_le c
  have h2 := Int.mul_le_mul_of_nonneg_left hc hM
  rw [Int.mul_comm M (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m)] at h2
  omega

/-! ## Section 3: Universal All-`d`, All-Rank Non-Subspace `m`-Plateaued `(m + d)`-Flat Rigidity -/

private theorem walshBool_not_gen {n : Nat} (g : Vec n → Bool) (a : Vec n) :
    walshBool (fun x => !g x) a = -walshBool g a := by
  unfold walshBool walsh
  have h : (fun x : Vec n => sign (!g x) * sign (dot a x)) =
      (fun x : Vec n => -(sign (g x) * sign (dot a x))) := by
    funext x; cases g x <;> cases dot a x <;> rfl
  rw [h]; exact sumVecs_neg _

private theorem int_pow_le_of_le {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have he : b = a + (b - a) := by omega
  rw [he, int_pow_add]
  have hp1 := int_pow_pos a
  have hp2 := int_pow_pos (b - a)
  have h1 : (2 : Int) ^ a * 1 ≤ (2 : Int) ^ a * (2 : Int) ^ (b - a) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_one] at h1; exact h1

/-- Coordinate-form all-`d`, all-rank `m`-plateaued `(m + d)`-flat gap theorem. -/
theorem non_subspace_m_plateaued_all_d_coord_gap (m d : Nat) (hd : 1 ≤ d) (hmd : d < m)
    {b f : Vec (2 * m) → Bool} (hb : isBent m b)
    (hb0 : walshBool b (zeroVec (2 * m)) = (2 : Int) ^ m)
    (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)) =
      b (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v)))
    (hplat : isMPlateauedD m d (fun v : Vec (m + d) =>
      b (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))))
    (Δ : Int) (hΔ : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    2 * (2 : Int) ^ (2 * m) ≤
      ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ +
      ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
  have hkl : (m - d) + (m + d) = 2 * m := by omega
  have hpos := int_pow_pos m
  have h2d_ge4 : (4 : Int) ≤ (2 : Int) ^ (2 * d) := by
    have h4 : (4 : Int) = (2 : Int) ^ 2 := rfl
    rw [h4]; exact int_pow_le_of_le (by omega)
  have hmd_ge_2d : (2 : Int) ^ (2 * d) ≤ (2 : Int) ^ (m + d) := int_pow_le_of_le (by omega)
  have h2m_sq : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
    have he : 2 * m = m + m := by omega
    rw [he, int_pow_add]
  by_cases hbig : (2 : Int) ^ m ≤ Δ
  · have h1 : (2 : Int) ^ m * (2 : Int) ^ m ≤ (2 : Int) ^ m * Δ :=
      Int.mul_le_mul_of_nonneg_left hbig (by omega)
    have h2 : 2 * ((2 : Int) ^ m * Δ) ≤ ((2 : Int) ^ (2 * d) - 2) * ((2 : Int) ^ m * Δ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) hΔ)
    have h3 : 0 ≤ ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hΔ hΔ)
    rw [h2m_sq, Int.mul_assoc ((2 : Int) ^ (2 * d) - 2) ((2 : Int) ^ m) Δ]
    omega
  · have hlt : ∀ a : Vec (2 * m), -((2 : Int) ^ (m + 1)) < walshBool f a ∧ walshBool f a < (2 : Int) ^ (m + 1) := by
      intro a; have hc := hcap a
      have hp1 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
      omega
    obtain ⟨hβ0, hg_bal⟩ := flat_forces_slice_weight_and_balanced hkl hb hb0 hbal hagree hlt
    let β : Vec (m + d) → Bool := fun v => b (castVec hkl (appendVec (zeroVec (m - d)) v))
    let g : Vec (m + d) → Bool := fun v => f (castVec hkl (appendVec (zeroVec (m - d)) v))
    change isMPlateauedD m d β at hplat
    change walshBool β (zeroVec (m + d)) = (2 : Int) ^ m at hβ0
    have hl1 := m_plateaued_all_d_all_rank_l1_bound m d (by omega) hd hplat hβ0 (fun v => sign (g v)) 1 (by omega)
      (by
        unfold isBalanced walshBool walsh at hg_bal
        rw [sumVecs_congr (fun v => by rw [dot_zero_left, sign_false, Int.mul_one])] at hg_bal
        exact hg_bal)
      (fun v => by cases hgv : g v <;> simp [sign, hgv])
    rw [Int.mul_one] at hl1
    have hin_bd : ∀ a : Vec (m + d), walshBool β a ≠ 0 →
        -((2 : Int) ^ m + Δ) ≤ walshBool g a ∧ walshBool g a ≤ (2 : Int) ^ m + Δ := by
      intro a hne
      have hsb_all : ∀ c1 : Vec (m - d),
          bentSign b (castVec hkl (appendVec c1 a)) = platSignD m d β a := by
        intro c1
        have hp := poisson_bent_flat hkl hb a
        change (2 : Int) ^ m * sumVecs (fun u : Vec (m - d) => bentSign b (castVec hkl (appendVec u a))) =
            (2 : Int) ^ (m - d) * walshBool β a at hp
        rw [platSignD_mul hplat a] at hp
        have hsum_eq : sumVecs (fun u : Vec (m - d) => bentSign b (castVec hkl (appendVec u a))) =
            (2 : Int) ^ (m - d) * platSignD m d β a := by
          have h1 : (2 : Int) ^ m * sumVecs (fun u : Vec (m - d) => bentSign b (castVec hkl (appendVec u a))) =
              (2 : Int) ^ m * ((2 : Int) ^ (m - d) * platSignD m d β a) := by
            rw [hp, Int.mul_left_comm]
          exact Int.eq_of_mul_eq_mul_left (by omega) h1
        have hps : platSignD m d β a = 1 ∨ platSignD m d β a = -1 := by
          rcases platSignD_cases m d β a with h | h | h
          · exfalso; exact ((platSignD_ne_zero_iff hplat a).mpr hne) h
          · exact Or.inl h
          · exact Or.inr h
        rcases hps with h1 | hm1
        · rw [h1, Int.mul_one] at hsum_eq
          rw [h1]
          apply Classical.byContradiction; intro hne1
          have hneg1 : bentSign b (castVec hkl (appendVec c1 a)) = -1 := by
            rcases bentSign_cases b (castVec hkl (appendVec c1 a)) with h | h <;> omega
          have hle : sumVecs (fun u : Vec (m - d) => bentSign b (castVec hkl (appendVec u a))) ≤
              sumVecs (fun u : Vec (m - d) => if u = c1 then (-1 : Int) else 1) := by
            apply sumVecs_mono; intro u
            by_cases hu : u = c1
            · rw [if_pos hu, hu, hneg1]; omega
            · rw [if_neg hu]; rcases bentSign_cases b (castVec hkl (appendVec u a)) with h | h <;> omega
          have hrhs : sumVecs (fun u : Vec (m - d) => if u = c1 then (-1 : Int) else 1) =
              (2 : Int) ^ (m - d) - 2 := by
            have hdecomp : sumVecs (fun u : Vec (m - d) => if u = c1 then (-1 : Int) else 1) =
                sumVecs (fun _ : Vec (m - d) => (1 : Int)) +
                sumVecs (fun u : Vec (m - d) => if u = c1 then (-2 : Int) else 0) := by
              rw [← sumVecs_add]; apply sumVecs_congr; intro u; split <;> omega
            rw [hdecomp, sumVecs_const, Int.mul_one, sumVecs_ite_eq c1]; omega
          omega
        · rw [hm1] at hsum_eq ⊢
          apply Classical.byContradiction; intro hnem1
          have hpos1 : bentSign b (castVec hkl (appendVec c1 a)) = 1 := by
            rcases bentSign_cases b (castVec hkl (appendVec c1 a)) with h | h <;> omega
          have hge : sumVecs (fun u : Vec (m - d) => if u = c1 then (1 : Int) else -1) ≤
              sumVecs (fun u : Vec (m - d) => bentSign b (castVec hkl (appendVec u a))) := by
            apply sumVecs_mono; intro u
            by_cases hu : u = c1
            · rw [if_pos hu, hu, hpos1]; omega
            · rw [if_neg hu]; rcases bentSign_cases b (castVec hkl (appendVec u a)) with h | h <;> omega
          have hlhs : sumVecs (fun u : Vec (m - d) => if u = c1 then (1 : Int) else -1) =
              -((2 : Int) ^ (m - d)) + 2 := by
            have hdecomp : sumVecs (fun u : Vec (m - d) => if u = c1 then (1 : Int) else -1) =
                sumVecs (fun _ : Vec (m - d) => (-1 : Int)) +
                sumVecs (fun u : Vec (m - d) => if u = c1 then (2 : Int) else 0) := by
              rw [← sumVecs_add]; apply sumVecs_congr; intro u; split <;> omega
            rw [hdecomp, sumVecs_const, sumVecs_ite_eq c1]; omega
          omega
      have hfm := flat_modification_walsh hkl hb hagree (zeroVec (m - d)) a
      change walshBool f (castVec hkl (appendVec (zeroVec (m - d)) a)) =
          (2 : Int) ^ m * bentSign b (castVec hkl (appendVec (zeroVec (m - d)) a)) - (walshBool β a - walshBool g a) at hfm
      rw [hsb_all (zeroVec (m - d)), platSignD_mul hplat a] at hfm
      have hc := hcap (castVec hkl (appendVec (zeroVec (m - d)) a))
      omega
    have hout_bd : ∀ a : Vec (m + d), walshBool β a = 0 →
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
    -- Parseval on g: 2^(2d) * 2^(2m) ≤ (2^m + Δ) * ((2^(2d) - 2) * 2^m) + (2^(m+d) - 2^(2d)) * Δ^2!
    have hpg := parseval_bool g
    have hg0 : walshBool g (zeroVec (m + d)) = 0 := hg_bal
    have hpt : ∀ a : Vec (m + d),
        walshBool g a * walshBool g a ≤
        ((2 : Int) ^ m + Δ) * (if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walshBool g a) else 0) +
        (if walshBool β a = 0 then Δ * Δ else 0) := by
      intro a
      by_cases h0 : walshBool β a = 0
      · rw [if_neg (by intro hc; exact hc.1 h0), Int.mul_zero, Int.zero_add, if_pos h0]
        have ho := hout_bd a h0
        have hnn : 0 ≤ (Δ - walshBool g a) * (Δ + walshBool g a) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (walshBool g a) Δ] at hnn; omega
      · rw [if_neg h0, Int.add_zero]
        by_cases ha0 : a = zeroVec (m + d)
        · rw [if_neg (by intro hc; exact hc.2 ha0), ha0, hg0]; omega
        · rw [if_pos ⟨h0, ha0⟩]
          exact sq_le_mul_absInt (hin_bd a h0)
    have hsum := sumVecs_mono hpt
    rw [hpg, sumVecs_add, sumVecs_mul_left] at hsum
    have hcnt0 : sumVecs (fun a : Vec (m + d) => if walshBool β a = 0 then Δ * Δ else 0) =
        ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
      have h1 : sumVecs (fun a : Vec (m + d) => if walshBool β a = 0 then (1 : Int) else 0) =
          (2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d) := by
        have htot : sumVecs (fun a : Vec (m + d) => if walshBool β a = 0 then (1 : Int) else 0) +
            sumVecs (fun a : Vec (m + d) => platSignD m d β a * platSignD m d β a) =
            sumVecs (fun _ : Vec (m + d) => (1 : Int)) := by
          rw [← sumVecs_add]; apply sumVecs_congr; intro a
          by_cases h0 : walshBool β a = 0
          · have hpa : platSignD m d β a = 0 := by
              apply Classical.byContradiction; intro hne
              exact ((platSignD_ne_zero_iff hplat a).mp hne) h0
            rw [if_pos h0, hpa]; decide
          · have hpa : platSignD m d β a = 1 ∨ platSignD m d β a = -1 := by
              rcases platSignD_cases m d β a with h | h | h
              · exfalso; exact ((platSignD_ne_zero_iff hplat a).mpr h0) h
              · exact Or.inl h
              · exact Or.inr h
            rw [if_neg h0]; rcases hpa with h | h <;> rw [h] <;> decide
        rw [m_plateaued_all_d_support_size hplat, sumVecs_const, Int.mul_one] at htot
        omega
      have h2 : sumVecs (fun a : Vec (m + d) => if walshBool β a = 0 then Δ * Δ else 0) =
          sumVecs (fun a : Vec (m + d) => (Δ * Δ) * (if walshBool β a = 0 then (1 : Int) else 0)) := by
        apply sumVecs_congr; intro a; split <;> simp
      rw [h2, sumVecs_mul_left, h1, Int.mul_comm]
    rw [hcnt0] at hsum
    change sumVecs (fun a : Vec (m + d) =>
          if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walshBool g a) else 0) ≤
        ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m at hl1
    have hmul_l1 : ((2 : Int) ^ m + Δ) * sumVecs (fun a : Vec (m + d) =>
          if walshBool β a ≠ 0 ∧ a ≠ zeroVec (m + d) then absInt (walshBool g a) else 0) ≤
        ((2 : Int) ^ m + Δ) * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) :=
      Int.mul_le_mul_of_nonneg_left hl1 (by omega)
    have h2md2 : (2 : Int) ^ (2 * (m + d)) = (2 : Int) ^ (2 * d) * (2 : Int) ^ (2 * m) := by
      have he : 2 * (m + d) = 2 * d + 2 * m := by omega
      rw [he, int_pow_add]
    have hexp1 : ((2 : Int) ^ m + Δ) * (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m) =
        ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ (2 * m) +
        ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ := by
      rw [h2m_sq, Int.add_mul,
          Int.mul_left_comm ((2 : Int) ^ m) ((2 : Int) ^ (2 * d) - 2) ((2 : Int) ^ m),
          Int.mul_comm Δ (((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m)]
    have hsub : (2 : Int) ^ (2 * d) * (2 : Int) ^ (2 * m) -
        ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ (2 * m) = 2 * (2 : Int) ^ (2 * m) := by
      rw [Int.sub_mul]; omega
    rw [h2md2] at hsum
    rw [hexp1] at hmul_l1
    omega

/-- **THEOREM 3 (`non_subspace_m_plateaued_all_d_gap` — Affine-Invariant All-`d`, All-Rank `(m + d)`-Flat Gap):**
    For EVERY `d ≥ 1`, EVERY `m > d`, EVERY bent `b : Vec (2*m) → Bool`, EVERY affine `(m + d)`-flat `A`
    on which `b|_A` is `m`-plateaued (**ZERO** subspace assumption, **ANY** support rank!), and EVERY
    balanced `f` agreeing with `b` outside `A` with `|W_f(a)| ≤ 2^m + Δ` (`Δ ≥ 0`):
    `2 * 2^(2m) ≤ (2^(2d) - 2) * 2^m * Δ + (2^(m + d) - 2^(2d)) * Δ^2`! -/
theorem non_subspace_m_plateaued_all_d_gap (m d : Nat) (hd : 1 ≤ d) (hmd : d < m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (hplat : isMPlateauedD m d (fun v : Vec (m + d) =>
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v)))))
    (Δ : Int) (hΔ : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    2 * (2 : Int) ^ (2 * m) ≤
      ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * Δ +
      ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := by
  let b' := fun x => b (T.apply x)
  let f' := fun x => f (T.apply x)
  have hb' : isBent m b' := isBent_comp_affine T b hb
  have hbal' : isBalanced (2 * m) f' := isBalanced_comp_affine T f hbal
  have hcap' : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f' a ∧ walshBool f' a ≤ (2 : Int) ^ m + Δ :=
    walshBool_bound_comp_affine T f ((2 : Int) ^ m + Δ) hcap
  have hsb := bentSign_val hb' (zeroVec (2 * m))
  rcases bentSign_cases b' (zeroVec (2 * m)) with hp | hmn
  · rw [hp, Int.mul_one] at hsb
    exact non_subspace_m_plateaued_all_d_coord_gap m d hd hmd hb' hsb hbal' hagree hplat Δ hΔ hcap'
  · rw [hmn] at hsb
    have hnb0 : walshBool (fun x => !b' x) (zeroVec (2 * m)) = (2 : Int) ^ m := by
      have hw := walshBool_not_gen b' (zeroVec (2 * m)); omega
    have hnf_bal : isBalanced (2 * m) (fun x => !f' x) := by
      unfold isBalanced at hbal' ⊢; rw [walshBool_not_gen, hbal']; rfl
    have hnf_plat : isMPlateauedD m d (fun v : Vec (m + d) =>
        !b' (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) := by
      intro a
      have hw := walshBool_not_gen (fun v : Vec (m + d) =>
        b' (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v))) a
      rw [hw]
      rcases hplat a with h0 | hp | hneg
      · left; dsimp only [b']; omega
      · right; right; dsimp only [b']; omega
      · right; left; dsimp only [b']; omega
    have hnf_cap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool (fun x => !f' x) a ∧
        walshBool (fun x => !f' x) a ≤ (2 : Int) ^ m + Δ := by
      intro a; have hw := walshBool_not_gen f' a; have hc := hcap' a; omega
    exact non_subspace_m_plateaued_all_d_coord_gap m d hd hmd (bent_not hb') hnb0 hnf_bal
      (fun u v hu => by dsimp only [b', f']; rw [hagree u v hu]) hnf_plat Δ hΔ hnf_cap

/-- **THEOREM 4 (`non_subspace_m_plateaued_all_d_nl_le_of_gap` — General All-`d`, All-Rank Nonlinearity Bridge):** -/
theorem non_subspace_m_plateaued_all_d_nl_le_of_gap (m d : Nat) (hd : 1 ≤ d) (hmd : d < m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (hplat : isMPlateauedD m d (fun v : Vec (m + d) =>
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec (zeroVec (m - d)) v)))))
    (k : Int) (hk : 0 ≤ k)
    (hstrict : ((2 : Int) ^ (2 * d) - 2) * (2 : Int) ^ m * (4 * k) +
               ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * ((4 * k) * (4 * k)) <
               2 * (2 : Int) ^ (2 * m))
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
  have hgap := non_subspace_m_plateaued_all_d_gap m d hd hmd T b f hb hbal hagree hplat (4 * k) (by omega) hcap
  omega

/-! ## Section 4: Concrete All-Rank `d = 3` Non-Subspace Corollaries (`n = 16, 18, 20` & All `n ≥ 18`) -/

/-- **THEOREM 5 (`flat_m3_plateaued_all_rank_n16_nl_le_32636`):**
    On EVERY `m`-plateaued `11`-flat at `n = 16` (**ZERO** subspace assumption, ANY rank!):
    `nl(f) ≤ 32636` (`-4`). -/
theorem flat_m3_plateaued_all_rank_n16_nl_le_32636 (T : AffineEquiv 16) (b f : Vec 16 → Bool)
    (hb : isBent 8 b) (hbal : isBalanced 16 f)
    (hagree : ∀ (u : Vec 5) (v : Vec 11), u ≠ zeroVec 5 →
      f (T.apply (castVec (by decide : 5 + 11 = 16) (appendVec u v))) =
      b (T.apply (castVec (by decide : 5 + 11 = 16) (appendVec u v))))
    (hplat : isMPlateauedD 8 3 (fun v : Vec 11 =>
      b (T.apply (castVec (by decide : 5 + 11 = 16) (appendVec (zeroVec 5) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast 16 f nl) :
    nl ≤ 32636 := by
  have h := non_subspace_m_plateaued_all_d_nl_le_of_gap 8 3 (by decide) (by decide)
    T b f hb hbal hagree hplat 1 (by decide)
    (by
      have h3 : (2 : Int) ^ 3 = 8 := rfl
      have h6 : (2 : Int) ^ (2 * 3) = 64 := rfl
      have h8 : (2 : Int) ^ 8 = 256 := rfl
      have h11 : (2 : Int) ^ (8 + 3) = (2 : Int) ^ 8 * (2 : Int) ^ 3 := int_pow_add 2 8 3
      have h16 : (2 : Int) ^ 16 = (2 : Int) ^ 8 * (2 : Int) ^ 8 := int_pow_add 2 8 8
      rw [h16, h11, h8, h6, h3]; omega)
    nl hnl
  have h8 : (2 : Int) ^ 8 = 256 := rfl
  have h7 : (2 : Int) ^ 7 = 128 := rfl
  have h15 : (2 : Int) ^ 15 = (2 : Int) ^ 8 * (2 : Int) ^ 7 := int_pow_add 2 8 7
  rw [h15, h8, h7] at h; omega

/-- **THEOREM 6 (`flat_m3_plateaued_all_rank_n18_nl_le_130810`):**
    On EVERY `m`-plateaued `12`-flat at `n = 18` (**ZERO** subspace assumption, ANY rank!):
    `nl(f) ≤ 130810` (`-6`). -/
theorem flat_m3_plateaued_all_rank_n18_nl_le_130810 (T : AffineEquiv 18) (b f : Vec 18 → Bool)
    (hb : isBent 9 b) (hbal : isBalanced 18 f)
    (hagree : ∀ (u : Vec 6) (v : Vec 12), u ≠ zeroVec 6 →
      f (T.apply (castVec (by decide : 6 + 12 = 18) (appendVec u v))) =
      b (T.apply (castVec (by decide : 6 + 12 = 18) (appendVec u v))))
    (hplat : isMPlateauedD 9 3 (fun v : Vec 12 =>
      b (T.apply (castVec (by decide : 6 + 12 = 18) (appendVec (zeroVec 6) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast 18 f nl) :
    nl ≤ 130810 := by
  have h := non_subspace_m_plateaued_all_d_nl_le_of_gap 9 3 (by decide) (by decide)
    T b f hb hbal hagree hplat 2 (by decide)
    (by
      have h3 : (2 : Int) ^ 3 = 8 := rfl
      have h6 : (2 : Int) ^ (2 * 3) = 64 := rfl
      have h9 : (2 : Int) ^ 9 = 512 := rfl
      have h12 : (2 : Int) ^ (9 + 3) = (2 : Int) ^ 9 * (2 : Int) ^ 3 := int_pow_add 2 9 3
      have h18 : (2 : Int) ^ 18 = (2 : Int) ^ 9 * (2 : Int) ^ 9 := int_pow_add 2 9 9
      rw [h18, h12, h9, h6, h3]; omega)
    nl hnl
  have h9 : (2 : Int) ^ 9 = 512 := rfl
  have h8 : (2 : Int) ^ 8 = 256 := rfl
  have h17 : (2 : Int) ^ 17 = (2 : Int) ^ 9 * (2 : Int) ^ 8 := int_pow_add 2 9 8
  rw [h17, h9, h8] at h; omega

/-- **THEOREM 7 (`flat_m3_plateaued_all_rank_n20_nl_le_523768`):**
    On EVERY `m`-plateaued `13`-flat at `n = 20` (**ZERO** subspace assumption, ANY rank!):
    `nl(f) ≤ 523768` (`-8`). -/
theorem flat_m3_plateaued_all_rank_n20_nl_le_523768 (T : AffineEquiv 20) (b f : Vec 20 → Bool)
    (hb : isBent 10 b) (hbal : isBalanced 20 f)
    (hagree : ∀ (u : Vec 7) (v : Vec 13), u ≠ zeroVec 7 →
      f (T.apply (castVec (by decide : 7 + 13 = 20) (appendVec u v))) =
      b (T.apply (castVec (by decide : 7 + 13 = 20) (appendVec u v))))
    (hplat : isMPlateauedD 10 3 (fun v : Vec 13 =>
      b (T.apply (castVec (by decide : 7 + 13 = 20) (appendVec (zeroVec 7) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast 20 f nl) :
    nl ≤ 523768 := by
  have h := non_subspace_m_plateaued_all_d_nl_le_of_gap 10 3 (by decide) (by decide)
    T b f hb hbal hagree hplat 3 (by decide)
    (by
      have h3 : (2 : Int) ^ 3 = 8 := rfl
      have h5 : (2 : Int) ^ 5 = 32 := rfl
      have h6 : (2 : Int) ^ (2 * 3) = 64 := rfl
      have h10 : (2 : Int) ^ 10 = (2 : Int) ^ 5 * (2 : Int) ^ 5 := int_pow_add 2 5 5
      have h13 : (2 : Int) ^ (10 + 3) = (2 : Int) ^ 10 * (2 : Int) ^ 3 := int_pow_add 2 10 3
      have h20 : (2 : Int) ^ 20 = (2 : Int) ^ 10 * (2 : Int) ^ 10 := int_pow_add 2 10 10
      rw [h20, h13, h10, h6, h5, h3]; omega)
    nl hnl
  have h5 : (2 : Int) ^ 5 = 32 := rfl
  have h4 : (2 : Int) ^ 4 = 16 := rfl
  have h9 : (2 : Int) ^ 9 = (2 : Int) ^ 5 * (2 : Int) ^ 4 := int_pow_add 2 5 4
  have h10 : (2 : Int) ^ 10 = (2 : Int) ^ 5 * (2 : Int) ^ 5 := int_pow_add 2 5 5
  have h19 : (2 : Int) ^ 19 = (2 : Int) ^ 10 * (2 : Int) ^ 9 := int_pow_add 2 10 9
  rw [h19, h10, h9, h5, h4] at h; omega

/-- **THEOREM 8 (`flat_m3_plateaued_all_rank_minus6_from18`):**
    For EVERY `m ≥ 9` (`n = 2*m ≥ 18`), EVERY bent `b : Vec (2*m) → Bool`, EVERY `m`-plateaued
    `(m + 3)`-flat `A` (**ZERO** subspace assumption, **ANY** support rank!), and EVERY balanced `f`
    agreeing with `b` outside `A`: `nl(f) ≤ 2^(2m - 1) - 2^(m - 1) - 6`! -/
theorem flat_m3_plateaued_all_rank_minus6_from18 (m : Nat) (hm : 9 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 3)) (v : Vec (m + 3)), u ≠ zeroVec (m - 3) →
      f (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec u v))))
    (hplat : isMPlateauedD m 3 (fun v : Vec (m + 3) =>
      b (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec (zeroVec (m - 3)) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 6 := by
  apply non_subspace_m_plateaued_all_d_nl_le_of_gap m 3 (by decide) (by omega)
    T b f hb hbal hagree hplat 2 (by decide) _ nl hnl
  have hm9 : (512 : Int) ≤ (2 : Int) ^ m := by
    have h512 : (512 : Int) = (2 : Int) ^ 9 := rfl
    rw [h512]; exact int_pow_le_of_le hm
  have h2m : (2 : Int) ^ (2 * m) = (2 : Int) ^ m * (2 : Int) ^ m := by
    have he : 2 * m = m + m := by omega
    rw [he, int_pow_add]
  have hm3 : (2 : Int) ^ (m + 3) = (2 : Int) ^ m * 8 := by
    rw [int_pow_add]; rfl
  have h6 : (2 : Int) ^ (2 * 3) = 64 := rfl
  have hsq : (512 : Int) * (2 : Int) ^ m ≤ (2 : Int) ^ (2 * m) := by
    rw [h2m]; exact Int.mul_le_mul_of_nonneg_right hm9 (by have := int_pow_pos m; omega)
  rw [hm3, h6]; omega

end AllDPlateauedRigidity

#print axioms AllDPlateauedRigidity.m_plateaued_all_d_sign_sum_mod4
#print axioms AllDPlateauedRigidity.m_plateaued_all_d_all_rank_l1_bound
#print axioms AllDPlateauedRigidity.non_subspace_m_plateaued_all_d_gap
#print axioms AllDPlateauedRigidity.non_subspace_m_plateaued_all_d_nl_le_of_gap
#print axioms AllDPlateauedRigidity.flat_m3_plateaued_all_rank_n16_nl_le_32636
#print axioms AllDPlateauedRigidity.flat_m3_plateaued_all_rank_n18_nl_le_130810
#print axioms AllDPlateauedRigidity.flat_m3_plateaued_all_rank_n20_nl_le_523768
#print axioms AllDPlateauedRigidity.flat_m3_plateaued_all_rank_minus6_from18
