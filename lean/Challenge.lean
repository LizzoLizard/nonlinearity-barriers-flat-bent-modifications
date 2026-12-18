/-
  Challenge.lean: the 21 headline theorem statements from
  "Nonlinearity Barriers for Flat Modifications of Bent Functions", with `sorry` placeholders.

  Imports only `ChallengeDefs`. The comparator check (`config.json`, `check_comparator.sh`)
  verifies that `Solution.lean` proves these exact statements over identical definitions
  using only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/
import ChallengeDefs

namespace FlatBentRigidityChallenge

/-! ## Section 3: Universal Flat Rigidity Hierarchy -/

/-- Exact Dobbertin rigidity on every affine `m`-flat (Theorem 3.1). -/
theorem m_flat_dobbertin_exact (m : Nat) (hm : 2 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u v : Vec m), u ≠ zeroVec m →
      f (T.apply (castVec (by omega : m + m = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : m + m = 2 * m) (appendVec u v))))
    (NL_m : Int) (hNL_pos : 0 < NL_m)
    (hNL_bound : ∀ g : Vec m → Bool, isBalanced m g → ¬ hasNonlinearityAtLeast m g (NL_m + 1))
    (d : Int) (hd : hasNonlinearityAtLeast (2 * m) f d) :
    d ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ m + NL_m := sorry

/-- Sharp exponential gap `(2^m - 1) Δ^2 ≥ 2^(2m)` on every affine `(m+1)`-flat (Theorem 3.2). -/
theorem m1_flat_exp_gap (m : Nat) (hm : 3 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 1)) (v : Vec (m + 1)), u ≠ zeroVec (m - 1) →
      f (T.apply (castVec (by omega : (m - 1) + (m + 1) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 1) + (m + 1) = 2 * m) (appendVec u v))))
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    ((2 : Int) ^ m - 1) * (Δ * Δ) ≥ (2 : Int) ^ (2 * m) := sorry

/-- Exact Dobbertin bound `nl(f) ≤ 2010` on every affine `7`-flat at `n = 12` (Theorem 3.2). -/
theorem flat_m1_n12_nl_le_2010 (T : AffineEquiv 12) (b f : Vec 12 → Bool)
    (hb : isBent 6 b) (hbal : isBalanced 12 f)
    (hagree : ∀ (u : Vec 5) (v : Vec 7), u ≠ zeroVec 5 →
      f (T.apply (castVec (by omega : 5 + 7 = 12) (appendVec u v))) =
      b (T.apply (castVec (by omega : 5 + 7 = 12) (appendVec u v))))
    (d : Int) (hd : hasNonlinearityAtLeast 12 f d) : d ≤ 2010 := sorry

/-- General `(m+d)`-flat exponential gap (Theorem 3.3). -/
theorem general_flat_exp_gap (m d : Nat) (hm : 2 ≤ m) (hd : d < m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    ((2 : Int) ^ (2 * d + 2) - 2) * ((2 : Int) ^ (m + d) - 1) * (Δ * Δ) ≥ (2 : Int) ^ (2 * m) := sorry

/-- General `(m+d)`-flat nonlinearity barrier up to `3d + 2r + 2 ≤ m` (Theorem 3.3). -/
theorem general_flat_third_barrier (m d r : Nat) (hm : 3 ≤ m) (hd : d < m) (hr : 2 ≤ r)
    (hdim : 3 * d + 2 * r + 2 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - ((2 : Int) ^ (r - 1) + 2) := sorry

/-! ## Section 4: The K_6 Degree Rule and Exact d = 2 Box-Walsh Inequality -/

/-- Exact `d = 2` weighted balanced `L_1` Walsh bound `∑ |W_p(a)| ≤ 48M` (Theorem 4.1). -/
theorem n4_weighted_balanced_l1_le_48M (p : Vec 4 → Int) (M : Int) (hM : 0 ≤ M)
    (hsum0 : sumVecs p = 0) (hbnd : ∀ u : Vec 4, -M ≤ p u ∧ p u ≤ M) :
    sumVecs (fun a : Vec 4 => iabs (walsh p a)) ≤ 48 * M := sorry

/-- Exact `d = 2` Box-Walsh inequality `∑ W_p(a)^2 ≤ 192M^2 + 12Δ^2` (Theorem 4.2). -/
theorem n4_box_walsh_exact (p : Vec 4 → Int) (M Δ : Int) (hM : 0 ≤ M) (hΔ0 : 0 ≤ Δ)
    (hΔ : 2 * Δ ≤ M) (hsum0 : sumVecs p = 0)
    (hbnd : ∀ u : Vec 4, -M ≤ p u ∧ p u ≤ M)
    (hcap : ∀ a : Vec 4, -(4 * M + Δ) ≤ walsh p a ∧ walsh p a ≤ 4 * M + Δ) :
    sumVecs (fun a : Vec 4 => walsh p a * walsh p a) ≤ 192 * (M * M) + 12 * (Δ * Δ) := sorry

/-- Sharp subspace `(m+2)`-flat gap `(2^m - 1) Δ^2 ≥ 2^(2m)` for all `m ≥ 6` (Corollary 4.4). -/
theorem m2_subspace_sharp_exp_gap (m : Nat) (hm : 6 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 2)) (v : Vec (m + 2)), u ≠ zeroVec (m - 2) →
      f (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec u v))))
    (hsupp : ∀ (z : Vec 4) (c : Vec (m - 2)), c ≠ zeroVec (m - 2) →
      walshBool (fun v : Vec (m + 2) =>
        b (T.apply (castVec (by omega : (m - 2) + (m + 2) = 2 * m) (appendVec (zeroVec (m - 2)) v))))
        (castVec (by omega : 4 + (m - 2) = m + 2) (appendVec z c)) = 0)
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    ((2 : Int) ^ m - 1) * (Δ * Δ) ≥ (2 : Int) ^ (2 * m) := sorry

/-- Exact Dobbertin bound `nl(f) ≤ 2010` on every subspace `8`-flat at `n = 12` (Corollary 4.4). -/
theorem flat_m2_subspace_n12_nl_le_2010 (T : AffineEquiv 12) (b f : Vec 12 → Bool)
    (hb : isBent 6 b) (hbal : isBalanced 12 f)
    (hagree : ∀ (u : Vec 4) (v : Vec 8), u ≠ zeroVec 4 →
      f (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec u v))) =
      b (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec u v))))
    (hsupp : ∀ (z : Vec 4) (c : Vec 4), c ≠ zeroVec 4 →
      walshBool (fun v : Vec 8 =>
        b (T.apply (castVec (by decide : 4 + 8 = 12) (appendVec (zeroVec 4) v))))
        (castVec (by decide : 4 + 4 = 8) (appendVec z c)) = 0)
    (nl : Int) (hnl : hasNonlinearityAtLeast 12 f nl) :
    nl ≤ 2010 := sorry

/-! ## Section 5: Non-Subspace, Arbitrary-Rank m-Plateaued Rigidity -/

/-- Uniform mod-4 sign-sum congruence for arbitrary-rank `m`-plateaued functions (Theorem 5.1(1)). -/
theorem m_plateaued_all_d_sign_sum_mod4 (m d : Nat) (hd : 1 ≤ d)
    {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β)
    (s : Vec (m + d) → Int)
    (hs_supp : ∀ a : Vec (m + d), walshBool β a = 0 → s a = 0)
    (hs_pm : ∀ a : Vec (m + d), walshBool β a ≠ 0 → s a = 1 ∨ s a = -1) :
    (∀ x : Vec (m + d), (4 : Int) ∣ sumVecs (fun a : Vec (m + d) => s a * sign (dot a x))) ∨
    (∀ x : Vec (m + d), (4 : Int) ∣ (sumVecs (fun a : Vec (m + d) => s a * sign (dot a x)) - 2)) := sorry

/-- Universal non-subspace, arbitrary-rank `m`-plateaued gap for all `d ≥ 1` (Theorem 5.1(3)). -/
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
      ((2 : Int) ^ (m + d) - (2 : Int) ^ (2 * d)) * (Δ * Δ) := sorry

/-- Arbitrary-rank non-subspace `m`-plateaued `(m+3)`-flat `-6` barrier for all `m ≥ 9` (Section 5). -/
theorem flat_m3_plateaued_all_rank_minus6_from18 (m : Nat) (hm : 9 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 3)) (v : Vec (m + 3)), u ≠ zeroVec (m - 3) →
      f (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec u v))))
    (hplat : isMPlateauedD m 3 (fun v : Vec (m + 3) =>
      b (T.apply (castVec (by omega : (m - 3) + (m + 3) = 2 * m) (appendVec (zeroVec (m - 3)) v)))))
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 6 := sorry

/-- Non-subspace `|S_64(b,A)| ≤ 4` rigidity: `nl(f) ≤ 2010` at `n = 12` (Theorem 5.2). -/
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
    nl ≤ 2010 := sorry

/-- Non-subspace `|S_{2^m}(b,A)| ≤ 4` `-6` barrier for all `m ≥ 7` (Theorem 5.2). -/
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
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - 6 := sorry

/-! ## Section 6: Universal Bent-Cone Theory and Unconditional d = 3 Closure -/

/-- General-`d` `k`-flat sum bound on the Bent Cone (Theorem 6.2(1)). -/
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
      (2 : Int) ^ k * S + ((2 : Int) ^ d - (2 : Int) ^ k) * E := sorry

/-- General-`d` `d`-flat Parseval perturbation bound (Theorem 6.2(2)). -/
theorem bent_cone_dflat_perturbation_all_d (d : Nat) (_hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (_hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ α : Vec (2 * d), α ≠ zeroVec (2 * d) → -E ≤ bentSign b α * walsh q α)
    (u0 : Vec (2 * d)) (L : Vec d → Vec (2 * d))
    (hlin : ∀ z1 z2 : Vec d, L (xorVec z1 z2) = xorVec (L z1) (L z2))
    (hinj : ∀ z1 z2 : Vec d, L z1 = L z2 → z1 = z2)
    (hH : ∀ z : Vec d, b (xorVec u0 (L z)) = false) :
    let SH := sumVecs (fun z : Vec d => q (xorVec u0 (L z)))
    let R := S - SH
    (2 : Int) ^ d * sumVecs (fun z : Vec d => q (xorVec u0 (L z)) * q (xorVec u0 (L z))) ≤
      S * S + ((2 : Int) ^ d - 1) * (E * E) - 2 * (S - E) * R + 2 * (R * R) := sorry

/-- Exact `E = 0` Bent-Cone bound for all `d ≥ 1` (Theorem 6.2(3)). -/
theorem bent_cone_eps_zero_all_d (d : Nat) (_hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → 0 ≤ bentSign b a * walsh q a) :
    (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S := sorry

/-- Large-`E` Bent-Cone bound for all `d ≥ 1` (Theorem 6.2(3)). -/
theorem bent_cone_large_eps_all_d (d : Nat) (hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hE0 : 0 ≤ E) (hlarge : ((2 : Int) ^ d - 2) * S ≤ 2 * ((2 : Int) ^ d - 1) * E)
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a) :
    (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S + ((2 : Int) ^ d - 1) * (E * E) := sorry

/-- Complete `d = 2` Bent-Cone bound for all bent `b : F_2^4 → F_2` and `0 ≤ E ≤ S` (Theorem 6.2(4)). -/
theorem bent_cone_d2_all_eps
    {b : Vec 4 → Bool} (hb : isBent 2 b) (hb0 : walshBool b (zeroVec 4) = 4)
    {q : Vec 4 → Int} {S E : Int}
    (hE0 : 0 ≤ E) (_hES : E ≤ S)
    (hnn : ∀ u : Vec 4, 0 ≤ q u)
    (hsupp : ∀ u : Vec 4, b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec 4, a ≠ zeroVec 4 → -E ≤ bentSign (m := 2) b a * walsh q a) :
    4 * sumVecs (fun u : Vec 4 => q u * q u) ≤ S * S + 3 * (E * E) := sorry

/-- Unconditional all-degree `d = 3` Bent Cone for `3E ≥ S` (Theorem 6.3, Case 2a). -/
theorem bent_cone_d3_all_eps_ge_one_third
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E) (hES : E ≤ S) (h3E : S ≤ 3 * E)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := sorry

/-- Complete unconditional all-degree, all-`E ≥ 0` closure of the `d = 3` Bent Cone (Theorem 6.3). -/
theorem bent_cone_d3_complete
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := sorry

end FlatBentRigidityChallenge
