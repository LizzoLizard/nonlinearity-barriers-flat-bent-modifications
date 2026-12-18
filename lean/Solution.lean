/-
  Solution.lean: kernel-checked proofs of all 21 headline statements in `Challenge.lean`.

  Imports `ChallengeDefs` and the six standalone proof modules (unchanged). Each module
  defines its elementary Boolean-function primitives independently; the first section
  establishes functional equalities (`funext`) bridging `ChallengeDefs` to each module,
  and every challenge theorem is then discharged directly by the corresponding certified theorem.
-/
import ChallengeDefs
import FlatBentRigidity
import GeneralRigidityExtensions
import D3AndPlateauedRigidity
import D3BentConeOneThird
import D3BentConeComplete
import AllDPlateauedRigidity

namespace FlatBentRigidityChallenge

/-! ## Bridge 1: `FlatBentRigidity` -/

private theorem fbr_zeroVec_fn : zeroVec = FlatBentRigidity.zeroVec := by funext n i; rfl
private theorem fbr_castVec_fn : @castVec = @FlatBentRigidity.castVec := by funext n m h v i; rfl
private theorem fbr_appendVec_fn : @appendVec = @FlatBentRigidity.appendVec := by funext k l u v i; rfl
private theorem fbr_xorVec_fn : @xorVec = @FlatBentRigidity.xorVec := by funext n x y i; rfl
private theorem fbr_sign_fn : sign = FlatBentRigidity.sign := by funext b; rfl
private theorem fbr_iabs_fn : iabs = FlatBentRigidity.iabs := by funext x; rfl

private theorem fbr_dot_eq : ∀ {n : Nat} (x y : Vec n), dot x y = FlatBentRigidity.dot x y
  | 0, _, _ => rfl
  | _ + 1, x, y => by rw [dot, FlatBentRigidity.dot, fbr_dot_eq]; rfl

private theorem fbr_dot_fn : @dot = @FlatBentRigidity.dot := by
  funext n x y; exact fbr_dot_eq x y

private theorem fbr_sumVecs_eq : ∀ {n : Nat} (F : Vec n → Int),
    sumVecs F = FlatBentRigidity.sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by rw [sumVecs, FlatBentRigidity.sumVecs, fbr_sumVecs_eq, fbr_sumVecs_eq]; rfl

private theorem fbr_sumVecs_fn : @sumVecs = @FlatBentRigidity.sumVecs := by
  funext n F; exact fbr_sumVecs_eq F

private theorem fbr_walsh_fn : @walsh = @FlatBentRigidity.walsh := by
  funext n F a; unfold walsh FlatBentRigidity.walsh
  rw [fbr_sumVecs_fn, fbr_dot_fn, fbr_sign_fn]

private theorem fbr_walshBool_fn : @walshBool = @FlatBentRigidity.walshBool := by
  funext n f a; unfold walshBool FlatBentRigidity.walshBool
  rw [fbr_walsh_fn, fbr_sign_fn]

private theorem fbr_isBalanced_fn : isBalanced = FlatBentRigidity.isBalanced := by
  funext n f; unfold isBalanced FlatBentRigidity.isBalanced
  rw [fbr_walshBool_fn, fbr_zeroVec_fn]

private theorem fbr_isBent_fn : isBent = FlatBentRigidity.isBent := by
  funext m b; unfold isBent FlatBentRigidity.isBent
  rw [fbr_walshBool_fn]

private theorem fbr_nl_fn : hasNonlinearityAtLeast = FlatBentRigidity.hasNonlinearityAtLeast := by
  funext n f d
  unfold hasNonlinearityAtLeast FlatBentRigidity.hasNonlinearityAtLeast
    hammingDist FlatBentRigidity.hammingDist affine FlatBentRigidity.affine
  rw [fbr_sumVecs_fn, fbr_dot_fn]

private def toFbrAff {n : Nat} (T : AffineEquiv n) : FlatBentRigidity.AffineEquiv n :=
  ⟨T.lin, T.linInv, T.lin_xor, T.left_inv, T.right_inv, T.shift⟩

private theorem toFbrAff_apply {n : Nat} (T : AffineEquiv n) (x : Vec n) :
    T.apply x = (toFbrAff T).apply x := rfl

/-! ## Bridge 2: `GeneralRigidityExtensions` -/

private theorem gre_zeroVec_fn : zeroVec = GeneralRigidityExtensions.zeroVec := by funext n i; rfl
private theorem gre_castVec_fn : @castVec = @GeneralRigidityExtensions.castVec := by funext n m h v i; rfl
private theorem gre_appendVec_fn : @appendVec = @GeneralRigidityExtensions.appendVec := by funext k l u v i; rfl
private theorem gre_xorVec_fn : @xorVec = @GeneralRigidityExtensions.xorVec := by funext n x y i; rfl
private theorem gre_sign_fn : sign = GeneralRigidityExtensions.sign := by funext b; rfl

private theorem gre_dot_eq : ∀ {n : Nat} (x y : Vec n), dot x y = GeneralRigidityExtensions.dot x y
  | 0, _, _ => rfl
  | _ + 1, x, y => by rw [dot, GeneralRigidityExtensions.dot, gre_dot_eq]; rfl

private theorem gre_dot_fn : @dot = @GeneralRigidityExtensions.dot := by
  funext n x y; exact gre_dot_eq x y

private theorem gre_sumVecs_eq : ∀ {n : Nat} (F : Vec n → Int),
    sumVecs F = GeneralRigidityExtensions.sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by rw [sumVecs, GeneralRigidityExtensions.sumVecs, gre_sumVecs_eq, gre_sumVecs_eq]; rfl

private theorem gre_sumVecs_fn : @sumVecs = @GeneralRigidityExtensions.sumVecs := by
  funext n F; exact gre_sumVecs_eq F

private theorem gre_walsh_fn : @walsh = @GeneralRigidityExtensions.walsh := by
  funext n F a; unfold walsh GeneralRigidityExtensions.walsh
  rw [gre_sumVecs_fn, gre_dot_fn, gre_sign_fn]

private theorem gre_walshBool_fn : @walshBool = @GeneralRigidityExtensions.walshBool := by
  funext n f a; unfold walshBool GeneralRigidityExtensions.walshBool
  rw [gre_walsh_fn, gre_sign_fn]

private theorem gre_isBalanced_fn : isBalanced = GeneralRigidityExtensions.isBalanced := by
  funext n f; unfold isBalanced GeneralRigidityExtensions.isBalanced
  rw [gre_walshBool_fn, gre_zeroVec_fn]

private theorem gre_isBent_fn : isBent = GeneralRigidityExtensions.isBent := by
  funext m b; unfold isBent GeneralRigidityExtensions.isBent
  rw [gre_walshBool_fn]

private theorem gre_bentSign_fn : @bentSign = @GeneralRigidityExtensions.bentSign := by
  funext m b a; unfold bentSign GeneralRigidityExtensions.bentSign
  rw [gre_walshBool_fn]

private theorem gre_nl_fn : hasNonlinearityAtLeast = GeneralRigidityExtensions.hasNonlinearityAtLeast := by
  funext n f d
  unfold hasNonlinearityAtLeast GeneralRigidityExtensions.hasNonlinearityAtLeast
    hammingDist GeneralRigidityExtensions.hammingDist affine GeneralRigidityExtensions.affine
  rw [gre_sumVecs_fn, gre_dot_fn]

private def toGreAff {n : Nat} (T : AffineEquiv n) : GeneralRigidityExtensions.AffineEquiv n :=
  ⟨T.lin, T.linInv, T.lin_xor, T.left_inv, T.right_inv, T.shift⟩

private theorem toGreAff_apply {n : Nat} (T : AffineEquiv n) (x : Vec n) :
    T.apply x = (toGreAff T).apply x := rfl

/-! ## Bridge 3: `D3AndPlateauedRigidity` -/

private theorem d3p_zeroVec_fn : zeroVec = D3AndPlateauedRigidity.zeroVec := by funext n i; rfl
private theorem d3p_xorVec_fn : @xorVec = @D3AndPlateauedRigidity.xorVec := by funext n x y i; rfl
private theorem d3p_sign_fn : sign = D3AndPlateauedRigidity.sign := by funext b; rfl

private theorem d3p_dot_eq : ∀ {n : Nat} (x y : Vec n), dot x y = D3AndPlateauedRigidity.dot x y
  | 0, _, _ => rfl
  | _ + 1, x, y => by rw [dot, D3AndPlateauedRigidity.dot, d3p_dot_eq]; rfl

private theorem d3p_dot_fn : @dot = @D3AndPlateauedRigidity.dot := by
  funext n x y; exact d3p_dot_eq x y

private theorem d3p_sumVecs_eq : ∀ {n : Nat} (F : Vec n → Int),
    sumVecs F = D3AndPlateauedRigidity.sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by rw [sumVecs, D3AndPlateauedRigidity.sumVecs, d3p_sumVecs_eq, d3p_sumVecs_eq]; rfl

private theorem d3p_sumVecs_fn : @sumVecs = @D3AndPlateauedRigidity.sumVecs := by
  funext n F; exact d3p_sumVecs_eq F

private theorem d3p_walsh_fn : @walsh = @D3AndPlateauedRigidity.walsh := by
  funext n F a; unfold walsh D3AndPlateauedRigidity.walsh
  rw [d3p_sumVecs_fn, d3p_dot_fn, d3p_sign_fn]

private theorem d3p_walshBool_fn : @walshBool = @D3AndPlateauedRigidity.walshBool := by
  funext n f a; unfold walshBool D3AndPlateauedRigidity.walshBool
  rw [d3p_walsh_fn, d3p_sign_fn]

private theorem d3p_isBent_fn : isBent = D3AndPlateauedRigidity.isBent := by
  funext m b; unfold isBent D3AndPlateauedRigidity.isBent
  rw [d3p_walshBool_fn]

private theorem d3p_bentSign_fn : @bentSign = @D3AndPlateauedRigidity.bentSign := by
  funext m b a; unfold bentSign D3AndPlateauedRigidity.bentSign
  rw [d3p_walshBool_fn]

/-! ## Bridge 4: `D3BentConeOneThird` -/

private theorem d3o_zeroVec_fn : zeroVec = D3BentConeOneThird.zeroVec := by funext n i; rfl
private theorem d3o_sign_fn : sign = D3BentConeOneThird.sign := by funext b; rfl

private theorem d3o_dot_eq : ∀ {n : Nat} (x y : Vec n), dot x y = D3BentConeOneThird.dot x y
  | 0, _, _ => rfl
  | _ + 1, x, y => by rw [dot, D3BentConeOneThird.dot, d3o_dot_eq]; rfl

private theorem d3o_dot_fn : @dot = @D3BentConeOneThird.dot := by
  funext n x y; exact d3o_dot_eq x y

private theorem d3o_sumVecs_eq : ∀ {n : Nat} (F : Vec n → Int),
    sumVecs F = D3BentConeOneThird.sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by rw [sumVecs, D3BentConeOneThird.sumVecs, d3o_sumVecs_eq, d3o_sumVecs_eq]; rfl

private theorem d3o_sumVecs_fn : @sumVecs = @D3BentConeOneThird.sumVecs := by
  funext n F; exact d3o_sumVecs_eq F

private theorem d3o_walsh_fn : @walsh = @D3BentConeOneThird.walsh := by
  funext n F a; unfold walsh D3BentConeOneThird.walsh
  rw [d3o_sumVecs_fn, d3o_dot_fn, d3o_sign_fn]

private theorem d3o_walshBool_fn : @walshBool = @D3BentConeOneThird.walshBool := by
  funext n f a; unfold walshBool D3BentConeOneThird.walshBool
  rw [d3o_walsh_fn, d3o_sign_fn]

private theorem d3o_isBent_fn : isBent = D3BentConeOneThird.isBent := by
  funext m b; unfold isBent D3BentConeOneThird.isBent
  rw [d3o_walshBool_fn]

private theorem d3o_bentSign_fn : @bentSign = @D3BentConeOneThird.bentSign := by
  funext m b a; unfold bentSign D3BentConeOneThird.bentSign
  rw [d3o_walshBool_fn]

/-! ## Bridge 5: `D3BentConeComplete` -/

private theorem d3c_zeroVec_fn : zeroVec = D3BentConeComplete.zeroVec := by funext n i; rfl
private theorem d3c_xorVec_fn : @xorVec = @D3BentConeComplete.xorVec := by funext n x y i; rfl
private theorem d3c_sign_fn : sign = D3BentConeComplete.sign := by funext b; rfl

private theorem d3c_dot_eq : ∀ {n : Nat} (x y : Vec n), dot x y = D3BentConeComplete.dot x y
  | 0, _, _ => rfl
  | _ + 1, x, y => by rw [dot, D3BentConeComplete.dot, d3c_dot_eq]; rfl

private theorem d3c_dot_fn : @dot = @D3BentConeComplete.dot := by
  funext n x y; exact d3c_dot_eq x y

private theorem d3c_sumVecs_eq : ∀ {n : Nat} (F : Vec n → Int),
    sumVecs F = D3BentConeComplete.sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by rw [sumVecs, D3BentConeComplete.sumVecs, d3c_sumVecs_eq, d3c_sumVecs_eq]; rfl

private theorem d3c_sumVecs_fn : @sumVecs = @D3BentConeComplete.sumVecs := by
  funext n F; exact d3c_sumVecs_eq F

private theorem d3c_walsh_fn : @walsh = @D3BentConeComplete.walsh := by
  funext n F a; unfold walsh D3BentConeComplete.walsh
  rw [d3c_sumVecs_fn, d3c_dot_fn, d3c_sign_fn]

private theorem d3c_walshBool_fn : @walshBool = @D3BentConeComplete.walshBool := by
  funext n f a; unfold walshBool D3BentConeComplete.walshBool
  rw [d3c_walsh_fn, d3c_sign_fn]

private theorem d3c_isBent_fn : isBent = D3BentConeComplete.isBent := by
  funext m b; unfold isBent D3BentConeComplete.isBent
  rw [d3c_walshBool_fn]

private theorem d3c_bentSign_fn : @bentSign = @D3BentConeComplete.bentSign := by
  funext m b a; unfold bentSign D3BentConeComplete.bentSign
  rw [d3c_walshBool_fn]

/-! ## Bridge 6: `AllDPlateauedRigidity` -/

private theorem adp_zeroVec_fn : zeroVec = AllDPlateauedRigidity.zeroVec := by funext n i; rfl
private theorem adp_castVec_fn : @castVec = @AllDPlateauedRigidity.castVec := by funext n m h v i; rfl
private theorem adp_appendVec_fn : @appendVec = @AllDPlateauedRigidity.appendVec := by funext k l u v i; rfl
private theorem adp_xorVec_fn : @xorVec = @AllDPlateauedRigidity.xorVec := by funext n x y i; rfl
private theorem adp_sign_fn : sign = AllDPlateauedRigidity.sign := by funext b; rfl

private theorem adp_dot_eq : ∀ {n : Nat} (x y : Vec n), dot x y = AllDPlateauedRigidity.dot x y
  | 0, _, _ => rfl
  | _ + 1, x, y => by rw [dot, AllDPlateauedRigidity.dot, adp_dot_eq]; rfl

private theorem adp_dot_fn : @dot = @AllDPlateauedRigidity.dot := by
  funext n x y; exact adp_dot_eq x y

private theorem adp_sumVecs_eq : ∀ {n : Nat} (F : Vec n → Int),
    sumVecs F = AllDPlateauedRigidity.sumVecs F
  | 0, _ => rfl
  | _ + 1, F => by rw [sumVecs, AllDPlateauedRigidity.sumVecs, adp_sumVecs_eq, adp_sumVecs_eq]; rfl

private theorem adp_sumVecs_fn : @sumVecs = @AllDPlateauedRigidity.sumVecs := by
  funext n F; exact adp_sumVecs_eq F

private theorem adp_walsh_fn : @walsh = @AllDPlateauedRigidity.walsh := by
  funext n F a; unfold walsh AllDPlateauedRigidity.walsh
  rw [adp_sumVecs_fn, adp_dot_fn, adp_sign_fn]

private theorem adp_walshBool_fn : @walshBool = @AllDPlateauedRigidity.walshBool := by
  funext n f a; unfold walshBool AllDPlateauedRigidity.walshBool
  rw [adp_walsh_fn, adp_sign_fn]

private theorem adp_isBalanced_fn : isBalanced = AllDPlateauedRigidity.isBalanced := by
  funext n f; unfold isBalanced AllDPlateauedRigidity.isBalanced
  rw [adp_walshBool_fn, adp_zeroVec_fn]

private theorem adp_isBent_fn : isBent = AllDPlateauedRigidity.isBent := by
  funext m b; unfold isBent AllDPlateauedRigidity.isBent
  rw [adp_walshBool_fn]

private theorem adp_isMPlateauedD_fn : isMPlateauedD = AllDPlateauedRigidity.isMPlateauedD := by
  funext m d β; unfold isMPlateauedD AllDPlateauedRigidity.isMPlateauedD
  rw [adp_walshBool_fn]

private theorem adp_nl_fn : hasNonlinearityAtLeast = AllDPlateauedRigidity.hasNonlinearityAtLeast := by
  funext n f d
  unfold hasNonlinearityAtLeast AllDPlateauedRigidity.hasNonlinearityAtLeast
    hammingDist AllDPlateauedRigidity.hammingDist affine AllDPlateauedRigidity.affine
  rw [adp_sumVecs_fn, adp_dot_fn]

private def toAdpAff {n : Nat} (T : AffineEquiv n) : AllDPlateauedRigidity.AffineEquiv n :=
  ⟨T.lin, T.linInv, T.lin_xor, T.left_inv, T.right_inv, T.shift⟩

private theorem toAdpAff_apply {n : Nat} (T : AffineEquiv n) (x : Vec n) :
    T.apply x = (toAdpAff T).apply x := rfl

/-! ## Discharging All 21 Headline Challenge Statements -/

theorem m_flat_dobbertin_exact (m : Nat) (hm : 2 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u v : Vec m), u ≠ zeroVec m →
      f (T.apply (castVec (by omega : m + m = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : m + m = 2 * m) (appendVec u v))))
    (NL_m : Int) (hNL_pos : 0 < NL_m)
    (hNL_bound : ∀ g : Vec m → Bool, isBalanced m g → ¬ hasNonlinearityAtLeast m g (NL_m + 1))
    (d : Int) (hd : hasNonlinearityAtLeast (2 * m) f d) :
    d ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ m + NL_m := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal hNL_bound
  rw [fbr_nl_fn] at hNL_bound hd
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree
  exact FlatBentRigidity.m_flat_dobbertin_exact m hm (toFbrAff T) b f hb hbal hagree NL_m hNL_pos hNL_bound d hd

theorem m1_flat_exp_gap (m : Nat) (hm : 3 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - 1)) (v : Vec (m + 1)), u ≠ zeroVec (m - 1) →
      f (T.apply (castVec (by omega : (m - 1) + (m + 1) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - 1) + (m + 1) = 2 * m) (appendVec u v))))
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    ((2 : Int) ^ m - 1) * (Δ * Δ) ≥ (2 : Int) ^ (2 * m) := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal
  rw [fbr_walshBool_fn] at hcap
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree
  exact FlatBentRigidity.m1_flat_exp_gap m hm (toFbrAff T) b f hb hbal hagree Δ hΔ0 hcap

theorem flat_m1_n12_nl_le_2010 (T : AffineEquiv 12) (b f : Vec 12 → Bool)
    (hb : isBent 6 b) (hbal : isBalanced 12 f)
    (hagree : ∀ (u : Vec 5) (v : Vec 7), u ≠ zeroVec 5 →
      f (T.apply (castVec (by omega : 5 + 7 = 12) (appendVec u v))) =
      b (T.apply (castVec (by omega : 5 + 7 = 12) (appendVec u v))))
    (d : Int) (hd : hasNonlinearityAtLeast 12 f d) : d ≤ 2010 := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal
  rw [fbr_nl_fn] at hd
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree
  exact FlatBentRigidity.flat_m1_n12_nl_le_2010 (toFbrAff T) b f hb hbal hagree d hd

theorem general_flat_exp_gap (m d : Nat) (hm : 2 ≤ m) (hd : d < m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (Δ : Int) (hΔ0 : 0 ≤ Δ)
    (hcap : ∀ a : Vec (2 * m), -((2 : Int) ^ m + Δ) ≤ walshBool f a ∧ walshBool f a ≤ (2 : Int) ^ m + Δ) :
    ((2 : Int) ^ (2 * d + 2) - 2) * ((2 : Int) ^ (m + d) - 1) * (Δ * Δ) ≥ (2 : Int) ^ (2 * m) := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal
  rw [fbr_walshBool_fn] at hcap
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree
  exact FlatBentRigidity.general_flat_exp_gap m d hm hd (toFbrAff T) b f hb hbal hagree Δ hΔ0 hcap

theorem general_flat_third_barrier (m d r : Nat) (hm : 3 ≤ m) (hd : d < m) (hr : 2 ≤ r)
    (hdim : 3 * d + 2 * r + 2 ≤ m)
    (T : AffineEquiv (2 * m)) (b f : Vec (2 * m) → Bool)
    (hb : isBent m b) (hbal : isBalanced (2 * m) f)
    (hagree : ∀ (u : Vec (m - d)) (v : Vec (m + d)), u ≠ zeroVec (m - d) →
      f (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))) =
      b (T.apply (castVec (by omega : (m - d) + (m + d) = 2 * m) (appendVec u v))))
    (nl : Int) (hnl : hasNonlinearityAtLeast (2 * m) f nl) :
    nl ≤ (2 : Int) ^ (2 * m - 1) - (2 : Int) ^ (m - 1) - ((2 : Int) ^ (r - 1) + 2) := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal
  rw [fbr_nl_fn] at hnl
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree
  exact FlatBentRigidity.general_flat_third_barrier m d r hm hd hr hdim (toFbrAff T) b f hb hbal hagree nl hnl

theorem n4_weighted_balanced_l1_le_48M (p : Vec 4 → Int) (M : Int) (hM : 0 ≤ M)
    (hsum0 : sumVecs p = 0) (hbnd : ∀ u : Vec 4, -M ≤ p u ∧ p u ≤ M) :
    sumVecs (fun a : Vec 4 => iabs (walsh p a)) ≤ 48 * M := by
  rw [fbr_sumVecs_fn] at hsum0 ⊢
  rw [fbr_iabs_fn, fbr_walsh_fn]
  exact FlatBentRigidity.n4_weighted_balanced_l1_le_48M p M hM hsum0 hbnd

theorem n4_box_walsh_exact (p : Vec 4 → Int) (M Δ : Int) (hM : 0 ≤ M) (hΔ0 : 0 ≤ Δ)
    (hΔ : 2 * Δ ≤ M) (hsum0 : sumVecs p = 0)
    (hbnd : ∀ u : Vec 4, -M ≤ p u ∧ p u ≤ M)
    (hcap : ∀ a : Vec 4, -(4 * M + Δ) ≤ walsh p a ∧ walsh p a ≤ 4 * M + Δ) :
    sumVecs (fun a : Vec 4 => walsh p a * walsh p a) ≤ 192 * (M * M) + 12 * (Δ * Δ) := by
  rw [fbr_sumVecs_fn] at hsum0 ⊢
  rw [fbr_walsh_fn] at hcap ⊢
  exact FlatBentRigidity.n4_box_walsh_exact p M Δ hM hΔ0 hΔ hsum0 hbnd hcap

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
    ((2 : Int) ^ m - 1) * (Δ * Δ) ≥ (2 : Int) ^ (2 * m) := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal
  rw [fbr_walshBool_fn] at hsupp hcap
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree hsupp
  exact FlatBentRigidity.m2_subspace_sharp_exp_gap m hm (toFbrAff T) b f hb hbal hagree hsupp Δ hΔ0 hcap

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
    nl ≤ 2010 := by
  rw [fbr_isBent_fn] at hb
  rw [fbr_isBalanced_fn] at hbal
  rw [fbr_nl_fn] at hnl
  rw [fbr_walshBool_fn] at hsupp
  rw [fbr_zeroVec_fn, fbr_castVec_fn, fbr_appendVec_fn] at hagree hsupp
  exact FlatBentRigidity.flat_m2_subspace_n12_nl_le_2010 (toFbrAff T) b f hb hbal hagree hsupp nl hnl

theorem m_plateaued_all_d_sign_sum_mod4 (m d : Nat) (hd : 1 ≤ d)
    {β : Vec (m + d) → Bool} (hβ : isMPlateauedD m d β)
    (s : Vec (m + d) → Int)
    (hs_supp : ∀ a : Vec (m + d), walshBool β a = 0 → s a = 0)
    (hs_pm : ∀ a : Vec (m + d), walshBool β a ≠ 0 → s a = 1 ∨ s a = -1) :
    (∀ x : Vec (m + d), (4 : Int) ∣ sumVecs (fun a : Vec (m + d) => s a * sign (dot a x))) ∨
    (∀ x : Vec (m + d), (4 : Int) ∣ (sumVecs (fun a : Vec (m + d) => s a * sign (dot a x)) - 2)) := by
  rw [adp_isMPlateauedD_fn] at hβ
  rw [adp_walshBool_fn] at hs_supp hs_pm
  rw [adp_sumVecs_fn, adp_sign_fn, adp_dot_fn]
  exact AllDPlateauedRigidity.m_plateaued_all_d_sign_sum_mod4 m d hd hβ s hs_supp hs_pm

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
  rw [adp_isBent_fn] at hb
  rw [adp_isBalanced_fn] at hbal
  rw [adp_isMPlateauedD_fn] at hplat
  rw [adp_walshBool_fn] at hcap
  rw [adp_zeroVec_fn, adp_castVec_fn, adp_appendVec_fn] at hagree hplat
  exact AllDPlateauedRigidity.non_subspace_m_plateaued_all_d_gap m d hd hmd (toAdpAff T) b f
    hb hbal hagree hplat Δ hΔ hcap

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
  rw [adp_isBent_fn] at hb
  rw [adp_isBalanced_fn] at hbal
  rw [adp_isMPlateauedD_fn] at hplat
  rw [adp_nl_fn] at hnl
  rw [adp_zeroVec_fn, adp_castVec_fn, adp_appendVec_fn] at hagree hplat
  exact AllDPlateauedRigidity.flat_m3_plateaued_all_rank_minus6_from18 m hm (toAdpAff T) b f
    hb hbal hagree hplat nl hnl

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
  rw [gre_isBent_fn] at hb
  rw [gre_isBalanced_fn] at hbal
  rw [gre_nl_fn] at hnl
  rw [gre_walshBool_fn] at hS
  rw [gre_zeroVec_fn, gre_castVec_fn, gre_appendVec_fn] at hagree hS
  exact GeneralRigidityExtensions.non_subspace_k_le_4_n12_nl_le_2010 (toGreAff T) b f
    hb hbal hagree a1 a2 a3 hS nl hnl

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
  rw [gre_isBent_fn] at hb
  rw [gre_isBalanced_fn] at hbal
  rw [gre_nl_fn] at hnl
  rw [gre_walshBool_fn] at hS
  rw [gre_zeroVec_fn, gre_castVec_fn, gre_appendVec_fn] at hagree hS
  exact GeneralRigidityExtensions.non_subspace_k_le_4_general_minus6_from14 m hm (toGreAff T) b f
    hb hbal hagree a1 a2 a3 hS nl hnl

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
  rw [d3p_isBent_fn] at hb
  rw [d3p_walshBool_fn, d3p_zeroVec_fn] at hb0
  rw [d3p_sumVecs_fn] at hsum ⊢
  rw [d3p_zeroVec_fn, d3p_bentSign_fn, d3p_walsh_fn] at hcone
  rw [d3p_xorVec_fn] at hlin hF ⊢
  exact D3AndPlateauedRigidity.bent_cone_k_flat_all_d d k hb hb0 hnn hsum hcone u0 L hlin hinj hF

theorem bent_cone_dflat_perturbation_all_d (d : Nat) (hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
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
      S * S + ((2 : Int) ^ d - 1) * (E * E) - 2 * (S - E) * R + 2 * (R * R) := by
  dsimp only
  rw [d3c_isBent_fn] at hb
  rw [d3c_walshBool_fn, d3c_zeroVec_fn] at hb0
  rw [d3c_sumVecs_fn] at hsum ⊢
  rw [d3c_zeroVec_fn, d3c_bentSign_fn, d3c_walsh_fn] at hcone
  rw [d3c_xorVec_fn] at hlin hH ⊢
  exact D3BentConeComplete.bent_cone_dflat_perturbation_all_d d hd hb hb0 hnn hsupp hsum hcone u0 L hlin hinj hH

theorem bent_cone_eps_zero_all_d (d : Nat) (hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S : Int}
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → 0 ≤ bentSign b a * walsh q a) :
    (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S := by
  rw [gre_isBent_fn] at hb
  rw [gre_walshBool_fn, gre_zeroVec_fn] at hb0
  rw [gre_sumVecs_fn] at hsum ⊢
  rw [gre_zeroVec_fn, gre_bentSign_fn, gre_walsh_fn] at hcone
  exact GeneralRigidityExtensions.bent_cone_eps_zero_all_d d hd hb hb0 hnn hsupp hsum hcone

theorem bent_cone_large_eps_all_d (d : Nat) (hd : 1 ≤ d)
    {b : Vec (2 * d) → Bool} (hb : isBent d b) (hb0 : walshBool b (zeroVec (2 * d)) = (2 : Int) ^ d)
    {q : Vec (2 * d) → Int} {S E : Int}
    (hE0 : 0 ≤ E) (hlarge : ((2 : Int) ^ d - 2) * S ≤ 2 * ((2 : Int) ^ d - 1) * E)
    (hnn : ∀ u : Vec (2 * d), 0 ≤ q u)
    (hsupp : ∀ u : Vec (2 * d), b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec (2 * d), a ≠ zeroVec (2 * d) → -E ≤ bentSign b a * walsh q a) :
    (2 : Int) ^ d * sumVecs (fun u : Vec (2 * d) => q u * q u) ≤ S * S + ((2 : Int) ^ d - 1) * (E * E) := by
  rw [gre_isBent_fn] at hb
  rw [gre_walshBool_fn, gre_zeroVec_fn] at hb0
  rw [gre_sumVecs_fn] at hsum ⊢
  rw [gre_zeroVec_fn, gre_bentSign_fn, gre_walsh_fn] at hcone
  exact GeneralRigidityExtensions.bent_cone_large_eps_all_d d hd hb hb0 hE0 hlarge hnn hsupp hsum hcone

theorem bent_cone_d2_all_eps
    {b : Vec 4 → Bool} (hb : isBent 2 b) (hb0 : walshBool b (zeroVec 4) = 4)
    {q : Vec 4 → Int} {S E : Int}
    (hE0 : 0 ≤ E) (hES : E ≤ S)
    (hnn : ∀ u : Vec 4, 0 ≤ q u)
    (hsupp : ∀ u : Vec 4, b u = true → q u = 0)
    (hsum : sumVecs q = S)
    (hcone : ∀ a : Vec 4, a ≠ zeroVec 4 → -E ≤ bentSign (m := 2) b a * walsh q a) :
    4 * sumVecs (fun u : Vec 4 => q u * q u) ≤ S * S + 3 * (E * E) := by
  rw [gre_isBent_fn] at hb
  rw [gre_walshBool_fn, gre_zeroVec_fn] at hb0
  rw [gre_sumVecs_fn] at hsum ⊢
  rw [gre_zeroVec_fn, gre_bentSign_fn, gre_walsh_fn] at hcone
  exact GeneralRigidityExtensions.bent_cone_d2_all_eps hb hb0 hE0 hES hnn hsupp hsum hcone

theorem bent_cone_d3_all_eps_ge_one_third
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E) (hES : E ≤ S) (h3E : S ≤ 3 * E)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := by
  rw [d3o_isBent_fn] at hb
  rw [d3o_walshBool_fn, d3o_zeroVec_fn] at hb0
  rw [d3o_sumVecs_fn] at hsum ⊢
  rw [d3o_zeroVec_fn, d3o_bentSign_fn, d3o_walsh_fn] at hcone
  exact D3BentConeOneThird.bent_cone_d3_all_eps_ge_one_third hb hb0 hnn hsupp hsum hE0 hES h3E hcone

theorem bent_cone_d3_complete
    {b : Vec 6 → Bool} (hb : isBent 3 b) (hb0 : walshBool b (zeroVec 6) = 8)
    {q : Vec 6 → Int} {S E : Int}
    (hnn : ∀ x : Vec 6, 0 ≤ q x)
    (hsupp : ∀ x : Vec 6, b x = true → q x = 0)
    (hsum : sumVecs q = S)
    (hE0 : 0 ≤ E)
    (hcone : ∀ a : Vec 6, a ≠ zeroVec 6 → -E ≤ bentSign (m := 3) b a * walsh q a) :
    8 * sumVecs (fun x : Vec 6 => q x * q x) ≤ S * S + 7 * (E * E) := by
  rw [d3c_isBent_fn] at hb
  rw [d3c_walshBool_fn, d3c_zeroVec_fn] at hb0
  rw [d3c_sumVecs_fn] at hsum ⊢
  rw [d3c_zeroVec_fn, d3c_bentSign_fn, d3c_walsh_fn] at hcone
  exact D3BentConeComplete.bent_cone_d3_complete hb hb0 hnn hsupp hsum hE0 hcone

end FlatBentRigidityChallenge
