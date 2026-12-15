import Arithmetic.ExplicitBounds.NSAddLePow.PowMulAddFactorialPow

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
namespace FinImpStruct2
open Polynomial

section Sec56
variable {A : Type*} [CommRing A]

theorem comp_mul_coeff_eq_pow_mul_coeff (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def fn250 (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem coeff_eq_le_eq (p : A[X]) (m c c' k : ℕ) : (fn250 p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [fn250, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem natDegree_le4 (p : A[X]) (m c c' : ℕ) : (fn250 p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [coeff_eq_le_eq, ite_eq_right (by omega)]

theorem monic2 (p : A[X]) (m c c' : ℕ) : (fn250 p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (natDegree_le4 p m c c') (by simp [coeff_eq_le_eq])

theorem comp_mul_eq_pow (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (fn250 p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [comp_mul_coeff_eq_pow_mul_coeff, coeff_eq_le_eq, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k =
        j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end Sec56

section Order
variable {K : Type*} [Field K]

def taylorNatTrailingDegreeTheorem (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem one_le_taylorNat {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    taylorNatTrailingDegreeTheorem g z := by
  by_contra h
  have h0 : taylorNatTrailingDegreeTheorem g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← taylorNatTrailingDegreeTheorem, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem taylorNat_le_natDegree (g : K[X]) (z : K) : taylorNatTrailingDegreeTheorem g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem hasseDeriv_taylorNat_sub_one (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (taylorNatTrailingDegreeTheorem g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := one_le_taylorNat hg hz; unfold taylorNatTrailingDegreeTheorem at this ⊢; omega)

theorem derivative_hasseDeriv_taylorNat_sub [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (taylorNatTrailingDegreeTheorem g z - 1) g)).eval z ≠ 0 := by
  have h1 := one_le_taylorNat hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (taylorNatTrailingDegreeTheorem g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (taylorNatTrailingDegreeTheorem g z - 1) = taylorNatTrailingDegreeTheorem g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section Struct23
variable {σ : Type}

theorem sumMem_mul_le_natAbs (n : ℤ) (P : MvPolynomial σ ℤ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (MvPolynomial.C n * P) ≤
    n.natAbs * ExplicitBounds2.sumMemSupportCoeffNatAbs P := by
  unfold ExplicitBounds2.sumMemSupportCoeffNatAbs
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem pred_mul {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : NSEq.Pred11 X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : NSEq.Pred11 X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (sumMem_mul_le_natAbs n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem pred_one_mvPolynomial2 {X B : ℕ} (hX : 1 ≤ X) : NSEq.Pred11 X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [NSEq.sumMemSupportCoeffNatAbs] using Nat.one_le_pow _ _ hX⟩

theorem pred_zero9 {X B : ℕ} : NSEq.Pred11 X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [NSEq.sumMemSupportCoeffNatAbs]⟩

end Struct23

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a)

def eqnMapAeval (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.fn150).toRingHom

def order (i : Fin r) : ℕ := taylorNatTrailingDegreeTheorem (eqnMapAeval S i) (fn80 S i)

def hasseDerivOrderSub (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def eqnNatDegreeSub (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def eqnOrderSub (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def prodMemEraseEqnOrderDef (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, eqnOrderSub S j

def prodEqnOrderDef : ℕ := ∏ j, eqnOrderSub S j

def hasseDerivEqnNatEqnOrder (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  fn250 (hasseDerivOrderSub S i) (eqnNatDegreeSub S i) (eqnOrderSub S i) (prodMemEraseEqnOrderDef S i)

variable (i : Fin r)

theorem eqnMap_ne_zero : eqnMapAeval S i ≠ 0 :=
  ((S.eqnMonicAnd i).1.map _).ne_zero

theorem eqnMap_eval_eq_zero : (eqnMapAeval S i).eval (fn80 S i) = 0 := by
  rw [eqnMapAeval, eval_map]; exact (S.eqnMonicAnd i).2.2

theorem one_le_order : 1 ≤ order S i := one_le_taylorNat (eqnMap_ne_zero S i)
    (eqnMap_eval_eq_zero S i)

theorem order_le_eqn_natDegree : order S i ≤ (S.eqn i).natDegree :=
  (taylorNat_le_natDegree _ _).trans ((S.eqnMonicAnd i).1.natDegree_map _).le

theorem one_le_eqnNat : 1 ≤ eqnNatDegreeSub S i := by
  have := one_le_order S i; have := order_le_eqn_natDegree S i; unfold eqnNatDegreeSub; omega

theorem hasseDeriv_coeff_eq_add (k : ℕ) : (hasseDerivOrderSub S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem hasseDeriv_coeff_eqnNat_eq :
    (hasseDerivOrderSub S i).coeff (eqnNatDegreeSub S i) = (eqnOrderSub S i : MvPolynomial (Fin s) ℤ) := by
  have := one_le_order S i; have := order_le_eqn_natDegree S i
  rw [hasseDeriv_coeff_eq_add, eqnNatDegreeSub, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.eqnMonicAnd i).1.coeff_natDegree, mul_one, eqnOrderSub]

theorem hasseDeriv_natDegree_le_eqnNat : (hasseDerivOrderSub S i).natDegree ≤ eqnNatDegreeSub S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := one_le_order S i
    rw [hasseDeriv_coeff_eq_add, coeff_eq_zero_of_natDegree_lt (by unfold eqnNatDegreeSub at hk; omega),
        mul_zero]

theorem hasseDeriv_eval₂_aeval_toRingHom :
    (hasseDerivOrderSub S i).eval₂ (MvPolynomial.aeval S.fn150).toRingHom (fn80 S i) = 0 := by
  rw [← eval_map, hasseDerivOrderSub, ← hasseDeriv_map]
  exact hasseDeriv_taylorNat_sub_one _ _ (eqnMap_ne_zero S i) (eqnMap_eval_eq_zero S i)

theorem derivative_hasseDeriv_eval₂_aeval :
    (derivative (hasseDerivOrderSub S i)).eval₂ (MvPolynomial.aeval S.fn150).toRingHom
        (fn80 S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, hasseDerivOrderSub, ← hasseDeriv_map]
  exact derivative_hasseDeriv_taylorNat_sub _ _ (eqnMap_ne_zero S i) (eqnMap_eval_eq_zero S i)

theorem zero_lt_eqnOrder : 0 < eqnOrderSub S i := Nat.choose_pos (by have := order_le_eqn_natDegree S i; omega)

theorem prodEqn_eq_eqnOrder_mul : prodEqnOrderDef S = eqnOrderSub S i * prodMemEraseEqnOrderDef S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem zero_lt_prodMem2 : 0 < prodMemEraseEqnOrderDef S i := Finset.prod_pos fun j _ => zero_lt_eqnOrder S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a) (i : Fin r)

theorem zero_lt_prodEqn : 0 < prodEqnOrderDef S := Finset.prod_pos fun j _ => zero_lt_eqnOrder S j

theorem hasseDeriv_eval₂_aeval_toRingHom_prodEqn_mul_eq :
    (hasseDerivEqnNatEqnOrder S i).eval₂ (MvPolynomial.aeval S.fn150).toRingHom
        ((prodEqnOrderDef S : ℚ) * fn80 S i) = 0 ∧
    (derivative (hasseDerivEqnNatEqnOrder S i)).eval₂ (MvPolynomial.aeval S.fn150).toRingHom
      ((prodEqnOrderDef S : ℚ) * fn80 S i) ≠ 0 := by
  have hc := comp_mul_eq_pow (hasseDerivOrderSub S i) (c' := prodMemEraseEqnOrderDef S i) (one_le_eqnNat S i)
    (hasseDeriv_coeff_eqnNat_eq S i) (hasseDeriv_natDegree_le_eqnNat S i)
  have hK : ((eqnOrderSub S i * prodMemEraseEqnOrderDef S i : ℕ) : ℚ) = prodEqnOrderDef S := by
    rw [prodEqn_eq_eqnOrder_mul S i]
  have hN : ((eqnOrderSub S i ^ (eqnNatDegreeSub S i - 1) * prodMemEraseEqnOrderDef S i ^ eqnNatDegreeSub S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (zero_lt_eqnOrder S i).ne')
        (pow_ne_zero _ (zero_lt_prodMem2 S i).ne'))
  unfold hasseDerivEqnNatEqnOrder
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.fn150).toRingHom (fn80 S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, hasseDeriv_eval₂_aeval_toRingHom, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.fn150).toRingHom (fn80 S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (derivative_hasseDeriv_eval₂_aeval S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a) (i : Fin r)

theorem pow_mul_pow_mul {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem eqnOrder_le_pow (hX : 2 ≤ X) : eqnOrderSub S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.eqnMonicAnd i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem prod_mem_eqnOrder_le (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, eqnOrderSub S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => eqnOrder_le_pow S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem pred_add_pow_hasseDeriv (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    NSEq.Pred11 X ((b + 2) ^ 3) ((hasseDerivEqnNatEqnOrder S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have x2 := (S.eqnMonicAnd i).2.1.1
  have ho := one_le_order S i
  have ho' := order_le_eqn_natDegree S i
  rw [hasseDerivEqnNatEqnOrder, coeff_eq_le_eq]
  split_ifs with h1 h2
  · exact pred_one_mvPolynomial2 hX1
  · have hk : k < eqnNatDegreeSub S i := lt_of_le_of_ne h1 h2
    unfold eqnNatDegreeSub at hk h1
    set e := eqnOrderSub S i ^ (eqnNatDegreeSub S i - 1 - k) * prodMemEraseEqnOrderDef S i ^ (eqnNatDegreeSub S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (hasseDerivOrderSub S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [hasseDeriv_coeff_eq_add]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine pred_mul _ _ ((S.eqnMonicAnd i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (pow_mul_pow_mul hX1)
    have h6 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have h8 : eqnNatDegreeSub S i ≤ b := (Nat.sub_le _ _).trans x2
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (eqnOrder_le_pow S i hX) _).trans (Nat.pow_le_pow_right h6 (by omega))
    · exact (Nat.pow_le_pow_left (prod_mem_eqnOrder_le S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ h6) (by omega))
  · exact pred_zero9

end Bounds

end FinImpStruct2

open FinImpStruct2 in
theorem finImp4 : FinImpStruct2 := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have h6 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have fn94 : ∀ i, (((S.scale * (prodEqnOrderDef S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (prodEqnOrderDef S : ℚ) * fn80 S i := fun i => by
    simp only [fn80]; push_cast; ring
  let S' : NSEq.Struct43 X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * prodEqnOrderDef S
      scaleNeZero := ⟨mul_ne_zero S.scaleNeZero.1 (Nat.cast_ne_zero.2 (zero_lt_prodEqn S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.scaleNeZero.2 (prod_mem_eqnOrder_le S hX hr _)).trans
            (le_trans ?_ (pow_mul_pow_mul hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ h6))))
              h6⟩
      eqn := hasseDerivEqnNatEqnOrder S
      eqnMonicAnd := fun i => ⟨monic2 _ _ _ _,
        ⟨(natDegree_le4 _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.eqnMonicAnd i).2.1.1.trans hB)),
          pred_add_pow_hasseDeriv S i hX hr⟩, by rw [fn94]; exact (hasseDeriv_eval₂_aeval_toRingHom_prodEqn_mul_eq S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (hasseDeriv_eval₂_aeval_toRingHom_prodEqn_mul_eq S i).2
  rwa [← fn94] at this

end ExplicitBounds2.NS393.NSAddLePow
