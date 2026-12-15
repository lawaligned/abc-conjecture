import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.AbsWeightOneEq
import Arithmetic.ExplicitBounds.EvalCoeffAddOne

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

theorem pderiv_totalDegree_le_totalDegree {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem eval₂DefEqGt_coeff_zero_eq {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (NSEq.eval₂DefEqGt p K z Q).coeff 0 = f (NSEq.eval₂AlgebraMapComp p K w Q) := by
  change WittVector.constantCoeff (NSEq.eval₂DefEqGt p K z Q) = f.toRingHom
      (NSEq.eval₂AlgebraMapComp p K w Q)
  rw [NSEq.eval₂DefEqGt, eval₂_comp_left, NSEq.eval₂AlgebraMapComp, eval₂_comp_left]
  congr 1
  · ext c
    simp [fn274, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem map_eval₂DefEqGt_eq_eval₂DefEqGt {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (NSEq.eval₂DefEqGt p K z Q) = NSEq.eval₂DefEqGt p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [NSEq.eval₂DefEqGt, eval₂_comp_left, NSEq.eval₂DefEqGt]
  congr 1
  ext c n
  simp [fn274, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def eqGtCasesOn {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def ltZeroDefCommRingFin {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def ltZeroVariable (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : NSEq.mvPolynomialFinDef R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : NSEq.SpaceImpSubmodule K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def elimEqGtLtZero (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → NSEq.mvPolynomialFinDef R s m) :
    Option (Fin s) → WittVector p (NSEq.mvPolynomialFinDef R s m) :=
  fun o => o.elim (eqGtCasesOn p (C y) (ltZeroDefCommRingFin n v)) fun i =>
    eqGtCasesOn p (C (ξ i)) (ltZeroDefCommRingFin n (ltZeroVariable m R i))

def eval₂AlgebraMapCompOptionFin (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (o : Option (Fin s)) : R :=
  NSEq.eval₂AlgebraMapComp p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def subPowAddOneMul (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (n : ℕ) (v : ℕ → NSEq.mvPolynomialFinDef R s m) :
    NSEq.mvPolynomialFinDef R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (eval₂AlgebraMapCompOptionFin p E (some i) ^ p ^ (n + 1)) * ltZeroVariable m R i n +
    (NSEq.eval₂DefEqGt p K (elimEqGtLtZero p m y ξ n v) E.P).coeff (n + 1))

def absZeroEqGtEq (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) : ℕ → ℕ → NSEq.mvPolynomialFinDef R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then subPowAddOneMul p m E n (absZeroEqGtEq E n) else absZeroEqGtEq E n k

def addOneVariable (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (k : ℕ) : NSEq.mvPolynomialFinDef R s m :=
  absZeroEqGtEq p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem eqGt_coeff_zero_eq {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (eqGtCasesOn p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem eqGt_coeff_add_one_eq {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (eqGtCasesOn p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem ltZero_eq_ltZero {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    ltZeroDefCommRingFin n (ltZeroDefCommRingFin n v) = ltZeroDefCommRingFin n v := by
  funext k
  simp only [ltZeroDefCommRingFin]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem subPow_ltZero_eq_subPow (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (n : ℕ)
    (v : ℕ → NSEq.mvPolynomialFinDef R s m) :
    subPowAddOneMul p m E n (ltZeroDefCommRingFin n v) = subPowAddOneMul p m E n v := by
  have e : elimEqGtLtZero p m y ξ n (ltZeroDefCommRingFin n v) = elimEqGtLtZero p m y ξ n v := by
    funext o
    simp only [elimEqGtLtZero, ltZero_eq_ltZero]
  simp only [subPowAddOneMul, e]

omit [CharP K p] in
private theorem absZero_eq_ltZero_addOne (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (n : ℕ) :
    absZeroEqGtEq p m E n = ltZeroDefCommRingFin n (addOneVariable p m E) := by
  induction n with
  | zero => funext k; simp [absZeroEqGtEq, ltZeroDefCommRingFin]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [absZeroEqGtEq, ih, ltZeroDefCommRingFin, h, h.ne, h.trans n.lt_succ_self]
    · simp [absZeroEqGtEq, ltZeroDefCommRingFin, addOneVariable]
    · simp [absZeroEqGtEq, ih, ltZeroDefCommRingFin, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem addOne_eq_subPow_addOne (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) (n : ℕ) :
    addOneVariable p m E n = subPowAddOneMul p m E n (addOneVariable p m E) := by
  rw [← subPow_ltZero_eq_subPow, ← absZero_eq_ltZero_addOne]
  simp [addOneVariable, absZeroEqGtEq]

theorem coeff_add_one_eq (E : NSEq.FinMvPolynomialOption p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (NSEq.eval₂DefEqGt p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (addOneVariable p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : NSEq.mvPolynomialFinDef R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have h6 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h8 : ∀ c, φ (algebraMap K (NSEq.mvPolynomialFinDef R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, h6]
    exact f.commutes c
  have h9 : ∀ i n, n < m → φ (ltZeroVariable m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [ltZeroVariable, h, φ]
  have h10 : ∀ o, (NSEq.eval₂DefEqGt p K z (pderiv o E.P)).coeff 0 = f (eval₂AlgebraMapCompOptionFin p E o) :=
    fun o => eval₂DefEqGt_coeff_zero_eq f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have h11 : ∀ o, Eq2.translate k (z o) = WittVector.map φ (elimEqGtLtZero p m y ξ k (addOneVariable p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, Eq2.translate, WittVector.map_coeff, elimEqGtLtZero, eqGt_coeff_zero_eq, hY, h6]
      · simp only [z, Eq2.translate, WittVector.coeff_mk, WittVector.map_coeff, elimEqGtLtZero, Option.elim,
          eqGt_coeff_add_one_eq, ltZeroDefCommRingFin]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, Eq2.translate, WittVector.map_coeff, elimEqGtLtZero, eqGt_coeff_zero_eq, hx, h6]
      · simp only [z, Eq2.translate, WittVector.coeff_mk, WittVector.map_coeff, elimEqGtLtZero, Option.elim,
          eqGt_coeff_add_one_eq, ltZeroDefCommRingFin]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h9 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := ExplicitBounds2.eval₂_coeff_add_one p (fn274 p K A) z E.P k
    change (NSEq.eval₂DefEqGt p K z E.P).coeff (k + 1) =
      ∑ o, (NSEq.eval₂DefEqGt p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (NSEq.eval₂DefEqGt p K (fun o => Eq2.translate k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext h11, ← map_eval₂DefEqGt_eq_eval₂DefEqGt φ h8, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [h10, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (eval₂AlgebraMapCompOptionFin p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, eval₂AlgebraMapCompOptionFin, E.mulEval₂AlgebraMapCompOption, map_one, one_pow]
    change Y.coeff (k + 1) = φ (addOneVariable p m E k)
    rw [addOne_eq_subPow_addOne, subPowAddOneMul]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, h6, h9 _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end ExplicitBounds2.FactPrimeFieldCharPZero
