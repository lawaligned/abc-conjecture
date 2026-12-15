import Mathlib
import Arithmetic.ExplicitBounds.DerivativeMulAux

noncomputable section

namespace ExplicitBounds2

open Polynomial

variable {R : Type} [CommRing R]

def NatDegreeLeAnd (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def symmOneSymm (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def monomialOneMonomial (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def coeffOneCoeff (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem coeffOne_add_eq_coeffOne (P Q : R[X][X]) (e : ℕ × ℕ) :
    coeffOneCoeff (P + Q) e = coeffOneCoeff P e + coeffOneCoeff Q e := by
  simp [coeffOneCoeff]

theorem coeffOne_sub_eq_sub (P : R[X][X]) (e : ℕ × ℕ) : coeffOneCoeff (-P) e = -coeffOneCoeff P e := by
  simp [coeffOneCoeff]

theorem coeffOne_zero_eq_zero (e : ℕ × ℕ) : coeffOneCoeff (0 : R[X][X]) e = 0 := by
  simp [coeffOneCoeff]

theorem coeffOne_sum_mem_eq {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    coeffOneCoeff (∑ i ∈ s, f i) e = ∑ i ∈ s, coeffOneCoeff (f i) e := by
  simp [coeffOneCoeff]

theorem coeffOne_mul_eq_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    coeffOneCoeff (C (C c) * P) e = c * coeffOneCoeff P e := by
  simp [coeffOneCoeff, coeff_C_mul]

theorem coeffOne_monomialOne_eq_one (e f : ℕ × ℕ) :
    coeffOneCoeff (monomialOneMonomial e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [coeffOneCoeff, monomialOneMonomial, coeff_monomial, h₁, h₂]

theorem coeffOne_map_mapRingHom_eq {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    coeffOneCoeff (P.map (mapRingHom φ)) e = φ (coeffOneCoeff P e) := by
  simp [coeffOneCoeff, coeff_map]

theorem monomialOne_map_mapRingHom_eq {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (monomialOneMonomial e : R[X][X]).map (mapRingHom φ) = monomialOneMonomial e := by
  simp [monomialOneMonomial]

theorem injective_symmOne (A T : ℕ) : Function.Injective (symmOneSymm A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [symmOneSymm, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem symmOne_one_le_and {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (symmOneSymm A T k).1 ≤ A ∧ (symmOneSymm A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem symmOne_eq {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, symmOneSymm A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [symmOneSymm]⟩

def sumMulMonomialOne (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * monomialOneMonomial (symmOneSymm A T k)

theorem coeffOne_sumMul_eq_sum (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    coeffOneCoeff (sumMulMonomialOne A T v) e = ∑ k, if symmOneSymm A T k = e then v k else 0 := by
  simp only [sumMulMonomialOne, coeffOne_sum_mem_eq, coeffOne_mul_eq_mul, coeffOne_monomialOne_eq_one, mul_ite, mul_one,
    mul_zero]

theorem coeffOne_sumMul_symmOne_eq (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    coeffOneCoeff (sumMulMonomialOne A T v) (symmOneSymm A T k) = v k := by
  rw [coeffOne_sumMul_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(injective_symmOne A T).ne hl]
  · simp

theorem coeffOne_sumMul_eq_zero {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : coeffOneCoeff (sumMulMonomialOne A T v) e = 0 := by
  rw [coeffOne_sumMul_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ symmOne_one_le_and k

theorem one_le_and_le_of_natDegree_iff {A T : ℕ} {P : R[X][X]} :
    NatDegreeLeAnd A T P ↔ ∀ e : ℕ × ℕ, coeffOneCoeff P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [coeffOneCoeff, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem natDegree_sumMul (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    NatDegreeLeAnd A T (sumMulMonomialOne A T v) :=
  one_le_and_le_of_natDegree_iff.mpr fun _ he => by_contra fun h => he (coeffOne_sumMul_eq_zero v h)

theorem sumMul_eq_gt_coeffOne {A T : ℕ} {P : R[X][X]} (hP : NatDegreeLeAnd A T P) :
    sumMulMonomialOne A T (fun k => coeffOneCoeff P (symmOneSymm A T k)) = P := by
  ext i j
  change coeffOneCoeff _ (i, j) = coeffOneCoeff P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := symmOne_eq (e := (i, j)) h.1 h.2
    rw [← hk, coeffOne_sumMul_symmOne_eq]
  · rw [coeffOne_sumMul_eq_zero _ h]
    by_contra hc
    exact h (one_le_and_le_of_natDegree_iff.mp hP (i, j) (Ne.symm hc))

theorem eq_zero92 {A T : ℕ} {P : R[X][X]} (hP : NatDegreeLeAnd A T P)
    (h : ∀ k, coeffOneCoeff P (symmOneSymm A T k) = 0) : P = 0 := by
  rw [← sumMul_eq_gt_coeffOne hP]
  simp [h, sumMulMonomialOne]

theorem natDegree_zero2 {A T : ℕ} : NatDegreeLeAnd A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem natDegree_one_monomialOne (e : ℕ × ℕ) : NatDegreeLeAnd e.1 e.2 (monomialOneMonomial e : R[X][X]) := by
  refine one_le_and_le_of_natDegree_iff.mpr fun f hf => ?_
  rw [coeffOne_monomialOne_eq_one] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem NatDegreeLeAnd.mono {A T A' T' : ℕ} {u : R[X][X]} (h : NatDegreeLeAnd A T u) (hA : A ≤ A')
    (hT : T ≤ T') : NatDegreeLeAnd A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem NatDegreeLeAnd.mul22 {A T : ℕ} {P : R[X][X]} (c : R) (hP : NatDegreeLeAnd A T P) :
    NatDegreeLeAnd A T (C (C c) * P) :=
  one_le_and_le_of_natDegree_iff.mpr fun e he =>
    one_le_and_le_of_natDegree_iff.mp hP e (right_ne_zero_of_mul (by rwa [coeffOne_mul_eq_mul] at he))

theorem NatDegreeLeAnd.derivative2 {A T : ℕ} {u : R[X][X]} (h : NatDegreeLeAnd A T u) :
    NatDegreeLeAnd A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem NatDegreeLeAnd.aux13 {A T : ℕ} {u : R[X][X]} (h : NatDegreeLeAnd A T u) :
    NatDegreeLeAnd A T (aux13 u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [aux_coeff_eq_derivative, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [aux_coeff_eq_derivative]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem NatDegreeLeAnd.add {A T : ℕ} {u v : R[X][X]} (hu : NatDegreeLeAnd A T u) (fn94 : NatDegreeLeAnd A T v) :
    NatDegreeLeAnd A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 fn94.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (fn94.2 i)

theorem NatDegreeLeAnd.sub6 {A T : ℕ} {u : R[X][X]} (hu : NatDegreeLeAnd A T u) : NatDegreeLeAnd A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem NatDegreeLeAnd.aux36 {A T : ℕ} {u v : R[X][X]} (hu : NatDegreeLeAnd A T u) (fn94 : NatDegreeLeAnd A T v) :
    NatDegreeLeAnd A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add fn94.sub6

theorem NatDegreeLeAnd.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : NatDegreeLeAnd A T u)
    (fn94 : NatDegreeLeAnd A₂ T₂ v) : NatDegreeLeAnd (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 fn94.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (fn94.2 _))

def addCasesMotiveEq (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => coeffOneCoeff u (symmOneSymm A T k))
    (fun k => coeffOneCoeff w (symmOneSymm A' T' k))

def eqGtCastAdd (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  sumMulMonomialOne A T fun k => v (Fin.castAdd _ k)

def eqGtNatAdd (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  sumMulMonomialOne A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem eqGt_addCases_eq2 {u : R[X][X]} (w : R[X][X]) (hu : NatDegreeLeAnd A T u) :
    eqGtCastAdd A T A' T' (addCasesMotiveEq A T A' T' u w) = u := by
  simpa only [eqGtCastAdd, addCasesMotiveEq, Fin.addCases_left] using sumMul_eq_gt_coeffOne hu

theorem eqGt_addCases_eq (u : R[X][X]) {w : R[X][X]} (hw : NatDegreeLeAnd A' T' w) :
    eqGtNatAdd A T A' T' (addCasesMotiveEq A T A' T' u w) = w := by
  simpa only [eqGtNatAdd, addCasesMotiveEq, Fin.addCases_right] using sumMul_eq_gt_coeffOne hw

theorem addCases_eqGt_eq (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    addCasesMotiveEq A T A' T' (eqGtCastAdd A T A' T' v) (eqGtNatAdd A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [addCasesMotiveEq, eqGtCastAdd, eqGtNatAdd, coeffOne_sumMul_symmOne_eq]

theorem smul_addCases_eq_addCases (c : R) (u w : R[X][X]) :
    c • addCasesMotiveEq A T A' T' u w = addCasesMotiveEq A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [addCasesMotiveEq, coeffOne_mul_eq_mul]

theorem addCases_zero_eq_zero : addCasesMotiveEq A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [addCasesMotiveEq, coeffOne_zero_eq_zero]

theorem eq_and_eq9 {u w u' w' : R[X][X]} (hu : NatDegreeLeAnd A T u) (hw : NatDegreeLeAnd A' T' w)
    (hu' : NatDegreeLeAnd A T u') (hw' : NatDegreeLeAnd A' T' w')
    (h : addCasesMotiveEq A T A' T' u w = addCasesMotiveEq A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← eqGt_addCases_eq2 w hu, h, eqGt_addCases_eq2 w' hu'],
    by rw [← eqGt_addCases_eq u hw, h, eqGt_addCases_eq u' hw']⟩

theorem natDegree_eqGt2 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    NatDegreeLeAnd A T (eqGtCastAdd A T A' T' v) :=
  natDegree_sumMul _ _ _

theorem natDegree_eqGt (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    NatDegreeLeAnd A' T' (eqGtNatAdd A T A' T' v) :=
  natDegree_sumMul _ _ _

end

end ExplicitBounds2
