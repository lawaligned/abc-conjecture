module
public import Arithmetic.CoreLib.JetTheory.ConstDep
public import Arithmetic.CoreLib.JetTheory.PowMulSubAddMulDvdActOn

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSStruct7
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def oneZeroOneZeroOne (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def fn116 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem oneZero_mul_eq_one (A : Type) [CommRing A] (v : Fin 3) : oneZeroOneZeroOne A v * fn116 A v = 1 := by
  fin_cases v
  · simp [oneZeroOneZeroOne, fn116]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [oneZeroOneZeroOne, fn116]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [oneZeroOneZeroOne, fn116]

theorem actOn_oneZero_wittVector_eq {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    NSAux32.actOn (oneZeroOneZeroOne (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [oneZeroOneZeroOne, NSAux32.actOn, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem map_sigGen_eq_actOn {S : Type} [CommRing S] [Algebra K S] (φ : Alg K (constDep 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    WittPt.map φ (sigGenPtConstDep p K m v e) = NSAux32.actOn (oneZeroOneZeroOne (WittVector p K) v)
      ![WittPt.map φ (genPt p _ K) 1 ^ e * WittPt.map φ (genPt p _ K) 2, WittPt.map φ (genPt p _ K) 0] := by
  rw [actOn_oneZero_wittVector_eq]
  funext i
  fin_cases v <;> fin_cases i <;> simp [sigGenPtConstDep, sig, WittPt.map]

variable (K m) in
def eqEq18 : Alg K (constDep 3 (m + 1)) →ₐ[K] (Alg K (constDep 3 (m + 1)))[X] :=
  aeval fun v => if v = oneZeroSucc_pos m then Polynomial.X else Polynomial.C (X v)

theorem eqEq_eval_oneZero_eq (Q : Alg K (constDep 3 (m + 1))) : (eqEq18 K m Q).eval (X (oneZeroSucc_pos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [eqEq18]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, eqEq18, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem le_oneZero2 {Q : Alg K (constDep 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ eqEq18 K m Q)
    {a : Mon (constDep 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (oneZeroSucc_pos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (oneZeroSucc_pos m) ^ M * R.eval (X (oneZeroSucc_pos m)) := by
    rw [← eqEq_eval_oneZero_eq Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (oneZeroSucc_pos m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev Struct39 : Type := FractionRing (Alg K (constDep 3 (m + 1)))

variable (K m) in
def mapAlgHomToAlgHomAlgConstDepAdd : Alg K (constDep 3 (m + 1)) →ₐ[K] (Struct39 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (Alg K (constDep 3 (m + 1))) (Struct39 K m))).comp (eqEq18 K m)

theorem mapAlg_eq_eqEq_map (Q : Alg K (constDep 3 (m + 1))) : mapAlgHomToAlgHomAlgConstDepAdd K m Q = (eqEq18 K m Q).map (algebraMap _ (Struct39 K m)) := rfl

theorem le_oneZero {Q : Alg K (constDep 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ mapAlgHomToAlgHomAlgConstDepAdd K m Q)
    {a : Mon (constDep 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (oneZeroSucc_pos m) := by
  refine le_oneZero2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (Struct39 K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem map_genPt_constDep_add {S : Type} [CommRing S] (φ : Alg K (constDep 3 (m + 1)) →+* S) (l : Fin 3) :
    (WittPt.map φ (genPt p (constDep 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [WittPt.map, WittVector.map_coeff, genPt, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem mapAlg_oneZero_eq : mapAlgHomToAlgHomAlgConstDepAdd K m (X (oneZeroSucc_pos m)) = Polynomial.X := by
  rw [mapAlg_eq_eqEq_map, eqEq18, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem mapAlg_eval_zero_ne_zero {v : VarT (constDep 3 (m + 1))} (fn94 : v ≠ oneZeroSucc_pos m) : (mapAlgHomToAlgHomAlgConstDepAdd K m (X v)).eval 0 ≠ 0 := by
  rw [mapAlg_eq_eqEq_map, eqEq18, aeval_X, ite_eq_right fn94, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem mul_sub_add_mul [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : Alg K (constDep 2 (m + 1))}
    (hP : NSAux32.Struct26 (oneZeroOneZeroOne (WittVector p K)) m μ₁ μ₂ T (rename (fun v : VarT (constDep 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : Mon (constDep 2 (m + 1))) {a : Mon (constDep 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigGenPtConstDep p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (oneZeroSucc_pos m) := by
  have : Infinite (Struct39 K m) := Infinite.of_injective _ (algebraMap K (Struct39 K m)).injective
  refine le_oneZero ?_ ha
  have h6 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : VarT (constDep 3 (m + 1))) ≠ oneZeroSucc_pos m :=
    fun l hl h => hl (congrArg (fun w : VarT (constDep 3 (m + 1)) => w.1.1) h)
  rw [eq_map_ringHom, map_sigGen_eq_actOn]
  refine pow_mul_sub_add hP v (oneZero_mul_eq_one _ v) he ?_ ?_ ?_ I
  · rw [map_genPt_constDep_add]; exact mapAlg_oneZero_eq
  · rw [map_genPt_constDep_add]; exact mapAlg_eval_zero_ne_zero (h6 2 (by decide))
  · rw [map_genPt_constDep_add]; exact mapAlg_eval_zero_ne_zero (h6 0 (by decide))

theorem wdeg_one_eq_div {d : ℕ} (I : Mon (constDep d (m + 1))) : wdeg p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [wdeg, wt, varWt, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem wdeg_indWt_eq_weight {d : ℕ} (i : Fin d) (a : Mon (constDep d (m + 1))) :
    wdeg p (indWt {i}) a =
      (Finsupp.weight (NSAux32.oneEqPow p i) (a.mapDomain fun v : VarT (constDep d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [wdeg, varWt, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [indWt, NSAux32.oneEqPow, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [indWt, NSAux32.oneEqPow, h]

end CoreLib.JetTheory.Jet.NSStruct7
