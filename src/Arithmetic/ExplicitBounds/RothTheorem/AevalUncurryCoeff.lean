import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact

noncomputable section

namespace ExplicitBounds2.RothTheorem2.NSAddEqAdd3
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Sec135
variable (p : ℕ) [Fact p.Prime]

def oneEqPowZero (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

omit [Fact p.Prime] in
theorem isWeightedHomogeneous_pow_mul_pow_sub_mul_pow {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ)
    (hi : i ≤ m)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (m - i)) (e * p ^ m) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (m - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

omit [Fact p.Prime] in
theorem isWeightedHomogeneous_sum_mem_range {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e m : ℕ)
    (hf : ∀ i ≤ m, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (m + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (m - i))
        (e * p ^ m) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomogeneous_pow_mul_pow_sub_mul_pow p w (f i) e i m hi' (hf i hi')

omit [Fact p.Prime] in
theorem isWeightedHomogeneous_oneEq_rename2 (b c : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (oneEqPowZero p b) (rename (Prod.mk c) (wittPolynomial p ℤ m))
      ((if c = b then 1 else 0) * p ^ m) := by
  have h := isWeightedHomogeneous_sum_mem_range p (oneEqPowZero p b) (fun i => X (c, i))
      (if c = b then 1 else 0) m
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (oneEqPowZero p b) (c, i) using 1
      simp only [oneEqPowZero]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem isWeightedHomogeneous_oneEq_wittMul_pow2 (b : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (oneEqPowZero p b) (WittVector.wittMul p m) (p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have h6 := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) m
  conv at h6 => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one]
      at h6
  have hA := isWeightedHomogeneous_oneEq_rename2 p b 0 m
  have hB := isWeightedHomogeneous_oneEq_rename2 p b 1 m
  have hAB : IsWeightedHomogeneous (oneEqPowZero p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m))
          (p ^ m) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (oneEqPowZero p b)
      (∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i)) (p ^ m) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomogeneous_pow_mul_pow_sub_mul_pow p (oneEqPowZero p b) (WittVector.wittMul p i) 1 i m hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (oneEqPowZero p b) (C ((p : ℤ) ^ m) * WittVector.wittMul p m)
      (p ^ m) := by
    have heq : C ((p : ℤ) ^ m) * WittVector.wittMul p m =
        rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m) -
          ∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i) := by
      rw [← h6]
      simp [WittVector.wittMul]
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro a ha
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

theorem sum_mem_support_mul {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) :
    ∑ x ∈ a.support, a x * oneEqPowZero p 0 x = p ^ j := by
  have h := isWeightedHomogeneous_oneEq_wittMul_pow2 p 0 j (mem_support_iff.mp ha)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  simpa only [smul_eq_mul] using h

theorem zero_mul_pow_le {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ}
    (ha : a ∈ (WittVector.wittMul p j).support) {i : ℕ}
    (hi : a (0, i) ≠ 0) : a (0, i) * p ^ i ≤ p ^ j := by
  rw [← sum_mem_support_mul p ha]
  have hmem : ((0 : Fin 2), i) ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have := Finset.single_le_sum (f := fun x => a x * oneEqPowZero p 0 x)
      (fun _ _ => Nat.zero_le _) hmem
  simpa [oneEqPowZero] using this

theorem le39 {i j : ℕ} (h : p ^ i ≤ p ^ j) : i ≤ j := by
  by_contra hij
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ^ (j + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 0 < p ^ j := pow_pos (by omega) j
  have h5 : p ^ j < p ^ (j + 1) := by rw [pow_succ]; nlinarith
  omega

end Sec135

section Product
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def wittMulFilterEq (p : ℕ) [Fact p.Prime] (j : ℕ) : Finset (Fin 2 × ℕ →₀ ℕ) :=
  (WittVector.wittMul p j).support.filter fun a => a (0, j) = 0

def aevalUncurryCoeff (l U : WittVector p S) (a : Fin 2 × ℕ →₀ ℕ) (c : ℤ) : S :=
  aeval (Function.uncurry ![l.coeff, U.coeff]) (monomial a c)

theorem aevalUncurry_eq_coeff_mul {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) ≠ 0) (c : ℤ) (l l' U : WittVector p S) :
    aevalUncurryCoeff l U a c = l.coeff j * aevalUncurryCoeff l' U (a - Finsupp.single (0, j) 1) c := by
  have hp := (Fact.out : p.Prime).two_le
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hle := zero_mul_pow_le p ha hj
  have h1 : a (0, j) = 1 := by
    have : a (0, j) * p ^ j ≤ 1 * p ^ j := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpj
    omega
  have h0 : ∀ i, i ≠ j → a (0, i) = 0 := by
    intro i hij
    by_contra hi
    have hsub : ({((0 : Fin 2), j), (0, i)} : Finset (Fin 2 × ℕ)) ⊆ a.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hj
      · exact Finsupp.mem_support_iff.mpr hi
    have h6 : ((0 : Fin 2), j) ≠ (0, i) := fun h => hij (congrArg Prod.snd h).symm
    have := Finset.sum_le_sum_of_subset (f := fun x => a x * oneEqPowZero p 0 x) hsub
    rw [Finset.sum_pair h6, sum_mem_support_mul p ha] at this
    simp only [oneEqPowZero, if_true, h1, one_mul] at this
    have : 1 ≤ a (0, i) * p ^ i := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero hi (pow_pos (by omega) i).ne')
    omega
  have hsplit : a = Finsupp.single (0, j) 1 + (a - Finsupp.single (0, j) 1) := by
    ext x
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have h8 : monomial a c = X ((0 : Fin 2), j) * monomial (a - Finsupp.single (0, j) 1) c := by
    rw [X, monomial_mul, one_mul, ← hsplit]
  rw [aevalUncurryCoeff, aevalUncurryCoeff, h8, map_mul, aeval_X, aeval_monomial, aeval_monomial]
  congr 1
  refine congrArg _ (Finsupp.prod_congr fun x hx => ?_)
  obtain ⟨b, i⟩ := x
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exfalso
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hx
    by_cases hij : i = j
    · subst hij; simp [h1] at hx
    · rw [h0 i hij] at hx; simp at hx
  · rfl

theorem aevalUncurry_eq_zero {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) = 0) (c : ℤ) (l U : WittVector p S)
        (hl : ∀ i < j, l.coeff i = 0) : aevalUncurryCoeff l U a c = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ a.support, x.1 = 0 := by
    by_contra h
    push_neg at h
    have hw := sum_mem_support_mul p ha
    rw [Finset.sum_eq_zero (fun x hx => by simp [oneEqPowZero, h x hx])] at hw
    exact (pow_pos (by omega : 0 < p) j).ne' hw.symm
  obtain ⟨b, i⟩ := x
  simp only at hx0
  subst hx0
  have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hpi : p ^ i ≤ a (0, i) * p ^ i := by
    simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
  have hij : i ≤ j := le39 p (le_trans hpi (zero_mul_pow_le p ha hai))
  have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ hj))
  rw [aevalUncurryCoeff, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hx, mul_zero]
  show l.coeff i ^ a (0, i) = 0
  rw [hl i hij', zero_pow hai]

theorem verschiebung_wittVector_imp_add_wittVector_pow (j i : ℕ) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1).coeff i = if i = j then
        1 else 0 := by
  induction j generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 := WittVector.one_coeff_eq_of_pos (p := p) (R := S) i hi
      simp [h1, hi.ne']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases i with _ | i
    · simp [WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ, ih]
      simp

theorem verschiebung_wittVector_imp_add [CharP S p] (j : ℕ) (U : WittVector p S) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1 * U).coeff j = U.coeff 0
        ^ p ^ j := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius,
        WittVector.verschiebung_coeff_succ,
      ih, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']

theorem mul_coeff_eq_coeff2 [CharP S p] (l U : WittVector p S) (j : ℕ) :
    (l * U).coeff j = l.coeff j * U.coeff 0 ^ p ^ j +
      ∑ a ∈ wittMulFilterEq p j, aevalUncurryCoeff l U a ((WittVector.wittMul p j).coeff a) := by
  classical
  set c : S := ∑ a ∈ (WittVector.wittMul p j).support.filter (fun a => ¬ a (0, j) = 0),
    aevalUncurryCoeff 0 U (a - Finsupp.single (0, j) 1) ((WittVector.wittMul p j).coeff a) with hc
  have key : ∀ l' : WittVector p S, (l' * U).coeff j = l'.coeff j * c +
      ∑ a ∈ wittMulFilterEq p j, aevalUncurryCoeff l' U a ((WittVector.wittMul p j).coeff a) := by
    intro l'
    rw [WittVector.mul_coeff, WittVector.peval]
    conv_lhs => rw [MvPolynomial.as_sum (WittVector.wittMul p j), map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun a => a (0, j) = 0)]
    rw [add_comm, hc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_) rfl
    rw [Finset.mem_filter] at ha
    exact aevalUncurry_eq_coeff_mul ha.1 ha.2 _ l' 0 U
  have h0 : ∑ a ∈ wittMulFilterEq p j, aevalUncurryCoeff
      ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
      U a ((WittVector.wittMul p j).coeff a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [wittMulFilterEq, Finset.mem_filter] at ha
    exact aevalUncurry_eq_zero ha.1 ha.2 _ _ U
      (fun i hi => by rw [verschiebung_wittVector_imp_add_wittVector_pow, if_neg hi.ne])
  have hV := key ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
  rw [h0, add_zero, verschiebung_wittVector_imp_add, verschiebung_wittVector_imp_add_wittVector_pow, if_pos rfl,
      one_mul] at hV
  rw [key l, ← hV]

end Product

end ExplicitBounds2.RothTheorem2.NSAddEqAdd3
