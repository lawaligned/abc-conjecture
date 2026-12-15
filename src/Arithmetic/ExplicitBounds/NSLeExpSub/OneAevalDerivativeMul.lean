import Arithmetic.ExplicitBounds.NSLeExpSub.VariableTranscendentalAndInclude

section

noncomputable section

open NS287.V IntermediateField Polynomial
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
theorem sub_pow_dvd {Q : fn3 k F} {y : F} {c : k}
    (hy : Q.1 (y - algebraMap k F c) = WithZero.exp (-1)) {p : k[X]} (hp : p ≠ 0) {e : ℕ}
    (he : Q.1 (aeval y p) ≤ WithZero.exp (-(e : ℤ))) : (X - C c) ^ e ∣ p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [← le_rootMultiplicity_iff hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hy1 : Q.1 y ≤ 1 := by
    rw [← sub_add_cancel y (algebraMap k F c)]
    exact Q.1.map_add_le (hy ▸ hlt.le) (one_algebraMap_le_one2 Q c)
  have hqc : q.eval c ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have h6 : Q.1 (aeval y q) = 1 := by
    obtain ⟨r, hr⟩ : X - C c ∣ q - C (q.eval c) := dvd_iff_isRoot.2 (by simp)
    have e1 : aeval y q = algebraMap k F (q.eval c) + (y - algebraMap k F c) * aeval y r := by
      have := congrArg (aeval y) hr
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      linear_combination this
    have hc1 : Q.1 (algebraMap k F (q.eval c)) = 1 := Q.2.2 _ hqc
    have hyr : Q.1 ((y - algebraMap k F c) * aeval y r) < 1 := by
      rw [map_mul, hy]
      exact mul_lt_one_of_lt_of_le hlt (one_aeval_le_one2 Q hy1 r)
    rw [e1, Q.1.map_add_eq_of_lt_left (hc1.symm ▸ hyr), hc1]
  have fn94 : Q.1 (aeval y p) = WithZero.exp (-(rootMultiplicity c p : ℤ)) := by
    conv_lhs => rw [hpq]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hy, h6, mul_one,
      ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [fn94, WithZero.exp_le_exp] at he
  omega

omit [IsAlgClosed k] [Struct69 k F] in
theorem sum_mem_le_natDegree (S : Finset (fn3 k F)) {y : F} {c : fn3 k F → k}
    (hc : Set.InjOn c S) (hy : ∀ Q ∈ S, Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
    (e : fn3 k F → ℕ) {p : k[X]} (hp : p ≠ 0)
    (he : ∀ Q ∈ S, Q.1 (aeval y p) ≤ WithZero.exp (-(e Q : ℤ))) :
    ∑ Q ∈ S, e Q ≤ p.natDegree := by
  have hd : ∏ Q ∈ S, (X - C (c Q)) ^ e Q ∣ p :=
    Finset.prod_dvd_of_coprime (fun Q hQ Q' hQ' x2 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id
        fun h => x2 (hc hQ hQ' h)).pow)
      fun Q hQ => sub_pow_dvd (hy Q hQ) hp (he Q hQ)
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _] at this
  simpa using this

omit [IsAlgClosed k] [Struct69 k F] in
theorem one_le_exp_sub_one (P : fn3 k F) {f : F} (hf : P.1 f < 1) :
    P.1 f ≤ WithZero.exp (-1) := by
  rcases eq_or_ne f 0 with rfl | h6
  · simp
  have := (P.zero_lt_lt h6).2 hf
  rw [P.one_eq10 h6, WithZero.exp_le_exp]
  omega

theorem one_le_one_and_eq_aeval_add (b : fn3 k F) {w : F} (hw : b.fn66 w = 1) (N : ℕ) {a : F}
    (ha : b.1 a ≤ 1) : ∃ (p : k[X]) (a' : F), b.1 a' ≤ 1 ∧ a = aeval w p + w ^ N * a' := by
  induction N with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ N ih =>
    obtain ⟨p, a', ha', e⟩ := ih
    have field7 : w ≠ 0 := fun h => by simp [h, fn3.fn66] at hw
    refine ⟨p + C (b.ev a') * X ^ N, (a' - algebraMap k F (b.ev a')) / w, ?_, ?_⟩
    · have h1 := one_le_exp_sub_one b (b.one_sub_algebraMap_lt_one ha')
      rw [map_div₀, b.one_eq10 field7, hw]
      exact div_le_one_of_le₀ h1 zero_le
    · rw [e, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
      field_simp
      ring

def sumMemRange6 (b : fn3 k F) (p : F[X]) : k[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (b.ev (p.coeff i)) * X ^ i

omit [IsAlgClosed k] [Struct69 k F] in
theorem sumMem_coeff_eq_coeff2 (b : fn3 k F) (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (sumMemRange6 b p).coeff i = b.ev (p.coeff i) := by
  simp only [sumMemRange6, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show i < p.natDegree + 1 by omega, ite_true]

omit [IsAlgClosed k] [Struct69 k F] in
theorem sumMem_natDegree_le_natDegree (b : fn3 k F) (p : F[X]) :
    (sumMemRange6 b p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

section Sec160

variable {x : F} [Struct69 k k⟮x⟯]

theorem one_le_exp_sub_variableTranscendental (Q : fn3 k F) {a : k⟮x⟯}
    (ha : ((variableTranscendentalAndInclude x).eq52 Q).1 a < 1) :
    Q.1 (a : F) ≤ WithZero.exp (-(variableTranscendentalAndInclude x).e Q) := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have h1 := (((variableTranscendentalAndInclude x).eq52 Q).zero_lt_lt a0).2 ha
  have h2 := (variableTranscendentalAndInclude x).eq_mul7 Q a
  have he := (variableTranscendentalAndInclude x).zero_lt9 Q
  have h6 : (variableTranscendentalAndInclude x).φ a ≠ 0 := (_root_.map_ne_zero _).2 a0
  change Q.1 ((variableTranscendentalAndInclude x).φ a) ≤ _
  rw [Q.one_eq10 h6, WithZero.exp_le_exp, h2]
  nlinarith

theorem one_le_one8 (Q : fn3 k F) {a : k⟮x⟯} (ha : ((variableTranscendentalAndInclude x).eq52 Q).1 a ≤ 1) :
    Q.1 (a : F) ≤ 1 :=
  (((variableTranscendentalAndInclude x).over_iff_eq Q _).2 rfl a).2 ha

theorem one_aeval_sub_aeval (Q : fn3 k F) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((variableTranscendentalAndInclude x).eq52 Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1) :
    Q.1 (aeval y p - aeval y (sumMemRange6 ((variableTranscendentalAndInclude x).eq52 Q) p)) ≤
      WithZero.exp (-(variableTranscendentalAndInclude x).e Q) := by
  set b := (variableTranscendentalAndInclude x).eq52 Q
  have e : aeval y p - aeval y (sumMemRange6 b p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i - algebraMap k k⟮x⟯ (b.ev (p.coeff i)) : k⟮x⟯) : F) * y ^ i := by
    rw [aeval_eq_sum_range, sumMemRange6, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← sub_mul, AddSubgroupClass.coe_sub]
    rfl
  rw [e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (one_le_exp_sub_variableTranscendental Q (b.one_sub_algebraMap_lt_one (hp i))) (pow_le_one' hy _)).trans_eq
    (mul_one _)

variable (b : fn3 k k⟮x⟯) {y : F} {c : fn3 k F → k}
  (hc : Set.InjOn c ((variableTranscendentalAndInclude x).abs_eq_finite b).toFinset)
  (hy : ∀ Q, (variableTranscendentalAndInclude x).eq52 Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

omit [Struct69 k F] hc in
theorem one_le_one3 (Q : fn3 k F) (hQ : (variableTranscendentalAndInclude x).eq52 Q = b) : Q.1 y ≤ 1 := by
  rw [← sub_add_cancel y (algebraMap k F (c Q))]
  refine Q.1.map_add_le ?_ (one_algebraMap_le_one2 Q _)
  rw [hy Q hQ, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem variableTranscendental_eq_wdeg_le {p : k⟮x⟯[X]} (hp : ∀ i, b.1 (p.coeff i) ≤ 1)
    (hr : sumMemRange6 b p ≠ 0) (fn94 : ∀ Q, (variableTranscendentalAndInclude x).eq52 Q = b →
      Q.1 (aeval y p) ≤ WithZero.exp (-(variableTranscendentalAndInclude x).e Q)) :
    ((variableTranscendentalAndInclude (k := k) x).wdeg : ℤ) ≤ p.natDegree := by
  set m := variableTranscendentalAndInclude (k := k) x
  set S := (m.abs_eq_finite b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.eq52 Q = b := (m.abs_eq_finite b).mem_toFinset
  have key := sum_mem_le_natDegree S hc (fun Q hQ => hy Q (hS.1 hQ))
    (fun Q => (m.e Q).toNat) hr fun Q hQ => by
      have h1 := fn94 Q (hS.1 hQ)
      have h2 := one_aeval_sub_aeval Q (p := p) (by rw [hS.1 hQ]; exact hp)
        (one_le_one3 b hy Q (hS.1 hQ))
      rw [hS.1 hQ] at h2
      rw [Int.toNat_of_nonneg (m.zero_lt9 Q).le]
      have := Valuation.map_sub_le Q.1 h1 h2
      rwa [sub_sub_cancel] at this
  rw [← sum_mem_absEq_toFinset m b]
  have h3 := sumMem_natDegree_le_natDegree b p
  calc ∑ Q ∈ S, m.e Q = ((∑ Q ∈ S, (m.e Q).toNat : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun Q _ => (Int.toNat_of_nonneg (m.zero_lt9 Q).le).symm
    _ ≤ p.natDegree := by exact_mod_cast key.trans h3

theorem one_coeff_le_one {p : k⟮x⟯[X]}
    (h6 : (p.natDegree : ℤ) < (variableTranscendentalAndInclude (k := k) x).wdeg)
    (fn94 : ∀ Q, (variableTranscendentalAndInclude x).eq52 Q = b → Q.1 (aeval y p) ≤ 1) (i : ℕ) :
    b.1 (p.coeff i) ≤ 1 := by
  by_contra hi
  push Not at hi
  obtain ⟨j, h8, hj⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => b.1 (p.coeff i)) ⟨0, by simp⟩
  have hmax : ∀ i, b.1 (p.coeff i) ≤ b.1 (p.coeff j) := fun i => by
    by_cases h : i ≤ p.natDegree
    · exact hj i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  set a := p.coeff j
  have h9 : 1 < b.1 a := hi.trans_le (hmax i)
  have a0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at h9
    exact not_lt_of_ge zero_le h9
  set p' := C a⁻¹ * p
  have hp' : ∀ i, b.1 (p'.coeff i) ≤ 1 := fun i => by
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i) zero_le
  have h10 : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero a0)
  have hr : sumMemRange6 b p' ≠ 0 := by
    intro h
    have := sumMem_coeff_eq_coeff2 b p' (i := j) (by rw [h10]; simp at h8; omega)
    rw [h, coeff_zero, coeff_C_mul, inv_mul_cancel₀ a0, b.eq233 (a := 1) (by simp)] at this
    exact zero_ne_one this
  have hv' : ∀ Q, (variableTranscendentalAndInclude x).eq52 Q = b →
      Q.1 (aeval y p') ≤ WithZero.exp (-(variableTranscendentalAndInclude x).e Q) := fun Q hQ => by
    have hlt : ((variableTranscendentalAndInclude x).eq52 Q).1 a⁻¹ < 1 := by
      rw [hQ, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h9
    rw [map_mul, aeval_C, map_mul]
    exact (mul_le_mul' (one_le_exp_sub_variableTranscendental Q hlt) (fn94 Q hQ)).trans_eq (mul_one _)
  have := variableTranscendental_eq_wdeg_le b hc hy hp' hr hv'
  rw [h10] at this
  omega

end Sec160

section Generator

variable {x : F} [Struct69 k k⟮x⟯] (b : fn3 k k⟮x⟯) {y : F} {c : fn3 k F → k}
  (hc : Set.InjOn c ((variableTranscendentalAndInclude x).abs_eq_finite b).toFinset)
  (hy : ∀ Q, (variableTranscendentalAndInclude x).eq52 Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

theorem one_minpoly_coeff_le :
    (∀ i, b.1 ((minpoly k⟮x⟯ y).coeff i) ≤ 1) ∧
      ((minpoly k⟮x⟯ y).natDegree : ℤ) = (variableTranscendentalAndInclude (k := k) x).wdeg := by
  set m := variableTranscendentalAndInclude (k := k) x
  have : FiniteDimensional k⟮x⟯ F := letI5 m
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  have m2 : G.Monic := minpoly.monic hyi
  have h6 : 0 < G.natDegree := minpoly.natDegree_pos hyi
  have h8 : (G.natDegree : ℤ) ≤ m.wdeg := by
    have h1 : G.natDegree ≤ Module.finrank k⟮x⟯ F := minpoly.natDegree_le y
    have h2 : Module.finrank k⟮x⟯ F = m.wdeg := letI3 m
    omega
  have hp0 : (X ^ G.natDegree - G).natDegree < G.natDegree := by
    rcases eq_or_ne (X ^ G.natDegree - G) 0 with h | h
    · rw [h, natDegree_zero]
      exact h6
    · rw [natDegree_lt_iff_degree_lt h]
      calc (X ^ G.natDegree - G).degree < (X ^ G.natDegree : k⟮x⟯[X]).degree :=
            degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree m2.ne_zero])
              (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, m2.leadingCoeff])
        _ = G.natDegree := degree_X_pow _
  have hc0 := one_coeff_le_one b hc hy (p := X ^ G.natDegree - G)
    (lt_of_lt_of_le (by exact_mod_cast hp0) h8)
    fun Q hQ => by
      rw [map_sub, minpoly.aeval, sub_zero, map_pow, aeval_X, map_pow]
      exact pow_le_one' (one_le_one3 b hy Q hQ) _
  have hG : ∀ i, b.1 (G.coeff i) ≤ 1 := fun i => by
    have e : G.coeff i = (X ^ G.natDegree : k⟮x⟯[X]).coeff i - (X ^ G.natDegree - G).coeff i := by
      rw [coeff_sub]
      ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ (hc0 i)
    rw [coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hG, le_antisymm h8 (variableTranscendental_eq_wdeg_le b hc hy hG ?_ fun Q _ => ?_)⟩
  · intro h
    have := sumMem_coeff_eq_coeff2 b G (i := G.natDegree) le_rfl
    rw [h, coeff_zero, m2.coeff_natDegree, b.eq233 (a := 1) (by simp)] at this
    exact zero_ne_one this
  · rw [minpoly.aeval, map_zero]
    exact zero_le

theorem adjoin_eq_top : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F := letI5 (variableTranscendentalAndInclude (k := k) x)
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  have h1 : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hyi, IntermediateField.finrank_top']
    have := (one_minpoly_coeff_le b hc hy).2
    have h2 : Module.finrank k⟮x⟯ F = (variableTranscendentalAndInclude (k := k) x).wdeg :=
      letI3 (variableTranscendentalAndInclude (k := k) x)
    omega)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, h1]
  rfl

end Generator

section Derivative

variable {x : F} [Struct69 k k⟮x⟯]

theorem one_existsDerivation_le_one_existsDerivation {w : k⟮x⟯} (t3 : TranscendentalAndIsSeparable k (w : F)) (Q : fn3 k F)
    (hb : ((variableTranscendentalAndInclude x).eq52 Q).fn66 w = 1) {a : k⟮x⟯}
    (ha : ((variableTranscendentalAndInclude x).eq52 Q).1 a ≤ 1) :
    Q.1 (existsDerivationEq k Q.u (a : F)) ≤ Q.1 (existsDerivationEq k Q.u (w : F)) := by
  set δ := existsDerivationEq k Q.u
  set b := (variableTranscendentalAndInclude x).eq52 Q
  have h6 : δ (w : F) ≠ 0 := (transcendentalAnd_iff_existsDerivation_ne (transcendentalAnd2 Q)).1 t3
  obtain ⟨p, a', ha', e⟩ := one_le_one_and_eq_aeval_add b hb (Q.fn66 (δ (w : F))).toNat ha
  set N := (Q.fn66 (δ (w : F))).toNat
  have hcoe : (a : F) = aeval (w : F) p + (w : F) ^ N * (a' : F) := by
    have := congrArg (IntermediateField.val k⟮x⟯) e
    rwa [map_add, map_mul, map_pow, ← aeval_algHom_apply] at this
  have hreg : Q.1 (a' : F) ≤ 1 := one_le_one8 Q ha'
  have field7 : w ≠ 0 := fun h => by simp [h, fn3.fn66] at hb
  have hw1 : Q.1 (w : F) ≤ WithZero.exp (-1) :=
    (one_le_exp_sub_variableTranscendental Q ((b.zero_lt_lt field7).1 (by omega))).trans
      (WithZero.exp_le_exp.2 (by have := (variableTranscendentalAndInclude x).zero_lt9 Q; omega))
  have h8 : Q.1 (w : F) ≤ 1 :=
    hw1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h9 : Q.1 ((w : F) ^ N) ≤ Q.1 (δ (w : F)) := by
    rw [map_pow, Q.one_eq10 h6]
    calc Q.1 (w : F) ^ N ≤ WithZero.exp (-1) ^ N := pow_le_pow_left₀ zero_le hw1 N
      _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
      _ ≤ WithZero.exp (-Q.fn66 (δ (w : F))) :=
        WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (Q.fn66 (δ (w : F))); omega)
  have hN : Q.1 (N : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact one_algebraMap_le_one2 Q _
  rw [hcoe, map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine Q.1.map_add_le ?_ (Q.1.map_add_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul' (one_aeval_le_one2 Q h8 _) le_rfl).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' h9 (one_existsDerivation_le_one Q hreg)).trans_eq (mul_one _)
  · rw [map_mul, map_mul, map_mul, map_pow]
    calc _ ≤ 1 * (1 * (1 * Q.1 (δ (w : F)))) :=
          mul_le_mul' hreg (mul_le_mul' hN (mul_le_mul' (pow_le_one' h8 _) le_rfl))
      _ = _ := by simp

omit [IsAlgClosed k] [Struct69 k F] [Struct69 k k⟮x⟯] in
theorem aeval_sub_aeval_derivative (δ : Derivation k F F) (p : k⟮x⟯[X]) (y : F) :
    δ (aeval y p) - aeval y (derivative p) * δ y =
      ∑ i ∈ Finset.range (p.natDegree + 1), y ^ i * δ ((p.coeff i : k⟮x⟯) : F) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, derivative_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, map_mul (aeval y), map_mul (aeval y), aeval_C, aeval_C,
    map_pow (aeval y), aeval_X, Derivation.leibniz,
    Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply,
    map_pow, aeval_X]
  ring

theorem one_aeval_derivative_mul {w : k⟮x⟯} (t3 : TranscendentalAndIsSeparable k (w : F)) (Q : fn3 k F)
    (hb : ((variableTranscendentalAndInclude x).eq52 Q).fn66 w = 1) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((variableTranscendentalAndInclude x).eq52 Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1)
    (hpy : aeval y p = 0) :
    Q.1 (aeval y (derivative p) * existsDerivationEq k Q.u y) ≤ Q.1 (existsDerivationEq k Q.u (w : F)) := by
  have e := aeval_sub_aeval_derivative (existsDerivationEq k Q.u) p y
  rw [hpy, map_zero, zero_sub] at e
  rw [← Valuation.map_neg, e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (pow_le_one' hy _) (one_existsDerivation_le_one_existsDerivation t3 Q hb (hp i))).trans_eq
    (one_mul _)

end Derivative

end ExplicitBounds2.NSLeExpSub
