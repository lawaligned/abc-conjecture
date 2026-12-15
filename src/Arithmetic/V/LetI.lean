module
public import Arithmetic.V.RingHomEquivAdd.AbsEqFinite

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [Struct69 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [Struct69 k'' G]
open Polynomial

omit [Struct69 k F] in
theorem one_coeff_mul_pow (P : fn3 k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : RingHomEquivAdd k F k' E) {P : fn3 k F}

omit [IsAlgClosed k] [Struct69 k F] [IsAlgClosed k'] [Struct69 k' E] in
theorem letI3 : letI := m.φ.toAlgebra; finrank F E = m.wdeg := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem letI5 : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (letI3 m ▸ m.zero_lt_wdeg)

omit [IsAlgClosed k] [Struct69 k F] [IsAlgClosed k'] [Struct69 k' E] in
theorem coordIdx_mul_eq_coordIdx (f g : E) : m.coordIdx (f * g) = m.coordIdx f * m.coordIdx g := map_mul _ f g

theorem coordIdx_ne_zero {f : E} (h : f ≠ 0) : m.coordIdx f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := letI5 m
  exact Algebra.norm_ne_zero_iff.2 h

theorem one_lt_one2 {Q : fn3 k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.eq52 Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← fn3.zero_lt_lt _ ((_root_.map_ne_zero _).2 a0), m.eq_mul7] at h
  exact (fn3.zero_lt_lt _ a0).1 ((mul_pos_iff_of_pos_left (m.zero_lt9 Q)).1 h)

theorem one_coordIdx_lt_one {f : E} (hf : ∀ Q, m.eq52 Q = P → Q.1 f ≤ 1) :
    P.1 (m.coordIdx f) ≤ 1 ∧ ∀ Q, m.eq52 Q = P → Q.1 f < 1 → P.1 (m.coordIdx f) < 1 := by
  let _ := m.φ.toAlgebra
  have := letI5 m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.zero_le_le _).1 (P.algebraMap_eq_zero _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (isIntegral6 A
    (fun Q h => hf Q (m.eq408 fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.zero_le_le _).1 (zero_le_one.trans P.one_eq_exp_sub_one_and_eq.2.1.ge)⟩, rfl⟩, transcendental_iff_not_mem_range.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.surjective5 P
      exact (m.zero_lt9 Q).ne ((Q.algebraMap_eq_zero a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.coordIdx f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [RingHomEquivAdd.coordIdx, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ one_lt_one2 m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.over_iff_eq Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem one_coordIdx_eq_one {f : E} (hf : ∀ Q, m.eq52 Q = P → Q.1 f = 1) : P.1 (m.coordIdx f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.surjective5 P
  have h6 : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.coordIdx f) * P.1 (m.coordIdx f⁻¹) = 1 := by
    rw [← map_mul, ← coordIdx_mul_eq_coordIdx, mul_inv_cancel₀ h6, RingHomEquivAdd.coordIdx, map_one, map_one]
  exact (one_coordIdx_lt_one m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (one_coordIdx_lt_one m fun Q h => by simp [hf Q h]).1))

theorem sum_mem_absEq_toFinset (P : fn3 k F) : ∑ Q ∈ (m.abs_eq_finite P).toFinset, m.e Q = m.wdeg :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.abs_eq_finite P)).symm.trans (m.sum_eq_wdeg P)

theorem coordIdx_eq_sum_mem (P : fn3 k F) (f : E) :
    P.fn66 (m.coordIdx f) = ∑ Q ∈ (m.abs_eq_finite P).toFinset, Q.fn66 f := by
  classical
  let _ := m.φ.toAlgebra
  have := letI5 m
  rcases eq_or_ne f 0 with rfl | h6
  · simp [RingHomEquivAdd.coordIdx, fn3.fn66]
  set S := (m.abs_eq_finite P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.eq52 Q = P := (m.abs_eq_finite P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : fn3 k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.fn66 (m.coordIdx (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.fn66 (m.coordIdx (t Q)) ∧
      ∀ Q' ∈ S, Q'.fn66 (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [RingHomEquivAdd.coordIdx, fn3.fn66]
    | insert Q T h ih =>
      obtain ⟨i0, oneLe7, addLePow⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [coordIdx_mul_eq_coordIdx, P.mul_eq_add3 (coordIdx_ne_zero m n) (coordIdx_ne_zero m i0), oneLe7, ← P.pow_eq_mul2]
        exact congrArg (P.fn66 · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.mul_eq_add3 n i0, addLePow Q' h', Q'.pow_eq_mul2, fn3.fn66, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.fn66 (m.coordIdx f) = ∑ Q ∈ S, Q.fn66 f * P.fn66 (m.coordIdx (t Q)) := fun f h6 => by
    obtain ⟨i0, oneLe7, addLePow⟩ := pr (·.fn66 f) S subset_rfl
    have := one_coordIdx_eq_one m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.fn66 f) fun Q h => by
      rw [map_div₀, Q.one_eq10 h6, Q.one_eq10 i0, addLePow Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, coordIdx_mul_eq_coordIdx, P.mul_eq_add3 (coordIdx_ne_zero m (div_ne_zero h6 i0)) (coordIdx_ne_zero m i0), oneLe7,
      fn3.fn66, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.one_eq_exp_sub_one_and_eq.2.2)
  rw [show m.coordIdx (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, letI3, ← zpow_natCast, P.pow_eq_mul2,
    P.one_eq_exp_sub_one_and_eq.2.1, mul_one, ← sum_mem_absEq_toFinset m P, Finset.sum_congr rfl fun Q h =>
      show Q.fn66 (m.φ P.u) * _ = m.e Q * P.fn66 (m.coordIdx (t Q)) by
        rw [RingHomEquivAdd.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.fn66 (m.coordIdx (t Q)) := fun Q h =>
    (P.zero_lt_lt (coordIdx_ne_zero m (t0 Q h))).2 ((one_coordIdx_lt_one m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.zero_lt9 Q).le (one Q h)).1 k
  rw [key f h6]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.zero_lt9 Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem sub_pow_dvd_of_exists_monic {f : E} (hf : ∀ Q, m.eq52 Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.wdeg ∧ (∀ c, χ.eval c = P.ev (m.coordIdx (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.coordIdx (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := letI5 m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.coordIdx (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have fn274 : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.zero_le_le _).1 (P.algebraMap_eq_zero _).ge
  obtain ⟨q, h10, h11, h14⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using one_coeff_mul_pow P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (one_coordIdx_lt_one m fun Q h => Q.1.map_sub_le ((Q.zero_le_le _).1 (Q.algebraMap_eq_zero _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.add_mul_eq
  have r : ∀ c, ρ ⟨_, fn274 c⟩ = c := fun c => (hρ _).trans (P.eq233 (by simp))
  refine ⟨q.map ρ, h14.map ρ, by rw [h14.natDegree_map, h11, LinearMap.charpoly_natDegree, letI3],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← h10]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, fn274 c⟩).symm
  · have := one_coeff_mul_pow P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, fn274 c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, h10]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, fn274 c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.one_eq_exp_sub_one_and_eq.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.eq233 (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem coordIdx_eq_prod_mem {f : E} (hf : ∀ Q, m.eq52 Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.eq52 Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.coordIdx f)) = ∏ Q ∈ (m.abs_eq_finite P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, h8, falseTrueDef⟩ := sub_pow_dvd_of_exists_monic m (P := P) (f := -f) (by simpa using hf)
  set S := (m.abs_eq_finite P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.eq52 Q = P := (m.abs_eq_finite P).mem_toFinset
  have h10 : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.zero_lt9 Q).le
  let c := fun Q : fn3 k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => falseTrueDef a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | h9
    · let _ := m.φ.toAlgebra
      have := letI5 m
      simp [z, RingHomEquivAdd.coordIdx]
    have fn274 : ∀ (Q : fn3 k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.zero_le_le _).1 (Q.algebraMap_eq_zero _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.one_eq10 ((_root_.map_ne_zero m.φ).2 P.one_eq_exp_sub_one_and_eq.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (fn274 Q _)
    rw [P.one_eq10 (coordIdx_ne_zero m h9), WithZero.exp_le_exp, neg_le_neg_iff, coordIdx_eq_sum_mem, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [h10, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.one_eq10 h9, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.zero_le_le, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (fn274 Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.zero_lt9 Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((sum_mem_absEq_toFinset m P).symm.trans (Finset.sum_congr rfl fun Q _ => (h10 Q).symm)).le))
  rw [h8, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, h10]

theorem coordIdx_eq_one {f : E} (hf : ∀ Q, m.eq52 Q = P → Q.1 (f - 1) < 1) : P.ev (m.coordIdx f) = 1 := by
  obtain ⟨χ, c1, -, h8, -⟩ := sub_pow_dvd_of_exists_monic m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := h8 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := one_coordIdx_eq_one m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.eq_zero_iff_one u.le).1 ((h8 a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem RingHomEquivAdd.push_varWt_eq_varWt (m : RingHomEquivAdd k F k' E) (f : E) : m.push (varWt k' f) = varWt k (m.coordIdx f) := by
  classical
  ext P
  rw [varWt_eq, coordIdx_eq_sum_mem, RingHomEquivAdd.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← varWt_eq]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem RingHomEquivAdd.one_coordIdx_le_one (m : RingHomEquivAdd k F k' E) (P : fn3 k F) {f : E} (hf : ∀ Q, m.eq52 Q = P → Q.1 f ≤ 1) :
    P.1 (m.coordIdx f) ≤ 1 ∧ m.σ (P.ev (m.coordIdx f)) = ∏ᶠ (Q) (_ : m.eq52 Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(one_coordIdx_lt_one m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.abs_eq_finite P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.abs_eq_finite P).toFinset ↔ m.eq52 Q = P := (m.abs_eq_finite P).mem_toFinset
  by_cases z : ∃ Q, m.eq52 Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.eq_zero_iff_one (one_coordIdx_lt_one m hf).1).2 ((one_coordIdx_lt_one m hf).2 Q a ((Q.eq_zero_iff_one (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.zero_lt9 Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.abs_eq_finite P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.eq52 Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.zero_lt9 Q
  have g2 : ∀ Q, m.eq52 Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.surjective5 P
  have h9 : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have h10 : ∀ Q, m.eq52 Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one h9, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.one_sub_algebraMap_lt_one (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f h9, coordIdx_mul_eq_coordIdx, P.mul_eq_mul3 (one_coordIdx_lt_one m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (one_coordIdx_eq_one m g2).le, coordIdx_eq_one m h10, one_mul,
    coordIdx_eq_prod_mem m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.eq233 (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f h9]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.eq233 (g1 Q (hS.1 h))]

end NS287.V

end
