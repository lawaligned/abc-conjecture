import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def
import Arithmetic.ExplicitBounds.NSLeExpSub.SupportEqDegreeEqMul
import Arithmetic.ExplicitBounds.NSLeExpSub.OneAevalDerivativeMul
import Arithmetic.ExplicitBounds.NSLeExpSub.Lemmas
import Arithmetic.ExplicitBounds.NSLeExpSub.OneExistsDerivationLeOne

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D
open NS287.V ExplicitBounds2.NSLeExpSub

private theorem push_eq_sum_mem {K Ω : Type} [Field K] [Algebra AlgebraicNumbers2 K] [Struct69 AlgebraicNumbers2 K] [Field Ω] [Algebra AlgebraicNumbers2 Ω]
    [Struct69 AlgebraicNumbers2 Ω] (m : RingHomEquivAdd AlgebraicNumbers2 K AlgebraicNumbers2 Ω) (D : impVariableDef AlgebraicNumbers2 Ω) (P : fn3 AlgebraicNumbers2 K) :
    m.push D P = ∑ Q ∈ (m.abs_eq_finite P).toFinset, D Q := by
  classical
  rw [RingHomEquivAdd.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem sum_mem_le_natDegree2 (S : Finset AlgebraicNumbers2) (k : AlgebraicNumbers2 → ℕ) {p : AlgebraicNumbers2[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ x2 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id x2).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem fn117 : FieldAlgebraAlgebraicNumbers2StructFinset := by
  intro Ω _ _ memOneZeroOneUpperEnd g s S hg hgen h6 h8 hS
  have : Struct69 AlgebraicNumbers2 Ω := ⟨⟨memOneZeroOneUpperEnd.t, memOneZeroOneUpperEnd.transcendental, memOneZeroOneUpperEnd.finite⟩⟩
  have := memOneZeroOneUpperEnd.finite
  set t := memOneZeroOneUpperEnd.t with x2
  have hsep : TranscendentalAndIsSeparable AlgebraicNumbers2 t := ⟨memOneZeroOneUpperEnd.transcendental, inferInstance⟩
  have htne : ∀ b : AlgebraicNumbers2, t - algebraMap AlgebraicNumbers2 Ω b ≠ 0 := fun b h => memOneZeroOneUpperEnd.transcendental (by
    rw [show memOneZeroOneUpperEnd.t = algebraMap AlgebraicNumbers2 Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = existsGenus2Zero AlgebraicNumbers2 Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine Genus2.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule AlgebraicNumbers2 Ω => finrank AlgebraicNumbers2 M) (Submodule.span_eq (eqGtEq4 D)).symm
  have hn2 : 2 ≤ memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def := by
    have hpos : 0 < memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def := Module.finrank_pos
    by_contra hlt
    have htop : AlgebraicNumbers2⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField AlgebraicNumbers2⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField AlgebraicNumbers2⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := existsGenus_eq_zero htop
    omega
  set R : impVariableDef AlgebraicNumbers2 Ω := supportEqGt AlgebraicNumbers2 t + (2 : ℤ) • (varWt AlgebraicNumbers2 t)⁻ with hR
  have h9 : ∀ Q : fn3 AlgebraicNumbers2 Ω, Q.fn66 t < 0 → R Q = 0 := by
    intro Q hQ
    have h1 : 1 < Q.1 t := not_le.1 fun h => (not_le.2 hQ) ((Q.zero_le_le t).2 h)
    have h2 : Q.fn66 t = -1 := by
      rw [fn3.fn66, h6 Q h1, WithZero.log_exp]
    have h10 : t ≠ 0 := fun e => by simp [e, fn3.fn66] at h2
    obtain ⟨-, h3⟩ := existsDerivation_ne_zero_and Q h10 (by rw [h2]; norm_num)
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, supportEq_eq_existsDerivation hsep, existsDerivationVariableDef, h3,
      show (varWt AlgebraicNumbers2 t)⁻ Q = (varWt AlgebraicNumbers2 t Q)⁻ from rfl, varWt_eq, h2]
    simp
  have h11 : ∀ (Q : fn3 AlgebraicNumbers2 Ω) (b : AlgebraicNumbers2), 0 < Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) →
      R Q = Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) - 1 := by
    intro Q b hQ
    have h14 : 0 ≤ Q.fn66 t := by
      rw [fn3.zero_le_le]
      have := ((Q.zero_lt_lt (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap AlgebraicNumbers2 Ω b)]
      exact Q.1.map_add_le this (one_algebraMap_le_one2 Q b)
    obtain ⟨-, h3⟩ := existsDerivation_ne_zero_and Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : existsDerivationEq AlgebraicNumbers2 Q.u (t - algebraMap AlgebraicNumbers2 Ω b) = existsDerivationEq AlgebraicNumbers2 Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, supportEq_eq_existsDerivation hsep, existsDerivationVariableDef, ← hd, h3,
      show (varWt AlgebraicNumbers2 t)⁻ Q = (varWt AlgebraicNumbers2 t Q)⁻ from rfl, varWt_eq, negPart_eq_zero.2 h14]
    simp
  have h15 : R.degree = 2 * (g : ℤ) - 2 + 2 * memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def := by
    rw [hR, map_add, map_zsmul, (supportEq_degree_eq_mul hsep).1, degree_eq_finrank memOneZeroOneUpperEnd.transcendental, hgg,
      smul_eq_mul]
    rfl
  have hfin : ∀ Q : fn3 AlgebraicNumbers2 Ω, 0 ≤ Q.fn66 t → 0 < Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω (Q.ev t)) := fun Q hQ =>
    (Q.zero_lt_lt (htne _)).2 (Q.one_sub_algebraMap_lt_one ((Q.zero_le_le t).1 hQ))
  have h16 : ∀ (Q : fn3 AlgebraicNumbers2 Ω) (b : AlgebraicNumbers2), 2 ≤ Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) →
      b ∈ S ∧ Q.1 (memOneZeroOneUpperEnd.d s) = exp (Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) - 1) := by
    intro Q b hQ
    have o1 : memOneZeroOneUpperEnd.Over Q b (Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.one_eq10 (htne b)]
    have h2 : 2 ≤ (Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b)).toNat := by omega
    refine ⟨hS Q b _ o1 h2, ?_⟩
    have fn94 := h8.2.2 Q b _ o1 h2
    rwa [Int.toNat_of_nonneg (by omega)] at fn94
  classical
  let T : AlgebraicNumbers2 → Finset (fn3 AlgebraicNumbers2 Ω) := fun b => (varWt AlgebraicNumbers2 (t - algebraMap AlgebraicNumbers2 Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : impVariableDef AlgebraicNumbers2 Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, varWt_eq]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def := by
    intro b
    have t3 : Transcendental AlgebraicNumbers2 (t - algebraMap AlgebraicNumbers2 Ω b) := fun h =>
      memOneZeroOneUpperEnd.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := AlgebraicNumbers2) (A := Ω) b))
    have hadj : AlgebraicNumbers2⟮t - algebraMap AlgebraicNumbers2 Ω b⟯ = AlgebraicNumbers2⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers2 (t - algebraMap AlgebraicNumbers2 Ω b))
          (IntermediateField.algebraMap_mem AlgebraicNumbers2⟮t - algebraMap AlgebraicNumbers2 Ω b⟯ b)))
    have h17 := varWt_degree_eq_finrank t3
    rw [hadj, Finsupp.degree_apply] at h17
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (varWt AlgebraicNumbers2 (t - algebraMap AlgebraicNumbers2 Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (varWt AlgebraicNumbers2 (t - algebraMap AlgebraicNumbers2 Ω b))⁺ Q := posPart_nonneg (varWt AlgebraicNumbers2 _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank AlgebraicNumbers2⟮t⟯ Ω := by
      simpa using h1.trans h17.le
    exact_mod_cast h2
  let fn136 : Finset AlgebraicNumbers2 := S.biUnion fun b => (T b).image fun Q => -Q.ev (memOneZeroOneUpperEnd.d s)
  have h18 : fn136.card ≤ S.card * memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', x3, x4⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := fn136) (t := (Finset.range (S.card * memOneZeroOneUpperEnd.finrankAlgebraicNumbers2Def + 1)).image (Nat.cast : ℕ → AlgebraicNumbers2)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 x3
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + memOneZeroOneUpperEnd.d s with hx
  have h19 : ∀ b ∈ S, ∀ Q : fn3 AlgebraicNumbers2 Ω, 0 < Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply x4
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (memOneZeroOneUpperEnd.d s) = -(l : AlgebraicNumbers2) := fn3.eq233 Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have h20 : ∀ (Q : fn3 AlgebraicNumbers2 Ω) (b : AlgebraicNumbers2), 2 ≤ Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.fn66 x = -(Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, fn94⟩ := h16 Q b hQ
    have hv1 : 1 < Q.1 (memOneZeroOneUpperEnd.d s) := by
      rw [fn94, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using one_algebraMap_le_one2 Q (l : AlgebraicNumbers2)
    have hxv : Q.1 x = Q.1 (memOneZeroOneUpperEnd.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [fn3.fn66, hxv, fn94, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := struct9 hsep
  set m := variableTranscendentalAndInclude (k := AlgebraicNumbers2) t with hm
  set y := AdjoinSimple.gen AlgebraicNumbers2 t with hy
  have hex : ∀ b : AlgebraicNumbers2, ∃ P : fn3 AlgebraicNumbers2 AlgebraicNumbers2⟮t⟯, P.fn66 (y - algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := aux263 hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have h22 : ∀ b, y - algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [fn3.fn66] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).one_eq10 (h22 b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮t⟯ b) < 1 := fun b =>
    ((P' b).zero_lt_lt (h22 b)).1 (by rw [hP' b]; norm_num)
  have h24 : ∀ b (Q : fn3 AlgebraicNumbers2 Ω), Q ∈ (m.abs_eq_finite (P' b)).toFinset ↔
      0 < Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (aux309 hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have h25 : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [push_eq_sum_mem]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (h24 b Q).1 hQ
    rw [h11 Q b this]
    omega
  have h26 : ∀ b ∈ S, (P' b).fn66 (m.coordIdx x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [coordIdx_eq_sum_mem, push_eq_sum_mem, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (h24 b Q).1 hQ
    rw [h11 Q b hQ']
    rcases lt_or_ge 1 (Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω b)) with h | h
    · exact ((h20 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => h19 b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.fn66 x := fun hpos => h19 b hb Q hQ' ((Q.zero_lt_lt hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [h15]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have h10 : 0 ≤ Q.fn66 t := by
      by_contra h
      rw [h9 Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := h11 Q (Q.ev t) (hfin Q h10)
    exact (h20 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.coordIdx x * aeval y B = aeval y A := by
    apply (algebraMap AlgebraicNumbers2⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have h27 : m.coordIdx x ≠ 0 := coordIdx_ne_zero m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (transcendentalAnd_gen hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine sub_pow_dvd (hyv b) hB ?_
    have h28 : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (one_algebraMap_le_one2 _ b)
    have hA : 0 ≤ (P' b).fn66 (aeval y A) := ((P' b).zero_le_le _).2 (one_aeval_le_one2 _ h28 A)
    have h29 : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero h27 hB0
    have hmul := (P' b).mul_eq_add3 h27 hB0
    rw [hAB'] at hmul
    have := h26 b hb
    rw [(P' b).one_eq10 hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (h25 b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := fn3.eq233 _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := fn3.eq233 _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, push_eq_sum_mem] at hP
    obtain ⟨Q, hQ, h30⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have h10 : 0 ≤ Q.fn66 t := by
      by_contra h
      exact h30 (h9 Q (not_le.1 h))
    have h1 := hfin Q h10
    have h2 := h11 Q _ h1
    have h3 : 2 ≤ Q.fn66 (t - algebraMap AlgebraicNumbers2 Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (h20 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((aux309 hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := sum_mem_le_natDegree2 S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (h25 b), ← hsum, RingHomEquivAdd.push_degree_eq_degree,
    h15] at hcast
  omega

end ExplicitBounds2.NSOneAlgebraMap
