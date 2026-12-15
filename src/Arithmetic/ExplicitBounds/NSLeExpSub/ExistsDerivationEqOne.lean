import Arithmetic.ExplicitBounds.NSLeExpSub.ExistsDerivationEq

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

theorem existsDerivation_eq_one {x : F} (hx : TranscendentalAndIsSeparable k x) : existsDerivationEq k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := eq_one5 hx.1
  unfold existsDerivationEq
  split_ifs
  exact h.choose_spec

theorem eq_smul_existsDerivation {x : F} (hx : TranscendentalAndIsSeparable k x) (d : Derivation k F F) :
    d = d x • existsDerivationEq k x :=
  sub_eq_zero.1 (eq_zero6 hx.2 _ (by simp [existsDerivation_eq_one hx]))

theorem existsDerivation_eq_existsDerivation_mul {x t : F} (hx : TranscendentalAndIsSeparable k x) (ht : TranscendentalAndIsSeparable k t) (f : F) :
    existsDerivationEq k x f = existsDerivationEq k x t * existsDerivationEq k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (eq_smul_existsDerivation ht (existsDerivationEq k x))

omit [IsAlgClosed k] [Struct69 k F] in
private theorem pow_mem_frobenius_fieldRange {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem isSeparable2 {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := finiteDimensional4 ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := and13 (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := pow_mem_frobenius_fieldRange
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have h6 : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    h6 ▸ adjoin.finiteDimensional (int s)
  have irreducibleMapAlgebraMapAlgebraicClosure : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have h8 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic irreducibleMapAlgebraMapAlgebraicClosure (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have h9 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have h10 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← h6, adjoin.finrank (int s), adjoin.finrank (int t), h8])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM x2 y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 x2
      (h10.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem transcendentalAnd_iff_existsDerivation_ne {x t : F} (hx : TranscendentalAndIsSeparable k x) :
    TranscendentalAndIsSeparable k t ↔ existsDerivationEq k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := existsDerivation_eq_existsDerivation_mul hx ht x
    rw [existsDerivation_eq_one hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := transcendental_iff_not_mem_range.2 fun ⟨a, e⟩ => h (e ▸ (existsDerivationEq k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := finiteDimensional4 tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine isSeparable2 tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem transcendentalAnd2 (P : fn3 k F) : TranscendentalAndIsSeparable k P.u :=
  ⟨transcendental4 P P.one_eq_exp_sub_one_and_eq.2.1, isSeparable4 P P.one_eq_exp_sub_one_and_eq.2.1⟩

theorem transcendentalAnd : ∃ x : F, TranscendentalAndIsSeparable k x :=
  and13

end ExplicitBounds2.NSLeExpSub
