import Arithmetic.ExplicitBounds.NSLeExpSub.LetI

section

noncomputable section

open NS287.V IntermediateField Polynomial
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem isIntegral5 {x f : F} [Algebra k[X] F]
    (hA : ∀ q, algebraMap k[X] F q = aeval x q)
    (hf : IsIntegral (Algebra.adjoin k {x}) f) : IsIntegral k[X] f := by
  obtain ⟨p, pm, hp⟩ := hf
  let φ : k[X] →+* Algebra.adjoin k {x} :=
    (aeval (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : Algebra.adjoin k {x})).toRingHom
  have hφ : Function.Surjective φ := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact ⟨q, Subtype.ext (by simp [φ, aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, x2⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts p).2 fun n => hφ _) pm
  refine ⟨q, x2, ?_⟩
  have e : (algebraMap (Algebra.adjoin k {x}) F).comp φ = algebraMap k[X] F :=
    ringHom_ext (fun a => by simp [φ, hA]) (by simp [φ, hA])
  rw [← e, ← eval₂_map, hq]
  exact hp

omit [IsAlgClosed k] [Struct69 k F] in
private theorem algebraMap_eq_aeval_gen {x : F} [Algebra k[X] k⟮x⟯] [Algebra k[X] F]
    [IsScalarTower k[X] k⟮x⟯ F] (e : ∀ q, algebraMap k[X] F q = aeval x q) (q : k[X]) :
    algebraMap k[X] k⟮x⟯ q = aeval (AdjoinSimple.gen k x) q := by
  apply (algebraMap k⟮x⟯ F).injective
  rw [← IsScalarTower.algebraMap_apply, e, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem one_le_one (A : Subalgebra k F) {f : F} (hf : IsIntegral A f)
    (P : fn3 k F) (hP : ∀ a ∈ A, P.1 a ≤ 1) : P.1 f ≤ 1 := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring]
    exact hf
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨P.1.valuationSubring, fun a ha => hP a ha⟩

variable {x : F} (hx : TranscendentalAndIsSeparable k x)
include hx

theorem zero_le_of_isIntegral_adjoin (f : F) :
    IsIntegral (Algebra.adjoin k {x}) f ↔ ∀ P : fn3 k F, 0 ≤ P.fn66 x → 0 ≤ P.fn66 f := by
  constructor
  · intro hf P hP
    rw [fn3.zero_le_le] at hP ⊢
    refine one_le_one _ hf P fun a ha => ?_
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact one_aeval_le_one2 P hP q
  · intro h
    refine isIntegral6 _ (fun P hP => ?_)
      ⟨x, Algebra.self_mem_adjoin_singleton k x, hx.1⟩
    rw [← fn3.zero_le_le]
    exact h P ((fn3.zero_le_le P x).2 (hP x (Algebra.self_mem_adjoin_singleton k x)))

theorem minpoly_coeff_eq_aeval (f : F) (hf : ∀ P : fn3 k F, 0 ≤ P.fn66 x → 0 ≤ P.fn66 f) (i : ℕ) :
    ∃ q : Polynomial k, (minpoly k⟮x⟯ f).coeff i =
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) q := by
  obtain ⟨_, _, _, _, e⟩ := algebraMap_eq_aeval (k := k) hx.1
  have hi : IsIntegral k[X] f := isIntegral5 e ((zero_le_of_isIntegral_adjoin hx f).2 hf)
  refine ⟨(minpoly k[X] f).coeff i, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hi, coeff_map]
  exact algebraMap_eq_aeval_gen e _

omit hx in
private theorem trace_eq_aeval {t : F} (ht : TranscendentalAndIsSeparable k t) (L : IntermediateField k F)
    (hL : L = k⟮t⟯) (g : F) (hg : ∀ P : fn3 k F, 0 ≤ P.fn66 t → 0 ≤ P.fn66 g) :
    ∃ q : k[X], (Algebra.trace L F g : F) = aeval t q := by
  subst hL
  obtain ⟨_, _, _, _, e⟩ := algebraMap_eq_aeval (k := k) ht.1
  have := finiteDimensional4 ht.1
  have hi : IsIntegral k[X] (Algebra.trace k⟮t⟯ F g) :=
    Algebra.isIntegral_trace (isIntegral5 e ((zero_le_of_isIntegral_adjoin ht g).2 hg))
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine ⟨q, ?_⟩
  change algebraMap k⟮t⟯ F _ = _
  rw [← hq, ← IsScalarTower.algebraMap_apply, e]

theorem natDegree_le_and_trace (m : ℕ) (f : F) (hf : f ∈ eqGtEq4 ((m : ℤ) • (varWt k x)⁻)) :
    ∃ q : Polynomial k, q.natDegree ≤ m ∧
      Algebra.trace k⟮x⟯ F f = Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) q := by
  rcases eq_or_ne f 0 with rfl | h6
  · exact ⟨0, by simp, by simp⟩
  have x0 : x ≠ 0 := fun h => hx.1 (h ▸ isAlgebraic_zero)
  have h8 : ∀ P : fn3 k F, -((m : ℤ) * max (-P.fn66 x) 0) ≤ P.fn66 f := fun P => by
    have := (mem_eqGt_iff_sub h6).1 hf P
    rwa [Finsupp.smul_apply, smul_eq_mul, show (varWt k x)⁻ P = (varWt k x P)⁻ from rfl, negPart_def,
      varWt_eq] at this
  have hxi : ∀ P : fn3 k F, P.fn66 x⁻¹ = -P.fn66 x := fun P => by
    simpa using P.pow_eq_mul2 x (-1)
  have e1 : k⟮x⟯ = k⟮x⁻¹⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
  have hsep : TranscendentalAndIsSeparable k x⁻¹ :=
    ⟨fun c => hx.1 (IsAlgebraic.inv_iff.1 c), by rw [← e1]; exact hx.2⟩
  obtain ⟨q, hq⟩ := trace_eq_aeval hx k⟮x⟯ rfl f fun P hP => by
    have := h8 P
    rwa [max_eq_right (by omega), mul_zero, neg_zero] at this
  have h9 : ∀ P : fn3 k F, 0 ≤ P.fn66 x⁻¹ → 0 ≤ P.fn66 (f * x ^ (-(m : ℤ))) :=
    fun P hP => by
    have := h8 P
    rw [hxi] at hP
    rw [P.mul_eq_add3 h6 (zpow_ne_zero _ x0), P.pow_eq_mul2, max_eq_left (by omega)] at *
    nlinarith
  obtain ⟨r, hr⟩ := trace_eq_aeval hsep k⟮x⟯ e1 _ h9
  have hmem : x ^ (-(m : ℤ)) ∈ k⟮x⟯ := zpow_mem (mem_adjoin_simple_self k x) _
  have h10 : (Algebra.trace k⟮x⟯ F (f * x ^ (-(m : ℤ))) : F) =
      x ^ (-(m : ℤ)) * (Algebra.trace k⟮x⟯ F f : F) := by
    have : f * x ^ (-(m : ℤ)) = (⟨_, hmem⟩ : k⟮x⟯) • f := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul]
  rw [h10, hq] at hr
  refine ⟨q, ?_, ?_⟩
  · rcases eq_or_ne q 0 with rfl | q0
    · simp
    let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
    have hrefl := eval₂_reflect_mul_pow (algebraMap k F) x⁻¹ r.natDegree r le_rfl
    rw [invOf_eq_inv, inv_inv] at hrefl
    have h4 : x ^ (-(m : ℤ)) * aeval x q =
        aeval x (reflect r.natDegree r) * x⁻¹ ^ r.natDegree := by
      rw [hr, aeval_def, ← hrefl, ← aeval_def]
    have key : aeval x (X ^ r.natDegree * q) = aeval x (X ^ m * reflect r.natDegree r) := by
      simp only [map_mul, map_pow, aeval_X]
      rw [zpow_neg, zpow_natCast, inv_pow] at h4
      field_simp at h4 ⊢
      linear_combination h4
    have x2 := transcendental_iff_injective.1 hx.1 key
    have h1 := congrArg natDegree x2
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q0, natDegree_X_pow] at h1
    have h2 := natDegree_mul_le (p := (X : k[X]) ^ m) (q := reflect r.natDegree r)
    have h3 := natDegree_reflect_le (N := r.natDegree) (p := r)
    rw [natDegree_X_pow, max_self] at *
    omega
  · apply (algebraMap k⟮x⟯ F).injective
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hq

end ExplicitBounds2.NSLeExpSub
