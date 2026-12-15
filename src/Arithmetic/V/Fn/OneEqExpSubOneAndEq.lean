module
public import Arithmetic.V.OneAlgebraMapLeOne

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
theorem mem_eqGt_iff_one {D : impVariableDef k F} {f : F} : f ∈ eqGtEq4 D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [Struct69 k F] in
theorem mem_eqGt_iff_sub {D : impVariableDef k F} {f : F} (hf : f ≠ 0) : f ∈ eqGtEq4 D ↔ ∀ P, -D P ≤ P.fn66 f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [fn3.fn66, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [Struct69 k F] in
theorem eqGt_le_eqGt3 {D E : impVariableDef k F} (h : D ≤ E) : eqGtEq4 D ≤ eqGtEq4 E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [Struct69 k F] in
theorem mul_mem_eqGt_add {D E : impVariableDef k F} {f g : F} (hf : f ∈ eqGtEq4 D) (hg : g ∈ eqGtEq4 E) :
    f * g ∈ eqGtEq4 (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.one_eq10 (P : fn3 k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.fn66 f) := by
  rw [fn3.fn66, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.mul_eq_add3 (P : fn3 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.fn66 (f * g) = P.fn66 f + P.fn66 g := by
  rw [fn3.fn66, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.pow_eq_mul2 (P : fn3 k F) (f : F) (n : ℤ) : P.fn66 (f ^ n) = n * P.fn66 f := by
  rw [fn3.fn66, map_zpow₀, WithZero.log_zpow, fn3.fn66, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.algebraMap_eq_zero (P : fn3 k F) (a : k) : P.fn66 (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [fn3.fn66]
  · simp [fn3.fn66, P.2.2 a h]

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.zero_le_le (P : fn3 k F) (f : F) : 0 ≤ P.fn66 f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [fn3.fn66]
  · rw [P.one_eq10 h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.zero_lt_lt (P : fn3 k F) {f : F} (hf : f ≠ 0) : 0 < P.fn66 f ↔ P.1 f < 1 := by
  rw [P.one_eq10 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.one_eq_exp_sub_one_and_eq (P : fn3 k F) : P.1 P.u = WithZero.exp (-1) ∧ P.fn66 P.u = 1 ∧ P.u ≠ 0 := ⟨one_eq_exp_sub_one P, by rw [fn3.fn66, one_eq_exp_sub_one, WithZero.log_exp, neg_neg], ne_zero17 P⟩

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.eq253 {P Q : fn3 k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := eq157 h

omit [Struct69 k F] in
theorem transcendental_iff_not_mem_range {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => transcendental2 fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem finiteDimensional4 {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := finiteDimensional2 ht

theorem and13 : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := transcendental_and_isSeparable

theorem isSeparable4 (P : fn3 k F) {t : F} (ht : P.fn66 t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, fn3.fn66] at ht
  refine isSeparable3 (transcendental7 P t0 ((P.zero_lt_lt t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, fn3.pow_eq_mul2] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem fn3.one_sub_algebraMap_lt_one (P : fn3 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [fn3.ev, dif_pos (one_sub_algebraMap_lt P hf)]
  exact (one_sub_algebraMap_lt P hf).choose_spec

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.eq233 (P : fn3 k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [fn3.ev, dif_pos ⟨a, ha⟩]
  exact eq167 P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [Struct69 k F] in
theorem fn3.eq_zero74 (P : fn3 k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (one_le_one4 P h)

theorem fn3.eq_zero_iff_one (P : fn3 k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.one_sub_algebraMap_lt_one hf, fun e => P.eq233 (by simpa using e)⟩

theorem fn3.add_eq_add10 (P : fn3 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.eq233 (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (fn3.one_sub_algebraMap_lt_one P hf) (fn3.one_sub_algebraMap_lt_one P hg))

theorem fn3.mul_eq_mul3 (P : fn3 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.eq233 (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (fn3.one_sub_algebraMap_lt_one P hf)
  · exact (mul_le_of_le_one_left' (one_algebraMap_le_one2 P _)).trans_lt (fn3.one_sub_algebraMap_lt_one P hg))

theorem fn3.add_mul_eq (P : fn3 k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.eq233 (by simp)
     map_zero' := P.eq233 (by simp)
     map_mul' f g := P.mul_eq_mul3 f.2 g.2
     map_add' f g := P.add_eq_add10 f.2 g.2 }, fun _ => rfl⟩

theorem fn3.one_aeval_le_one (P : fn3 k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨one_algebraMap_le_one2 P a, P.eq233 (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [fn3.add_eq_add10 P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [fn3.mul_eq_mul3 P hp.1 (hf i), hp.2]⟩

theorem mem_iff_one_le (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : fn3 k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := and13 (k := k) (F := F)
  have := finiteDimensional2 ht
  suffices ∃ P : fn3 k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact one_valuationSubring_eq ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := finiteDimensional2 ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact one_valuationSubring_eq ht' O hO hk h

theorem mem_one_le_one (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : fn3 k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := mem_iff_one_le (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem aux113 {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : fn3 k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := mem_one_le_one (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance infiniteInst : Infinite (fn3 k F) := by
  obtain ⟨t, ht, -⟩ := Struct69.ex (k := k) (F := F)
  choose P hP using aux113 ht
  exact Infinite.of_injective P fun a b e => eq167 (P b) (e ▸ hP a) (hP b)

theorem lead (D : impVariableDef k F) (P : fn3 k F) : ∃ l : eqGtEq4 D →ₗ[k] k,
    (∀ f : eqGtEq4 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : eqGtEq4 D, l f = 0 ↔ (f : F) ∈ eqGtEq4 (D - pointOf P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, one_eq_exp_sub_one P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have field13 : ∀ f : eqGtEq4 D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact mem_eqGt_iff_one.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, fn3.add_eq_add10 P (field13 f) (field13 g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, fn3.mul_eq_mul3 P (one_algebraMap_le_one2 P a) (field13 f),
        P.eq233 (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (fn3.eq_zero_iff_one P (field13 f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, mem_eqGt_iff_one]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | fn94
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne fn94] using mem_eqGt_iff_one.1 f.2 v

omit [IsAlgClosed k] [Struct69 k F] in
theorem approx (S : Finset (fn3 k F)) (a : fn3 k F → F) (n : fn3 k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := one_sub_eq_exp S a n

theorem isIntegral6 (A : Subalgebra k F) {f : F}
    (h : ∀ P : fn3 k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := mem_iff_one_le (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end NS287.V

end
