module
public import Arithmetic.V.OneLeOneAndEqAlgebraMapAdd
public import Arithmetic.V.ConstEq
public import Arithmetic.V.EqCompToLinearMap

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]
set_option linter.unusedSectionVars false

theorem eq_one5 {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := finiteDimensional_and_isSeparable_and ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem one_le_one9 (d : Derivation k F F) (P : fn3 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := one_sum_mem_aeval (transcendental4 P P.one_eq_exp_sub_one_and_eq.2.1) (isSeparable4 P P.one_eq_exp_sub_one_and_eq.2.1)
  obtain ⟨s1, s2⟩ := hs P (one_lt_one P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => one_le2 d P (one_lt_one P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := one_le_one_and_eq_algebraMap_add P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.one_eq_exp_sub_one_and_eq.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (one_lt_one P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem ne_zero_and_one_eq_one (P : fn3 k F) {u : F} (hu : P.fn66 u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [fn3.fn66] at hu
  exact ⟨this, by rw [P.one_eq10 this, hu, P.one_eq_exp_sub_one_and_eq.1]⟩

theorem one_mul_pow_add {d : Derivation k F F} (hd : d ≠ 0) (P : fn3 k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (eq_zero6 (isSeparable4 P P.one_eq_exp_sub_one_and_eq.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (one_le_one9 d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (one_lt_one P))

theorem ne_zero_and_one {d : Derivation k F F} (hd : d ≠ 0) (P : fn3 k F) {u : F} (hu : P.fn66 u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (eq_zero6 (isSeparable4 P P.one_eq_exp_sub_one_and_eq.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (ne_zero_and_one_eq_one P hu).2, div_self ((P.1.ne_zero_iff).2 (ne_zero25 P))]
  refine ⟨fun e => hd (eq_zero6 (isSeparable4 P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (ne_zero25 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (one_le_one9 d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (one_lt_one P))

theorem ne_zero10 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := finiteDimensional4 hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (eq_zero6 inferInstance d e)

theorem eqSub {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, EqSubExt d W := by
  obtain ⟨t, t₁, t₂⟩ := and13 (k := k) (F := F)
  obtain ⟨s, hs⟩ := one_sum_mem_aeval t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (eq_zero6 t₂ d e)
  have fin : ∀ f : F, {P : fn3 k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | h6
    · simp
    exact (finite3 h6).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.fn66 (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (finite3 t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.fn66 (d P.u) = 0 by
    rw [fn3.fn66, (one_le2 d P c.1.1 s1 c.2.le c.1.2 (one_lt_one P).le (s2 _ (one_lt_one P).le)).antisymm
      (c.2.ge.trans (one_le_one9 d P c.1.1)), WithZero.log_one, neg_neg])

theorem finrankVariable2 {W D : impVariableDef k F} (h : FinrankVariableAddExistsGenus (W + D)) (hD : D ∈ spanRangeVarWt k F) : FinrankVariableAddExistsGenus W := fun E => by
  rw [h E, add_sub_right_comm, finrankVariable_add_eq_finrankVariable hD]

theorem EqSubExt.finrankVariable [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : impVariableDef k F}
    (h : EqSubExt d W) : FinrankVariableAddExistsGenus W := by
  classical
  obtain ⟨t, ht, -⟩ := and13 (k := k) (F := F)
  have t0 := ne_zero10 hd ht
  have : Struct69 k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have h8 : φ RatFunc.X = t := by simp [φ]
  obtain ⟨x2, W₀, h₀⟩ := constEq2 (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := none_eq_sub_one (RatFunc.adjoin_X (K := k))
  have h9 := existsGenus_eq_zero (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • pointOf (e none)).degree = 0 := by simp [h₀.finrankVariable.wdeg.1, h9]
  obtain ⟨f, h6, hf⟩ := mem_spanRange_iff_exists.1 (mem_spanRange dg (by
    have := degree_add_one_le (W₀ + 2 • pointOf (e none))
    rw [dg, h9] at this
    omega))
  have key : ∀ (Q : fn3 k F) (π : RatFunc k), ((RingHomEquivAdd.mulSum φ).eq52 Q).fn66 π = 1 →
      Q.fn66 (d (φ π)) = (RingHomEquivAdd.mulSum φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.fn66 (φ π) = (RingHomEquivAdd.mulSum φ).e Q := ((RingHomEquivAdd.mulSum φ).eq_mul7 Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((RingHomEquivAdd.mulSum φ).zero_lt9 Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (ne_zero_and_one_eq_one _ hπ).1
    have u0 := pow_ne_zero (n + 1) (ne_zero25 Q)
    have := one_mul_pow_add hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.one_eq10 p0, o, hn, map_pow, Q.one_eq_exp_sub_one_and_eq.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [fn3.fn66, this, ← fn3.fn66, Q.mul_eq_add3 (pow_ne_zero _ (ne_zero25 Q)) (ne_zero_and_one hd Q Q.one_eq_exp_sub_one_and_eq.2.1).1,
      ← zpow_natCast, Q.pow_eq_mul2, Q.one_eq_exp_sub_one_and_eq.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := constEq (RingHomEquivAdd.mulSum φ) h₀ (W := W + (varWt k (d t) + varWt k (φ f))) fun Q => by
    have a := congrArg (· ((RingHomEquivAdd.mulSum φ).eq52 Q)) hf
    have b : Q.fn66 (φ f) = _ := (RingHomEquivAdd.mulSum φ).eq_mul7 Q f
    simp only [varWt_eq, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((RingHomEquivAdd.mulSum φ).eq52 Q)
    cases o with
    | none =>
      have h10 : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, fn3.pow_eq_mul2, e₁]; rfl)
      have c' : Q.fn66 t = -(RingHomEquivAdd.mulSum φ).e Q := 
        h8 ▸ ((RingHomEquivAdd.mulSum φ).eq_mul7 Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, h8, d.leibniz_inv, smul_eq_mul, neg_mul, fn3.fn66, Valuation.map_neg, ← fn3.fn66,
        Q.mul_eq_add3 (pow_ne_zero _ (inv_ne_zero h10)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.pow_eq_mul2, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← varWt_eq, e₂]
        simp)
      rw [map_sub, h8, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact finrankVariable2 hω.finrankVariable (add_mem (mem_spanRange_iff_exists.2 ⟨_, t0, rfl⟩)
    (mem_spanRange_iff_exists.2 ⟨_, (_root_.map_ne_zero φ).2 h6, rfl⟩))

end NS287.V

end
