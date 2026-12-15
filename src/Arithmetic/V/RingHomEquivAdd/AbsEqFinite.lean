module
public import Arithmetic.V.Genus2ExistsGenus

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [Struct69 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [Struct69 k'' G]

omit [Struct69 k F] [Struct69 k' E] in
theorem transcendental5 (m : RingHomEquivAdd k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  transcendental_iff_not_mem_range.2 fun ⟨a, ha⟩ => transcendental_iff_not_mem_range.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [Struct69 k F] in
theorem ne_zero18 {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [Struct69 k F] [IsAlgClosed k'] [Struct69 k' E] in
theorem toSubfield_eq_map (m : RingHomEquivAdd k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [Struct69 k F] [IsAlgClosed k'] [Struct69 k' E] in
theorem finrank_map_eq_finrank (m : RingHomEquivAdd k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.wdeg := by
  rw [RingHomEquivAdd.wdeg, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem over2 (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) : m.Over Q (m.eq52 Q) := by
  obtain ⟨t, ht, -⟩ := Struct69.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := mem_iff_one_le (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.one_sub_algebraMap_lt_one (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => transcendental_iff_not_mem_range.1 (transcendental5 m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.zero_le_le _).1 (by rw [m.comm, Q.algebraMap_eq_zero])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem transcendental_and_zero_lt (P : fn3 k F) : ∃ t : F, Transcendental k t ∧ ∀ R : fn3 k F, 0 < R.fn66 t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := Struct69.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := aux420 P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ eqGtEq4 (n • pointOf P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : fn3 k F, 0 < R.fn66 s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (mem_eqGt_iff_sub (ne_zero18 s2)).1 s1 R
    rw [← zpow_neg_one, R.pow_eq_mul2] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := aux113 i 0
  rw [map_zero, sub_zero, ← R'.zero_lt_lt (ne_zero18 i)] at h
  rwa [e, ← k R' h]

theorem RingHomEquivAdd.aux215 (m : RingHomEquivAdd k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := Struct69.ex (k := k) (F := F)
  have := finiteDimensional4 (transcendental5 m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [toSubfield_eq_map, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem RingHomEquivAdd.zero_lt_wdeg (m : RingHomEquivAdd k F k' E) : 0 < m.wdeg := have := m.aux215; finrank_pos

theorem RingHomEquivAdd.comp_wdeg_eq_wdeg (n : RingHomEquivAdd k' E k'' G) (m : RingHomEquivAdd k F k' E) :
    (n.comp m).wdeg = n.wdeg * m.wdeg := by
  rw [mul_comm, RingHomEquivAdd.wdeg, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_map_eq_finrank n _

theorem RingHomEquivAdd.wdeg_eq_one_iff (m : RingHomEquivAdd k F k' E) : m.wdeg = 1 ↔ Function.Surjective m.φ := by
  rw [RingHomEquivAdd.wdeg, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem RingHomEquivAdd.over_iff_eq (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) (P : fn3 k F) :
    m.Over Q P ↔ m.eq52 Q = P := ⟨fun h => fn3.eq253 fun f hf => (h f).1 ((over2 m Q f).2 hf), fun h => h ▸ over2 m Q⟩

theorem RingHomEquivAdd.eq408 (m : RingHomEquivAdd k F k' E) {Q : fn3 k' E} {P : fn3 k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.eq52 Q = P := (fn3.eq253 fun f hf => (over2 m Q f).1 (h f hf)).symm

theorem RingHomEquivAdd.zero_lt9 (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) : 0 < m.e Q := by
  have h := (m.eq52 Q).one_eq_exp_sub_one_and_eq
  by_contra! c
  have := (fn3.zero_le_le _ _).2 ((over2 m Q ((m.eq52 Q).u ^ (-1 : ℤ))).1 ((Q.zero_le_le _).1 (by
    rw [map_zpow₀, Q.pow_eq_mul2]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [fn3.pow_eq_mul2, h.2.1] at this
  omega

theorem RingHomEquivAdd.eq_mul7 (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) (f : F) :
    Q.fn66 (m.φ f) = m.e Q * (m.eq52 Q).fn66 f := by
  rcases eq_or_ne f 0 with rfl | h6
  · simp [fn3.fn66]
  obtain ⟨-, u1, u0⟩ := (m.eq52 Q).one_eq_exp_sub_one_and_eq
  have z := zpow_ne_zero (-(m.eq52 Q).fn66 f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.fn66 (m.φ ((f * (m.eq52 Q).u ^ (-(m.eq52 Q).fn66 f)) ^ n)) := fun n =>
    (Q.zero_le_le _).2 ((over2 m Q _).2 ((fn3.zero_le_le _ _).1 (by
      rw [fn3.pow_eq_mul2, fn3.mul_eq_add3 _ h6 z, fn3.pow_eq_mul2, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.pow_eq_mul2, map_mul, Q.mul_eq_add3 ((map_ne_zero _).2 h6) ((map_ne_zero _).2 z),
    map_zpow₀, Q.pow_eq_mul2] at a b
  rw [RingHomEquivAdd.e]
  linarith

theorem one_lt_one_iff (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.eq52 Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | h6
  · simp
  rw [← Q.zero_lt_lt ((map_ne_zero _).2 h6), ← fn3.zero_lt_lt _ h6, m.eq_mul7, mul_pos_iff_of_pos_left (m.zero_lt9 Q)]

theorem RingHomEquivAdd.map_eq3 (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.eq52 Q).ev f) := by
  rcases le_or_gt ((m.eq52 Q).1 f) 1 with h | h
  · refine Q.eq233 ?_
    rw [← m.comm, ← map_sub, one_lt_one_iff]
    exact fn3.one_sub_algebraMap_lt_one _ h
  · rw [fn3.eq_zero74 _ h, map_zero, Q.eq_zero74 (not_le.1 fun c => h.not_ge ((over2 m Q f).1 c))]

theorem RingHomEquivAdd.comp_eq_and_comp (n : RingHomEquivAdd k' E k'' G) (m : RingHomEquivAdd k F k' E) (Q : fn3 k'' G) :
    (n.comp m).eq52 Q = m.eq52 (n.eq52 Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.eq52 Q) := by
  have h : (n.comp m).eq52 Q = m.eq52 (n.eq52 Q) :=
    ((n.comp m).over_iff_eq _ _).1 fun f => (over2 n Q _).trans (over2 m _ f)
  exact ⟨h, by rw [RingHomEquivAdd.e, h]; exact n.eq_mul7 Q _⟩

theorem RingHomEquivAdd.one_ringHom_eq (P : fn3 k F) : (1 : RingHomEquivAdd k F k F).eq52 P = P := RingHomEquivAdd.eq408 _ fun _ h => h

theorem RingHomEquivAdd.surjective5 (m : RingHomEquivAdd k F k' E) : Function.Surjective m.eq52 := fun P => by
  obtain ⟨t, ht, h⟩ := transcendental_and_zero_lt P
  obtain ⟨Q, hQ⟩ := aux113 (transcendental5 m ht) 0
  rw [map_zero, sub_zero, one_lt_one_iff] at hQ
  exact ⟨Q, (h _).1 ((fn3.zero_lt_lt _ (ne_zero18 ht)).2 hQ)⟩

theorem RingHomEquivAdd.abs_eq_finite (m : RingHomEquivAdd k F k' E) (P : fn3 k F) : {Q | m.eq52 Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := transcendental_and_zero_lt P
  exact (finite3 (ne_zero18 (transcendental5 m ht))).subset fun Q hQ =>
    ((one_lt_one_iff m Q t).2 ((fn3.zero_lt_lt _ (ne_zero18 ht)).1 ((h _).2 hQ))).ne

theorem sum_eq_sum_mem_toFinset {A : Type} [AddCommMonoid A] (m : RingHomEquivAdd k F k' E) (P : fn3 k F) (f : fn3 k' E → A) :
    ∑ᶠ (Q) (_ : m.eq52 Q = P), f Q = ∑ Q ∈ (m.abs_eq_finite P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.abs_eq_finite P)

theorem pull_pointOf_eq_sum (m : RingHomEquivAdd k F k' E) (P : fn3 k F) :
    m.pull (pointOf P) = ∑ Q ∈ (m.abs_eq_finite P).toFinset, m.e Q • pointOf Q := by
  rw [RingHomEquivAdd.pull, Finsupp.linearCombination_single, one_smul, sum_eq_sum_mem_toFinset]

open Classical in
theorem pull_pointOf_eq_zero (m : RingHomEquivAdd k F k' E) (P : fn3 k F) (Q : fn3 k' E) :
    m.pull (pointOf P) Q = if m.eq52 Q = P then m.e Q else 0 := by
  simp [pull_pointOf_eq_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem RingHomEquivAdd.sum_eq_wdeg (m : RingHomEquivAdd k F k' E) (P : fn3 k F) :
    ∑ᶠ (Q) (_ : m.eq52 Q = P), m.e Q = m.wdeg := by
  classical
  obtain ⟨t, ht, h⟩ := transcendental_and_zero_lt P
  have p := (h P).2 rfl
  have a : (varWt k t)⁺ = P.fn66 t • pointOf P := Finsupp.ext fun R => by
    change (varWt k t R)⁺ = _
    rw [varWt_eq, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (varWt k' (m.φ t))⁺ = P.fn66 t • m.pull (pointOf P) := Finsupp.ext fun Q => by
    change (varWt k' (m.φ t) Q)⁺ = _
    rw [varWt_eq, m.eq_mul7, Finsupp.smul_apply, pull_pointOf_eq_zero]
    have := m.zero_lt9 Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := varWt_degree_eq_finrank ht
  have d := varWt_degree_eq_finrank (transcendental5 m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, toSubfield_eq_map, finrank_map_eq_finrank,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, pull_pointOf_eq_sum] at d
  rw [sum_eq_sum_mem_toFinset]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem RingHomEquivAdd.Pred22.card {m : RingHomEquivAdd k F k' E} (h : m.Pred22) (P : fn3 k F) :
    {Q | m.eq52 Q = P}.ncard = m.wdeg := by
  have := m.sum_eq_wdeg P
  rw [sum_eq_sum_mem_toFinset, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.abs_eq_finite P)]
  simpa using this

theorem RingHomEquivAdd.pull_eq_mul (m : RingHomEquivAdd k F k' E) (D : impVariableDef k F) (Q : fn3 k' E) :
    m.pull D Q = m.e Q * D (m.eq52 Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, pull_pointOf_eq_zero]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem RingHomEquivAdd.mem_eqGt_pull_iff (m : RingHomEquivAdd k F k' E) (D : impVariableDef k F) (f : F) :
    m.φ f ∈ eqGtEq4 (m.pull D) ↔ f ∈ eqGtEq4 D := by
  rcases eq_or_ne f 0 with rfl | h6
  · simp
  simp only [mem_eqGt_iff_sub h6, mem_eqGt_iff_sub ((map_ne_zero m.φ).2 h6), m.pull_eq_mul, m.eq_mul7, ← mul_neg,
    mul_le_mul_iff_right₀ (m.zero_lt9 _)]
  exact ⟨fun h => m.surjective5.forall.2 h, fun h Q => h _⟩

theorem RingHomEquivAdd.push_pull_eq_wdeg (m : RingHomEquivAdd k F k' E) (D : impVariableDef k F) : m.push (m.pull D) = m.wdeg • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, pull_pointOf_eq_sum,
      map_sum, ← natCast_zsmul, ← m.sum_eq_wdeg P, sum_eq_sum_mem_toFinset, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [RingHomEquivAdd.push]

theorem RingHomEquivAdd.push_degree_eq_degree (m : RingHomEquivAdd k F k' E) (D : impVariableDef k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [RingHomEquivAdd.push, Finsupp.mapDomain_add]

theorem RingHomEquivAdd.pull_degree_eq_wdeg (m : RingHomEquivAdd k F k' E) (D : impVariableDef k F) :
    (m.pull D).degree = m.wdeg * D.degree := by
  rw [← m.push_degree_eq_degree, m.push_pull_eq_wdeg, map_nsmul, nsmul_eq_mul]

end NS287.V

end
