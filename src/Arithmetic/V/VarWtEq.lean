module
public import Arithmetic.V.NSDefEqEq.OneAlgebraMapLeOne

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]
open NSDefEqEq WithZero

theorem defEq : ∃ t : F, DefEqEq k t := (Struct69.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem varWt_eq (f : F) (P : fn3 k F) : varWt k f P = P.fn66 f := by
  have : (Function.support fun P : fn3 k F => P.fn66 f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [fn3.fn66]
    obtain ⟨t, h⟩ := defEq (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.oneEq3 hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [fn3.fn66, hD P, e])
  rw [varWt, dif_pos this]
  rfl

theorem oneEq_varWt {f : F} (hf : f ≠ 0) : OneEqExp f (varWt k f) := fun P => by rw [varWt_eq, P.one_eq10 hf]

theorem varWt_zero_eq_zero : varWt k (0 : F) = 0 := Finsupp.ext fun P => by simp [varWt_eq, fn3.fn66]

theorem expEq_varWt {f : F} (hf : f ≠ 0) : ExpEqMax f (varWt k f)⁻ := expEq_sub_zero (oneEq_varWt hf)

theorem eq200 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := NSDefEqEq.eq_sum_single_one_of_exists_fin (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (zero_le36 (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem varWt_mul_eq_varWt_mul_add_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : varWt k (f * g) = varWt k f + varWt k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, varWt_eq, P.mul_eq_add3 hf hg]

theorem varWt_pow_eq_smul (f : F) (n : ℤ) : varWt k (f ^ n) = n • varWt k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, varWt_eq, P.pow_eq_mul2, smul_eq_mul]

theorem varWt_eq_zero_iff {f : F} : varWt k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [varWt_eq, P.algebraMap_eq_zero]⟩
  obtain ⟨P, hP⟩ := aux113 (transcendental_iff_not_mem_range.2 c) 0
  rw [map_zero, sub_zero, oneEq_varWt (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem varWt_degree_eq_finrank {t : F} (ht : Transcendental k t) : (varWt k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (DefEqEq.mk ht).inv2
  rw [finrank_eq_finrank (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.degree_eq_finrank (expEq_sub_zero (oneEq_inv_sub
      (oneEq_varWt fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem degree_eq_finrank {t : F} (ht : Transcendental k t) : (varWt k t)⁻.degree = finrank k⟮t⟯ F := (DefEqEq.mk ht).degree_eq_finrank (expEq_varWt fun e => ht (e ▸ isAlgebraic_zero))

theorem varWt_degree_eq_zero (f : F) : (varWt k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [varWt_zero_eq_zero, map_zero]
  · exact defEq.elim fun _ h => h.degree_eq_zero (oneEq_varWt hf)

theorem mem_spanRange_iff_exists {D : impVariableDef k F} : D ∈ spanRangeVarWt k F ↔ ∃ f : F, f ≠ 0 ∧ varWt k f = D := by
  have one : varWt k (1 : F) = 0 := varWt_eq_zero_iff.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans varWt_zero_eq_zero.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, h6, rfl⟩ := h
    obtain ⟨g, x2, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero h6 x2, varWt_mul_eq_varWt_mul_add_mul h6 x2⟩
  | smul n D _ h =>
    obtain ⟨f, h6, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ h6, varWt_pow_eq_smul f n⟩

theorem mem_eqGt_iff_zero {D : impVariableDef k F} {f : F} (hf : f ≠ 0) : f ∈ eqGtEq4 D ↔ 0 ≤ varWt k f + D := by
  rw [mem_eqGt_iff_sub hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, varWt_eq, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance finiteDimensionalEqGtInst (D : impVariableDef k F) : FiniteDimensional k (eqGtEq4 D) := defEq.elim fun _ h => h.finiteDimensional_eqGt D

theorem eqGt_eq_bot {D : impVariableDef k F} (hD : D.degree < 0) : eqGtEq4 D = ⊥ := defEq.elim fun _ h => h.eqGt_eq_bot hD

theorem finrankVariable_zero_impVariable_eq : finrankVariableDef (0 : impVariableDef k F) = 1 := by
  obtain ⟨t, h⟩ := defEq (k := k) (F := F)
  have a := h.finrankVariable_le_degree_add_one (D := 0) (by simp)
  have b := le72 (D := (0 : impVariableDef k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => mem_eqGt_iff_one.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem finrankVariable_le_degree_add_one {D : impVariableDef k F} (hD : -1 ≤ D.degree) : (finrankVariableDef D : ℤ) ≤ D.degree + 1 := defEq.elim fun _ h => h.finrankVariable_le_degree_add_one hD

theorem finrankVariable_sub_pointOf_le_finrankVariable (D : impVariableDef k F) (P : fn3 k F) :
    finrankVariableDef (D - pointOf P) ≤ finrankVariableDef D ∧ finrankVariableDef D ≤ finrankVariableDef (D - pointOf P) + 1 := defEq.elim fun _ h => h.finrankVariable_sub_pointOf_le_finrankVariable D P

theorem finrankVariable_le_finrankVariable_sub_add (D : impVariableDef k F) {E : impVariableDef k F} (hE : 0 ≤ E) :
    (finrankVariableDef D : ℤ) ≤ finrankVariableDef (D - E) + E.degree := defEq.elim fun _ h => h.finrankVariable_le_finrankVariable_sub_add D hE

theorem finrankVariable_add_eq_finrankVariable {D : impVariableDef k F} (hD : D ∈ spanRangeVarWt k F) (E : impVariableDef k F) : finrankVariableDef (E + D) = finrankVariableDef E := by
  obtain ⟨f, h6, rfl⟩ := mem_spanRange_iff_exists.1 hD
  rw [← sub_neg_eq_add, finrankVariableDef, eqGt_sub_eq_eqGt (inv_ne_zero h6) (oneEq_inv_sub (oneEq_varWt h6))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero h6)) _).finrank_eq.symm

theorem mem_spanRange {D : impVariableDef k F} (hD : D.degree = 0) (h : 0 < finrankVariableDef D) : D ∈ spanRangeVarWt k F := by
  obtain ⟨f, hf, h6⟩ := (Submodule.ne_bot_iff (eqGtEq4 D)).1 fun e => by
    rw [finrankVariableDef, e, finrank_bot] at h; exact h.false
  have := eq200 ((mem_eqGt_iff_zero h6).1 hf) (by rw [map_add, varWt_degree_eq_zero, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem eq_sum_single_one_of_exists_fin {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := NSDefEqEq.eq_sum_single_one_of_exists_fin hD hN

theorem eq334 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := eq200 h hd

theorem abs6 {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : fn3 k F | P.ev t ∈ S}.Finite := (DefEqEq.mk ht).abs6 hS

theorem finite3 {f : F} (hf : f ≠ 0) : {P : fn3 k F | P.1 f ≠ 1}.Finite := (varWt k f).hasFiniteSupport.subset fun P hP e => hP (by rw [oneEq_varWt hf P, e]; rfl)

theorem none_eq_sub_one {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ fn3 k F, (e none).fn66 t = -1 ∧
    ∀ a, varWt k (t - algebraMap k F a) = pointOf (e (some a)) - pointOf (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := Struct69.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [finrank_eq_finrank (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : impVariableDef k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = pointOf P := fun D h1 h2 =>
    (eq_sum_single_one_of_exists_fin h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (defEq_sub_algebraMap ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((varWt_degree_eq_finrank (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((degree_eq_finrank (ta a)).trans (congrArg _ (one a)))
  have h8 : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.zero_lt_lt (n0 a), ← varWt_eq]
    change max (varWt k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have powerOf : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((one_algebraMap_le_one P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (one_algebraMap_le_one P a))⟩, ← not_le, ← P.zero_le_le, ← varWt_eq, not_le]
    change max (-varWt k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((h8 a _).1 rfl).le (one_algebraMap_le_one _ a)
  have field71 : ∀ a, varWt k (t - algebraMap k F a) = pointOf (z a) - pointOf (w 0) := fun a => by
    rw [(powerOf a _).2 ((powerOf 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, field71⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((powerOf 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((powerOf 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).eq233 ((h8 a _).1 e.symm)).symm.trans ((z b).eq233 ((h8 b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((h8 _ P).2 (P.one_sub_algebraMap_lt_one c)).symm⟩, ⟨none, ((powerOf 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (field71 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((powerOf 0 _).1 e)
    change (w 0).fn66 t = -1
    simpa [varWt_eq, ne] using this

end NS287.V

end
