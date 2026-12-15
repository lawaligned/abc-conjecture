module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.fn283

namespace LeMulImp
variable {𝓛 : Struct67} {fn286 optionBoolOption : Type}

abbrev Within (𝓛 : Struct67) := BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65)
abbrev Pred63 (𝓛 : Struct67) := BoolCube 𝓛.T × Fin 𝓛.field99

structure InjEqSome {boolCubeFinAdd fn290 I : Type} (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (existsAndAndOne : I → Option optionBoolOption) : Prop where
  inj : ∀ i i' t, existsAndAndOne i = some t → existsAndAndOne i' = some t → i = i'
  used : ∀ t, (∃ i, existsAndAndOne i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : fn286 ≃ Within 𝓛) (existsAndAndOne : Pred63 𝓛 → Option optionBoolOption)
def elimEqGt14 (n : 𝓛.bool) : Option (fn286 ⊕ optionBoolOption × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (existsAndAndOne (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def existsElimEqExistsAnd (z : fn286 ⊕ optionBoolOption × Bool) : Option 𝓛.bool :=
  if h : ∃ n, elimEqGt14 ν existsAndAndOne n = some z then some h.choose else none
def eqGtBind (boolCubeImpField : 𝓛.boolCubeFinAdd → 𝓛.field48 → F) (tg : 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) : ImpSrcImp 𝓛 :=
  ⟨boolCubeImpField, fun j s => (tg j s).bind (existsElimEqExistsAnd ν existsAndAndOne)⟩
def indicExistsBoolCube (o : Option fn286) : F := indic (∃ w : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev, o = some (ν.symm (w.1, .inl w.2)))
def inPolar (o : Within 𝓛) : 𝓛.bool := (o.1, o.2.map id .inr)

lemma elimEq_existsAnd_inPolar_eq (o : fn286) : elimEqGt14 ν existsAndAndOne (inPolar (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [elimEqGt14, inPolar]
lemma inPolar_eq_injective : (inPolar (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [inPolar]

variable {ν existsAndAndOne} {boolCubeImpField : 𝓛.boolCubeFinAdd → 𝓛.field48 → F} {tg : 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option (fn286 ⊕ optionBoolOption × Bool)} (ho : InjEqSome tg existsAndAndOne)
include ho

lemma eq577 {n n' z} (h : elimEqGt14 ν existsAndAndOne n = some z) (h' : elimEqGt14 ν existsAndAndOne n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : elimEqGt14 ν existsAndAndOne n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [elimEqGt14, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : existsAndAndOne (g, r) with _ | t <;> rcases e' : existsAndAndOne (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma existsElim_existsAnd_eq_some {z n} : existsElimEqExistsAnd ν existsAndAndOne z = some n ↔ elimEqGt14 ν existsAndAndOne n = some z := by
  unfold existsElimEqExistsAnd
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (eq577 ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma eqGt_existsAnd_boolCube_src {j s n} : (eqGtBind ν existsAndAndOne boolCubeImpField tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ elimEqGt14 ν existsAndAndOne n = some z := by
  simp only [eqGtBind, Option.bind_eq_some_iff, existsElim_existsAnd_eq_some ho]

lemma existsElim_existsAnd_inl_eq (o : fn286) : existsElimEqExistsAnd ν existsAndAndOne (.inl o) = some (inPolar (ν o)) := (existsElim_existsAnd_eq_some ho).2 (elimEq_existsAnd_inPolar_eq ..)
lemma existsElim_existsAnd_inr_eq {i t} (h : existsAndAndOne i = some t) (b) :
    existsElimEqExistsAnd ν existsAndAndOne (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (existsElim_existsAnd_eq_some ho).2 (by simp [elimEqGt14, h])

variable [Fintype optionBoolOption] {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} {v : (fn286 → Term (𝓛.l + 1)) → GroupRing} (hw : ExistsOneEq E boolCubeImpField tg v)
include hw

omit ho in
lemma eq_and_eq14 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma exists_existsAnd_eq_some (t b) : (∃ i, existsAndAndOne i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma eq_some {n z} (h : elimEqGt14 ν existsAndAndOne n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (exists_existsAnd_eq_some ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [elimEqGt14] at h
    exact ⟨_, h.1⟩

lemma eqGt_existsAnd_boolCube_existsSrc {j s n} (h : (eqGtBind ν existsAndAndOne boolCubeImpField tg).src j s = some n) :
    (eqGtBind ν existsAndAndOne boolCubeImpField tg).existsSrcOne n = some j.2.1 := by
  have e : ∃ p : 𝓛.boolCubeFinAdd × 𝓛.fn290, (eqGtBind ν existsAndAndOne boolCubeImpField tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (eqGt_existsAnd_boolCube_src ho).1 h
  obtain ⟨z', a', b'⟩ := (eqGt_existsAnd_boolCube_src ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [ImpSrcImp.existsSrcOne, dite_eq_left e, (eq_and_eq14 hw a a').1]

lemma eqGt_existsAnd_boolCube_existsSrc_eq_none_iff {n} : (eqGtBind ν existsAndAndOne boolCubeImpField tg).existsSrcOne n = none ↔ elimEqGt14 ν existsAndAndOne n = none := by
  rcases e : elimEqGt14 ν existsAndAndOne n with _ | z
  · simp [ImpSrcImp.existsSrcOne, eqGt_existsAnd_boolCube_src ho, e]
  · obtain ⟨j, s, h⟩ := eq_some ho hw e
    simp [eqGt_existsAnd_boolCube_existsSrc ho hw ((eqGt_existsAnd_boolCube_src ho).2 ⟨z, h, e⟩)]

lemma one_eq_and_eq_elimEq_existsAnd {n c} (h : (eqGtBind ν existsAndAndOne boolCubeImpField tg).existsSrcOne n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = elimEqGt14 ν existsAndAndOne n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (eqGt_existsAnd_boolCube_existsSrc_eq_none_iff (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := eq_some ho hw e
  exact ⟨j, s, Option.some.inj ((eqGt_existsAnd_boolCube_existsSrc ho hw ((eqGt_existsAnd_boolCube_src ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma sum_eq_gt_indicExists : ∑ p, wt (fun s => indicExistsBoolCube ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => indicExistsBoolCube ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.boolCubeFinAdd × 𝓛.fn290 | indicExistsBoolCube ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.boolCubeFinAdd)]
  have k : ∀ p : 𝓛.boolCubeFinAdd × 𝓛.fn290, ∃ w : Option (BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev), indicExistsBoolCube ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : indicExistsBoolCube ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := indic_eq_one_iff.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (eq_and_eq14 hw b b').1 (eq_and_eq14 hw b b').2

lemma boolCube_finAdd_abs_eqGt (c) : #{o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev | (eqGtBind ν existsAndAndOne boolCubeImpField tg).existsSrcOne (o.1, .inl o.2) = some c} ≤
    ∑ a : BoolCube 𝓛.T × 𝓛.fn293, wt fun s => indicExistsBoolCube ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : BoolCube 𝓛.T × 𝓛.fn293, wt (fun s => indicExistsBoolCube ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (BoolCube 𝓛.T × 𝓛.fn293) × 𝓛.fn290 | indicExistsBoolCube ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := BoolCube 𝓛.T × 𝓛.fn293)]
  rw [e, ← card_image_of_injective _ (f := fun o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (fn286 ⊕ optionBoolOption × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := one_eq_and_eq_elimEq_existsAnd ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact indic_eq_one_iff.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma eqGt_existsAnd_boolCube_isValid (h4 : card 𝓛.fn290 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BoolCube 𝓛.T × 𝓛.fn293, wt (fun s => indicExistsBoolCube ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => indicExistsBoolCube ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.fn290) :
    (eqGtBind ν existsAndAndOne boolCubeImpField tg).IsValid := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (eqGt_existsAnd_boolCube_src ho).1 h
    obtain ⟨z', a', b'⟩ := (eqGt_existsAnd_boolCube_src ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact eq_and_eq14 hw a a'
  · simp [eqGt_existsAnd_boolCube_existsSrc_eq_none_iff ho hw, elimEqGt14]
  · simp [eqGt_existsAnd_boolCube_existsSrc_eq_none_iff ho hw, elimEqGt14]
  · simp [eqGt_existsAnd_boolCube_existsSrc_eq_none_iff ho hw, elimEqGt14]
  · refine (boolCube_finAdd_abs_eqGt ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := sum_eq_gt_indicExists (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma eqGt_existsAnd_boolCube_eq (w : Within 𝓛 → Term (𝓛.l + 1)) : (eqGtBind ν existsAndAndOne boolCubeImpField tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, existsAndAndOne i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (exists_existsAnd_eq_some ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (exists_existsAnd_eq_some ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : Pred63 𝓛, (eqGtBind ν existsAndAndOne boolCubeImpField tg).existsSrcOne (i.1, .inr (.inl (i.2, false))) = none ↔ existsAndAndOne i = none :=
    fun i => by simp [eqGt_existsAnd_boolCube_existsSrc_eq_none_iff ho hw, elimEqGt14]
  rw [hw.2.2, ImpSrcImp.val]
  simp only [un, cn]
  refine (sum_indic_mul_eq (fun y i => (existsAndAndOne i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [eqGtBind]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, existsElim_existsAnd_inl_eq ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (exists_existsAnd_eq_some ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, existsElim_existsAnd_inr_eq ho hi]
      simp [hi]
  · by_cases q : ∃ i, existsAndAndOne i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, existsAndAndOne i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : existsAndAndOne i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, existsAndAndOne i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end LeMulImp
end
end CoreLib.Counting
