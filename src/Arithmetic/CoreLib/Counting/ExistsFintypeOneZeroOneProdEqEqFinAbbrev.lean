module

public import Arithmetic.CoreLib.Counting.F670928AddEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.NSEqGtElim3
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {ι κ A G Q J J' finAbbrevEq arg19 Kv : Type} {T s : ℕ}

lemma eqGt_eq_eqGt13 {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ arg19) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : eqGt12 y' = eqGt12 y := by
  refine (eqGt_eq_prod_eqGt (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def extendMapZero (e : J → J') (e' : finAbbrevEq → arg19) (y : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) : J' × ((Bool ⊕ arg19) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : finAbbrevEq → arg19} {y y' : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F}
lemma extendMap_map_eq (he : e.Injective) (h6 : e'.Injective) (j t) :
    extendMapZero e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap h6).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma eq576 {j} (h : extendMapZero e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [extendMapZero, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma extendMap_inl_inr_eq (he : e.Injective) (h6 : e'.Injective) (i j) :
    (∀ k, extendMapZero e e' y (e i, .inl (.inr k)) = extendMapZero e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extendMap_map_eq he h6 i (.inl (.inr k))).symm.trans ((h _).trans (extendMap_map_eq he h6 j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (extendMap_map_eq he h6 i (.inl (.inr t))).trans ((h _).trans (extendMap_map_eq he h6 j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) i, extendMapZero e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma existsFintype_one_zero_one {f : (BoolCube T → ι → F) → GroupRing} {g : (BoolCube T → κ → F) → GroupRing} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, Unary (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : ExistsFintypeBoolCubeImpGroupRing 1 0 1 f g := by
  have z : Unary fun x : ι ⊕ Unit → F => x (.inr ()) := .aux45 _
  refine ⟨Unit, inferInstance, _, r, by simp, ExistsFintypeBoolCube.loc2 (one_eq_gt_indic z z z fun a _ _ => a = 0),
    fun x => ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.indic _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_indic_eq_mul_eq2 (0 : BoolCube T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_indic_eq_indic]
  exact congrArg (· * _) (indic_eq_indic (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype finAbbrevEq] [Fintype arg19]

lemma existsFintype_one_zero_one_prodEq_eq_finAbbrev (tendstoAtTop : card J ≤ card J') (hK : card finAbbrevEq ≤ card arg19) :
    ExistsFintypeBoolCubeImpGroupRing 1 0 1 (prodEqGtEq (T := T) (Q := Q) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (prodEqGtEq (Q := Q) (J := J') (finAbbrevEq := arg19) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le tendstoAtTop
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine existsFintype_one_zero_one (fun x p => extendMapZero e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => eq_gt_extend_eq_unary _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (eqGt_eq_eqGt13 (y' := extendMapZero e e' fun o => x g (q, o)) e.injective (fun j => eq576) ?_ ?_ ?_).symm
  · exact fun j b => extendMap_map_eq e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => extendMap_map_eq e.injective e'.injective j (.inr k)
  · exact extendMap_inl_inr_eq e.injective e'.injective

lemma existsFintype_one_zero_one_eqGt_eq_finAbbrev (tendstoAtTop : card J ≤ card J') :
    ExistsFintypeBoolCubeImpGroupRing 1 0 1 (eqGtEqBoolCube (T := T) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv)) (eqGtEqBoolCube (J := J') (finAbbrevEq := finAbbrevEq) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le tendstoAtTop
  have he := e.injective
  have hi : Function.Injective (id : finAbbrevEq → finAbbrevEq) := Function.injective_id
  refine existsFintype_one_zero_one (fun x => extendMapZero e id fun o => x (.inl o)) (fun p => eq_gt_extend_eq_unary _ _ _) fun x => ?_
  refine (eqGt_eq_eqGt13 (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := eq576 a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => extendMap_map_eq he hi j.2 (.inl (.inl b))
  · exact fun j k => extendMap_map_eq he hi j.2 (.inr k)
  · exact fun i j => extendMap_inl_inr_eq (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma eq_gt_prod_eq [Fintype A] [Fintype G] {f : (ι → F) → GroupRing} {g : (κ → F) → GroupRing} {L : (ι ⊕ A → F) → GroupRing}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : fn163 s L) (sg : ∀ x, ExistsSignTypeEq (L x)) (hr : ∀ n k, Unary (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    ExistsFintypeBoolCubeImpGroupRing (card Q * s) 0 (card Q * card A) (fun x : BoolCube T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : BoolCube T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    ExistsFintypeBoolCube.loc2 (card_mul_eq_gt_prod fun q => eq_gt_eq_gt11 hL (res q)), fun x => ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.aux5 fun _ => sg _,
    fun p => (hr _ _).eq_gt_eq_gt2 _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : BoolCube T → Q → (A → F) → GroupRing := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_prod_eq_prod fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_prod_eq_prod (Ψ h)).symm.trans (eq_gt_eq_sum fun u => ∏ q, Ψ h q (u q)).symm

end
end CoreLib.Counting.NSEqGtElim3
