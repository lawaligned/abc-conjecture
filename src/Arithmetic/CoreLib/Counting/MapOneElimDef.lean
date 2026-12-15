module

public import Arithmetic.CoreLib.Counting.BoolGridBoolGridDef

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev bool2 (J : Type) (x : ℕ) := J ⊕ fn298 x × J × Bool
abbrev structBoolAbbrev (J : Type) (x w : ℕ) := J × (eqAddFinAbbrev x w ⊕ Struct49 x w) ⊕ Bool × bool2 J x
abbrev finBoolBoolAbbrev (J T : Type) (x w : ℕ) := fn298 x × finBool J T x w ⊕ Bool × bool2 J x
abbrev boolGridStructBoolFinBool (J finAbbrevEq T : Type) (x w : ℕ) := (boolGridBoolGridDef J finAbbrevEq x w ⊕ structBoolAbbrev J x w) ⊕ finBoolBoolAbbrev J T x w
abbrev optionEqAddBoolFin (J : Type) (x : ℕ) := Option (eq_add x) × J ⊕ fn298 x × J × boolFinMul (x + 1)
abbrev bool (J finAbbrevEq : Type) (x : ℕ) :=
  (J × (Bool ⊕ finAbbrevEq) ⊕ J × eqAddAbbrevEqAdd x) ⊕ fn298 x × J × boolFinMul (x + 1) ⊕ Bool × bool2 J x ⊕ Bool × bool2 J x

variable {x w D i s u m : ℕ} {p : AbbrevTriEq} {J finAbbrevEq T T' : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T] [Fintype T']
  (A : boolImpGrid x w) (fn205 : finAddBool J finAbbrevEq T x w) (actOnTheoremStruct : finAbbrevEq ↪ T) (em : eqAddAbbrevEqAdd x ↪ Fin w) (e : (Option (eq_add x) ⊕ fn298 x) ⊕ T ↪ T')

def elimEqGt12 (c : J → Bool ⊕ finAbbrevEq → F) (m : J → eqAddAbbrevEqAdd x → F) (q : Bool × bool2 J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def elimEqGtZeroEq (Y : fn298 x → finBool J T x w → F) (q : Bool × bool2 J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def indicEqGt (z : boolGridBoolGridDef J finAbbrevEq x w → F) (a : structBoolAbbrev J x w → F) : GroupRing :=
  indic ((fun q => a (.inr q)) = elimEqGt12 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def eqEq11 (z : boolGridBoolGridDef J finAbbrevEq x w → F) (a : structBoolAbbrev J x w → F) : GroupRing :=
  indicEqGt z a * indicMulIndic A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def eqGtEq4 (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) : GroupRing :=
  indic ((fun q => z (.inr (.inr q))) = elimEqGtZeroEq fun κ k => z (.inr (.inl (κ, k)))) *
    (indicEqGt (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      Struct28 A fn205 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def oneElimEq (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) (q : optionEqAddBoolFin J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => elimCondElim actOnTheoremStruct em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def mapOneElimDef (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) : optionEqAddBoolFin J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  fn25 e (Sum.map Prod.fst Prod.fst) (oneElimEq actOnTheoremStruct em z)
def elimEqGt9 : bool J finAbbrevEq x → boolGridStructBoolFinBool J finAbbrevEq T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma eqGt_mapOne_actOn_eq (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) : eqGt12 (mapOneElimDef actOnTheoremStruct em e z) = Pred25 actOnTheoremStruct em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := eqGt_map_eq_prod e _

lemma eq_gt_elimEq_eq_gt_inl_mul (c : J → Bool ⊕ finAbbrevEq → F) (m : J → eqAddAbbrevEqAdd x → F) (b : Bool) :
    wt (fun j => elimEqGt12 c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [eq_gt_inl_add_eq_gt_inr]; exact congrArg (_ + ·) zero10
lemma eq_gt_elimEq_eq (Y : fn298 x → finBool J T x w → F) (b : Bool) : wt (fun j => elimEqGtZeroEq Y (b, j)) = ∑ κ, boolAbsOneInlTrue (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [eq_gt_inl_add_eq_gt_inr, eq_sum_eq_gt2]
  simp only [elimEqGtZeroEq, Sum.elim_inl, Sum.elim_inr, zero10, zero_add]
  simp only [wt, boolAbsOneInlTrue, k]

variable {A}
lemma exists_card_zero_boolGrid (h0 : Eq17 A) (h1 : NeZeroImp A) (h2 : BoolImpGrid A D i p) :
    Exists2 D i p (card J) 0 (fun z : boolGridBoolGridDef J finAbbrevEq x w → F => eqGt12 (fun j => z (.inl j)) *
      indic (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (eqEq11 A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine exists_bool_imp_eq (f' := fun (z : boolGridBoolGridDef J finAbbrevEq x w → F) v => indicMulIndic A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : boolGridBoolGridDef J finAbbrevEq x w → F) v => elimEqGt12 (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (exists8 fun z => ?_)
  refine (exists_card_zero_unit h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [indicFalseEq, prod_indic_eq_indic, Prod.forall (α := J)]; rfl
  · simp only [eq_gt_elimEq_eq_gt_inl_mul]
    exact eq_gt_eq_sum fun v : J → eqAddFinAbbrev x w ⊕ Struct49 x w → F =>
      indic ((fun b => wt fun j => v j (fn236 b) * z (.inl (j, .inl (.inl false)))) = k) * indicMulIndic A _ _ _ v

lemma exists_add_one_card_mul_card_mul (h1 : NeZeroImp A) (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : FinAddBool3 fn205 D (i + 1) p u m) :
    Exists2 D (i + 1) p (card (fn298 x) * u) (card J * (2 * s) + card (fn298 x) * m)
      (fun z : (boolGridBoolGridDef J finAbbrevEq x w → F) × (structBoolAbbrev J x w → F) => eqEq11 A z.1 z.2)
      (fun z a => eqGtEq4 A fn205 (Sum.elim (Sum.elim z.1 z.2) a) * eqGt12 (mapOneElimDef actOnTheoremStruct em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [eqGtEq4, eqGt_mapOne_actOn_eq, mul_assoc]
  refine exists_bool_imp_eq (f' := fun (z : (boolGridBoolGridDef J finAbbrevEq x w → F) × (structBoolAbbrev J x w → F)) (Y : fn298 x × finBool J T x w → F) => indicEqGt z.1 z.2 *
    (Struct28 A fn205 (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * Pred25 actOnTheoremStruct em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => elimEqGtZeroEq fun κ k => Y (κ, k)) (exists8 fun z => ?_)
  refine ((exists_add_eq_gt (m' := 0) (exists_add_one_card fn205 actOnTheoremStruct em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => indicEqGt z.1 z.2)
    (fun _ => (ExistsSignTypeEq.indic _).f670928) fun _ => by simpa [indicEqGt] using nrm_indic_le_one _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [eq_gt_elimEq_eq]
  exact eq_gt_eq_sum fun Y : fn298 x → finBool J T x w → F => indic ((fun b => ∑ κ, boolAbsOneInlTrue (Y κ) b) = k) *
    (indicEqGt z.1 z.2 * (Struct28 A fn205 _ _ _ _ _ Y * Pred25 actOnTheoremStruct em _ _ Y))

lemma mapOne_actOn_inl_true (z z' : boolGridStructBoolFinBool J finAbbrevEq T x w → F) (h : (fun q => z (elimEqGt9 q)) = fun q => z' (elimEqGt9 q)) :
    (∀ j, mapOneElimDef actOnTheoremStruct em e z (j, .inl (.inl true)) = mapOneElimDef actOnTheoremStruct em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end CoreLib.Counting.NSBoolImpGrid
