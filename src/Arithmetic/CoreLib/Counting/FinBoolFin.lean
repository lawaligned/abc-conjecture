module

public import Arithmetic.CoreLib.Counting.ElimEqGt
public import Arithmetic.CoreLib.Counting.BoolImpDef

@[expose] public section

namespace CoreLib.Counting.NSAux.NSEqZeroOr
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D arg74 X Λ W : Type} [Fintype D] [Fintype arg74] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev fn298 (D arg74 : Type) := D × fn297 D arg74 × fn297 D arg74

section cells
variable (cl : fn298 D arg74 → Bool → Fin z → Λ) (g : abbrevDivNotEq D arg74)
def falseTrueDef : Fin 4 → Fin z → Λ := ![cl (oneInlFalse g) false, cl (oneInlTrueOneInr g) false, cl (oneInlFalse g) true, cl (oneInlTrueOneInr g) true]
def addMul2 (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ := falseTrueDef cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - field31 s * 4)))
def condCondOneFalse (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![condOneCond (!b) false false, condOneCond (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev finBoolFin (D arg74 Λ : Type) (z : ℕ) := Λ ⊕ (abbrevDivNotEq D arg74 × Fin 4) × Bool × Fin z
def eqCondInl (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : finBoolFin D arg74 Λ z :=
  let v := condCondOneFalse b p t
  let u := cond t (.inl (addMul2 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (falseTrueDef cl g v j), .inl (falseTrueDef cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : fn298 D arg74 → Bool → Fin z → Λ) (n : fn298 D arg74 → X → ℕ)
def oneDefLemmaInjective (g : abbrevDivNotEq D arg74) (v : Fin 4) (o : X) : X × fn297 D arg74 := (oneDefImp π g v o, fn61 g v)
lemma oneDef_injective (g : abbrevDivNotEq D arg74) (v) : (oneDefLemmaInjective π g v).Injective := fun _ _ h => (oneDefImp π g v).injective (congrArg Prod.fst h)
def defPredImp (o : X) (g : abbrevDivNotEq D arg74) : ℕ × ℕ := (n (oneInlFalse g) o, n (oneInlTrueOneInr g) o)
def Pred41 (a : X × fn297 D arg74 → Λ → W) : Prop :=
  (∀ (k : divNotOne D arg74) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (oneInlFalse g) o - field31 (defPredImp n o g) * 4 →
      a (oneDefLemmaInjective π g 0 o) (falseTrueDef cl g 0 j) = a (oneDefLemmaInjective π g 2 o) (falseTrueDef cl g 2 j)) ∧
    ∀ j : Fin z, j < n (oneInlTrueOneInr g) o - field31 (defPredImp n o g) * 4 →
      a (oneDefLemmaInjective π g 1 o) (falseTrueDef cl g 1 j) = a (oneDefLemmaInjective π g 3 o) (falseTrueDef cl g 3 j)
def fn129 (a : X × fn297 D arg74 → Λ → W) (g : abbrevDivNotEq D arg74) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  addMulDef (addMul2 cl g (defPredImp n o g)) j fun v => a (oneDefLemmaInjective π g v o)

variable {π cl n}
lemma fin_lt_imp_iff {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e : j < a - m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j - (a - m)) (by omega)
lemma add_mul_of_lt_mul {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p / 4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
lemma field_defPred_mul_le (o : X) (g : abbrevDivNotEq D arg74) : field31 (defPredImp n o g) * 4 ≤ n (oneInlFalse g) o ∧ field31 (defPredImp n o g) * 4 ≤ n (oneInlTrueOneInr g) o :=
  le_min_iff.1 (field_mul_le_min (defPredImp n o g))

lemma one_zero_eq_one (hn : ∀ k o, n k o ≤ z) (a : X × fn297 D arg74 → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (fn37 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (fn37 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    Pred41 π cl n a ∧ ∀ u : (abbrevDivNotEq D arg74 × X) × Fin z, u.2 < field31 (defPredImp n u.1.2 u.1.1) →
      fn129 π cl n a u.1.1 u.1.2 u.2 0 = fn129 π cl n a u.1.1 u.1.2 u.2 2 ∧
      fn129 π cl n a u.1.1 u.1.2 u.2 1 = fn129 π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [elim_oneInl_divNot_abbrevDiv.surjective.forall, Sum.forall, Sum.forall, Pred41, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := abbrevDivNotEq D arg74 × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := field_defPred_mul_le (n := n) o g
  have k' : field31 (defPredImp n o g) ≤ z := by have := hn (oneInlFalse g) o; omega
  refine (and_congr (fin_lt_imp_iff k.1 (hn ..) _) (fin_lt_imp_iff k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [add_mul_of_lt_mul k', add_mul_of_lt_mul k']
  simp only [funext_iff, imp_and, forall_and]
  rfl

abbrev fn221 (D arg74 Λ : Type) (z : ℕ) := (fn297 D arg74 × fn297 D arg74) × finBoolFin D arg74 Λ z
variable (cl) in
def eqZeroOneRcases (m : divNotOne D arg74 → ℕ) (b b' : Bool) (k : divNotOne D arg74) (p : Fin 5) : Pred12 z (fn221 D arg74 Λ z) :=
  (if p = 0 then m (oneRcasesAbs b b' k) else 0, (false, true), fun t j =>
    (cond t (absTrueInl b' k.1.2.2, k.1.2.2) (absTrueInl b k.1.2.1, k.1.2.1), .inl (cl (oneRcasesAbs b b' k) t j)))
variable (cl) in
def mulEqGt (μ : abbrevDivNotEq D arg74 → boolImpDef) (b : Bool) (g : abbrevDivNotEq D arg74) (p : Fin 5) : Pred12 z (fn221 D arg74 Λ z) :=
  (mul10 b (μ (fn245 b p g)) p, sd b p, fun t j =>
    ((fn61 (fn245 b p g) (condCondOneFalse b p t), absTrueInl b (fn61 (fn245 b p g) (condCondOneFalse b p t))), eqCondInl cl (fn245 b p g) b (μ (fn245 b p g)).1 p t j))
variable (π cl n) in
def field34 (μ : X → abbrevDivNotEq D arg74 → boolImpDef) (op : X → Bool) (q : divNotOne D arg74 ⊕ abbrevDivNotEq D arg74) (p : Fin 5) (o : X) : Pred12 z (fn221 D arg74 Λ z) :=
  q.elim (fun k => eqZeroOneRcases cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => mulEqGt cl (μ o) (op o) g p
variable (π) in
def eqGtAbsTrueOne (b : Bool) (x : X × fn297 D arg74) : X × fn297 D arg74 × fn297 D arg74 := (eqGt13 π (absTrueInl b x.2) x.1, x.2, absTrueInl b x.2)
variable (π cl n) in
def PredEqGt (μ : X → abbrevDivNotEq D arg74 → boolImpDef) (op : X → Bool) (a : X × fn297 D arg74 → finBoolFin D arg74 Λ z → W) : Prop :=
  Pred41 π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, FinLtMul (!op o) (field31 (μ o g).1) ((μ o g).2 !op o) (addMul2 cl g (μ o g).1)
    fun v l => a (oneDefLemmaInjective π g v o) (l.map id ((g, v), ·))

variable {μ : X → abbrevDivNotEq D arg74 → boolImpDef} {op : X → Bool}
lemma fin_lt_field_one (hμ : ∀ o g, (μ o g).1 = defPredImp n o g) (a : X → fn221 D arg74 Λ z → W) :
    (∀ q o p (j : Fin z), j < (field34 π cl n μ op q p o).1 →
      a (elimEqGtCondEqGt π q (field34 π cl n μ op q p o).2.1.1 o) ((field34 π cl n μ op q p o).2.2 false j) =
        a (elimEqGtCondEqGt π q (field34 π cl n μ op q p o).2.1.2 o) ((field34 π cl n μ op q p o).2.2 true j)) ↔
    PredEqGt π cl n μ op fun x l => a (eqGtAbsTrueOne π (op x.1) x).1 ((eqGtAbsTrueOne π (op x.1) x).2, l) := by
  rw [PredEqGt, Pred41, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(involutive_divNot_eq_gt (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, oneRcasesAbs, elimEqGtCondEqGt, field34, eqZeroOneRcases, eqGtAbsTrueOne]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (involutive_eq (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [field34, mulEqGt, Sum.elim_inr, involutive_eq _ _ g, hμ, FinLtMul]
    cases h : op o <;>
      simp [h, hμ, Fin.forall_fin_succ, fn245, sd, condCondOneFalse, fn61, oneDefImp, elimEqGtCondEqGt, eqGt13, oneInlFalse, oneInlTrueOneInr, eqCondInl, condOneCond, mul10, eqGtAbsTrueOne, oneDefLemmaInjective, defPredImp] <;>
      simp [absTrueInl] <;> tauto

lemma sum_eq_sum_divNot {M : Type} [AddCommMonoid M] (f : fn298 D arg74 → M) :
    ∑ k, f k = ∑ k : divNotOne D arg74, f k + (∑ g, f (oneInlFalse g) + ∑ g, f (oneInlTrueOneInr g)) := by
  rw [← elim_oneInl_divNot_abbrevDiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

lemma field_one_le_mul {K : ℕ} (hμ : ∀ o g, (μ o g).1 = defPredImp n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * field31 (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (field34 π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · have := hn (oneRcasesAbs (op o) (op (π k.1.1 o)) k) o
    simp only [field34, eqZeroOneRcases, Sum.elim_inl]; split_ifs <;> omega
  · simp only [field34, mulEqGt, Sum.elim_inr]
    generalize fn245 _ _ _ = g
    have a := field_defPred_mul_le (n := n) o g; have b := hr o g !op o; have := hn (oneInlFalse g) o; have := hn (oneInlTrueOneInr g) o
    fin_cases p <;> simp [mul10, hμ, defPredImp] at a b ⊢ <;> omega

lemma sum_field_one_le (hμ : ∀ o g, (μ o g).1 = defPredImp n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * field31 (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (field34 π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_sum_divNot, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (involutive_divNot_eq_gt (op o) fun k => op (π k o)).bijective.sum_comp fun k : divNotOne D arg74 => n k o]
    simp [field34, eqZeroOneRcases]; omega
  · simp only [field34, mulEqGt, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (involutive_eq (op o) p).bijective.sum_comp fun g =>
      mul10 (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := field_defPred_mul_le (n := n) o g; have b := hr o g !op o
    simp [mul10, hμ, defPredImp, Fin.sum_univ_five] at a b ⊢; omega

abbrev eq6 (q : divNotOne D arg74 ⊕ abbrevDivNotEq D arg74) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma sum_field_eqEq_pow (o : X) : ∑ q, (∑ p, ((field34 π cl n μ op q p o).eqEq14 : ℝ)) ^ 2 / eq6 q =
    (∑ k : divNotOne D arg74, (n k o : ℝ) ^ 2) / 640 + fn224 (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (involutive_divNot_eq_gt (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [Pred12.eqEq14, field34, eqZeroOneRcases]
  · rw [fn224, sum_div]; rfl

end
end CoreLib.Counting.NSAux.NSEqZeroOr
