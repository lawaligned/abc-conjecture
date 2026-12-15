module

public import Arithmetic.CoreLib.Counting.EqGtMap

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSDef4

def elimSomeEq : Bool ⊕ Unit → Tri := Sum.elim some fun _ => none
def ExistsEqOneIffEq (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def eqEq10 (act : Prop) (g : Tri → GroupRing) (b : Bool ⊕ Unit → F) : GroupRing :=
  indic ((act → ExistsEqOneIffEq b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (elimSomeEq t) else 1

lemma eqEq_eq_zero6 (act : Prop) (g : Tri → GroupRing) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : eqEq10 act g b = 0 := by
  rw [eqEq10, indic_eq_zero, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma indic_inl_eq_indic (act : Prop) (g : Tri → GroupRing) (s : Tri) : (if act then g s else indic (s = none)) =
    ∑ b : Bool ⊕ Unit → F, indic (∀ c, b (.inl c) = indic (s = some c)) * eqEq10 act g b := by
  have two : ∀ Φ : (Unit → F) → GroupRing, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_eq_eq]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_indic_eq_mul_eq2]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [eqEq10, ExistsEqOneIffEq, ha, elimSomeEq, Fintype.prod_sum_type, indic_eq_one_prj]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : FintypeZeroPredImpGroupRing}

abbrev UniformBounds (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def oneLtAnd (β ld r : ℕ) (b : UniformBounds z H → F) (i : UniformBounds z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then elimAddOne (card H) β ld (elimSomeEq i.2) else 0
def mulLe (r : ℕ) (b : UniformBounds z H → F) : ℕ := o097893 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma o097893_fin_eq_gt (T : Type) [Fintype T] : o097893 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : o097893 (fun i : Fin z => i < r) ≤ r := by simp [o097893_eq, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [o097893_eq_sum_one, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma le_mul_mul (b : UniformBounds z H → F) : mulLe r b ≤ r * card H * 2 :=
  (o097893_le_o097893 fun _ h => h.1).trans ((o097893_fin_eq_gt Bool).trans_eq (by simp))

lemma le_mul_mul_add (b : UniformBounds z H → F) :
    ∑ i, oneLtAnd β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * mulLe r b := by
  have e : ∑ i, oneLtAnd β ld r b i = ∑ p : (Fin z × H) × Bool, oneLtAnd β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, oneLtAnd β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((o097893_fin_eq_gt (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [o097893_eq_sum_one, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [oneLtAnd]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [mulLe, o097893_eq_sum_one, mul_sum]
    exact sum_congr rfl fun p _ => by simp [oneLtAnd, elimSomeEq, elimAddOne]

lemma sum_oneLt_le_card (b : UniformBounds z H → F) : ∑ i, oneLtAnd β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (le_mul_mul_add b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_mul_mul b)) _).trans_eq (by ring))

def fn49 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma condOne_eq (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, condOneDef fl (fn49 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [condOneDef, fn49]⟩]

def sumImpFinCardImp (fl : G → Equiv.Perm H) (A : triImpBool 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : Tri) : GroupRing :=
  ∑ θ : H × G → Fin (elimAddOne (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (fn49 fl v q.1) q.2)

def fn136 (r : ℕ) (b : UniformBounds z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBounds z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ ExistsEqOneIffEq fun t => b (j, t)

lemma o097893_le_one_add (b : UniformBounds z H → F) : o097893 (fn136 r b) ≤ 1 + r * card H := by
  rw [o097893_eq_sum_one, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← o097893_eq_sum_one fun j => fn136 r b (some j)]
  refine (le22 (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using o097893_fin_eq_gt (z := z) (H := H) (r := r) Unit

lemma not_iff_fin_one (b : UniformBounds z H → F) : (∀ i, ¬ fn136 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → ExistsEqOneIffEq fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, fn136, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def elimEqGtEqGtEq (fl : G → Equiv.Perm H) (A : H → triImpBool 𝓦.W H G β ld) (memOneZeroOneUpperEnd : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : UniformBounds z H → F) (v : H) (c : UniformBounds z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → GroupRing :=
  c.elim (fun i => eqGtMap (fn49 fl) (fun v w => A i.1.2 (elimSomeEq i.2) v fun l => w (l.map (memOneZeroOneUpperEnd v i.1) id))
    (i.1.1 < r ∧ b i = 1) (offPart (oneLtAnd β ld r b) i) v) fun i _ => indic (¬ fn136 r b i)

lemma predAnd_card_mul_card_mul_card_mul [Nonempty H] (fl : G → Equiv.Perm H) (A : H → triImpBool 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.Pred7 _ (A q s v))
    (memOneZeroOneUpperEnd : H → Fin z × H → Bool × Fin β → Λ) (b : UniformBounds z H → F) (hz : ∑ i, oneLtAnd β ld r b i ≤ z) :
    PredAndSum (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (condOneDef fl)
      (fun _ => ∑ i, oneLtAnd β ld r b i)
      (fun x => ∏ j : Fin z × H, eqEq10 (j.1 < r) (sumImpFinCardImp fl (A j.2) fun v t => x v (memOneZeroOneUpperEnd v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, condOneDef fl s.1 c = v) ∧ s.2 < ∑ i, oneLtAnd β ld r b i)
      (elimEqGtEqGtEq fl A memOneZeroOneUpperEnd r b) := by
  obtain ⟨h1, h2, h3⟩ := PredAndSum.guard (predAnd_card_mul_card (Λ := Λ) (fn49 fl) (condOne_eq fl) (fun i : UniformBounds z H => i.1.1 < r ∧ b i = 1)
    (fun i => elimAddOne (card H) β ld (elimSomeEq i.2)) (fun i v w => A i.1.2 (elimSomeEq i.2) v fun l => w (l.map (memOneZeroOneUpperEnd v i.1) id))
    (fun i v => FintypeZeroPredImpGroupRing.comp (hA ..) _) (wd := oneLtAnd β ld r b) (fun i => by rw [oneLtAnd]; congr) rfl hz) (fn136 r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have h6 : o097893 (fun i : UniformBounds z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (o097893_le_o097893 fun _ h => h.1).trans ((o097893_fin_eq_gt _).trans_eq (by simp))
    have x2 := Nat.mul_le_mul_left (card H * card G) (sum_oneLt_le_card (β := β) (ld := ld) (r := r) b)
    have x3 := o097893_le_one_add (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (memOneZeroOneUpperEnd v j) id l)) = Sum.elim (fun t => x v (memOneZeroOneUpperEnd v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [eqEq10, prod_mul_distrib, prod_indic_eq_indic, not_iff_fin_one, e, sumImpFinCardImp, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end NSDef4

end
end CoreLib.Counting.NSAux
