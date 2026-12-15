module

public import Arithmetic.CoreLib.Counting.ImpValidAnd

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
attribute [local instance] Val.fn283
variable {𝓦 : FintypeZeroPredImpGroupRing} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma elimEq_row_le (row s) : elimEqGtEqCond row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [elimEqGtEqCond]

def OneLtAnd (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < elimEqGtEqCond row (st t.1)
def addMulDef {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def indicMulProd (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → GroupRing) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : GroupRing :=
  indic ok * ∏ j : Fin z, if j < c then ψ (st j) (addMulDef cl j x) else 1
def eqZeroOr (A : rowBoolImp 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : GroupRing :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (elimEq_row_le ..)))))
  else 1
def EqZeroOr (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def FinLtMul {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (condOneCond row s true) (.inr (false, p)) = w (condOneCond row s false) (.inl (cl (condOneCond row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma o097893_oneLt_row_eq : o097893 (OneLtAnd row c st) = ∑ j : Fin z, if j < c then elimEqGtEqCond row (st j) else 0 := by
  rw [o097893_eq_sum_o097893_eq_gt]
  refine sum_congr rfl fun j _ => ?_
  have := elimEq_row_le row (st j)
  split_ifs with h
  · simp [OneLtAnd, h, o097893_eq, Fin.card_filter_val_lt, this]
  · simp [OneLtAnd, h]
lemma sum_fin_lt_zero_eq_mul (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma o097893_oneLt_row_le (hc : c ≤ z) : o097893 (OneLtAnd row c st) ≤ 8 * c := by
  rw [o097893_oneLt_row_eq, ← sum_fin_lt_zero_eq_mul hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [elimEq_row_le .., le_rfl]
lemma le_and_o097893_oneLt (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ o097893 (OneLtAnd true c st) + J = 8 * c ∧
    o097893 (OneLtAnd false c st) = 3 * c + 5 * J + 5 * o097893 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨o097893 fun j : Fin z => j < c ∧ st j = .inl true,
    (o097893_le_o097893 fun _ h => h.1).trans (by simp [o097893_eq, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [o097893_oneLt_row_eq]
    simp only [o097893_eq_sum_one, ← sum_fin_lt_zero_eq_mul hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [elimEqGtEqCond, h]

variable (row c st) in
abbrev Struct10 := Σ j : {j : Fin z // j < c}, Fin (elimEqGtEqCond row (st j))
def eq22 (t : Struct10 row c st) : Fin z := .ofNat z (fn262 (OneLtAnd row c st) (t.1, t.2.castLE (elimEq_row_le ..)))
lemma eq583 (hc : 8 * c ≤ z) (t : Struct10 row c st) :
    eq22 t = fn262 (OneLtAnd row c st) (t.1, t.2.castLE (elimEq_row_le ..)) ∧ eq22 t < o097893 (OneLtAnd row c st) := by
  have h1 : _ < o097893 _ := lt_abs (S := OneLtAnd row c st) (j := (t.1, t.2.castLE (elimEq_row_le ..))) ⟨t.1.2, t.2.2⟩
  have h2 := o097893_oneLt_row_le (row := row) (c := c) (st := st) (by omega)
  simp only [eq22, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma aux518 (hc : 8 * c ≤ z) : (eq22 : Struct10 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := aux54 (S := OneLtAnd row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((eq583 hc _).1.symm.trans ((congrArg _ H).trans (eq583 hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma exists_struct_row_eq (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : Struct10 row c st, eq22 t = p) ↔ p < o097893 (OneLtAnd row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (eq583 hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := and_eq4 h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((eq583 hc _).1.trans b)⟩⟩

def eq34 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : Struct10 row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend eq22 θ 0 u.2)
      (if u.2 < c * 4 then x (condOneCond row (v = 2) false) (cl (condOneCond row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma struct_row_imp_injective (hc : 8 * c ≤ z) : (eq34 cl x : (Struct10 row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [eq34, (aux518 hc).extend_apply] using congrFun₂ H 0 (true, eq22 t)
lemma eq_zero114 (hc : 8 * c ≤ z) (θ : Struct10 row c st → 𝓦.W) (v u) (h : ¬ EqZeroOr c (o097893 (OneLtAnd row c st)) v u) :
    eq34 cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (exists_struct_row_eq hc p).1 h'⟩]
lemma finLt_row_o097893_oneLt (θ : Struct10 row c st → 𝓦.W) :
    FinLtMul row c (o097893 (OneLtAnd row c st)) cl fun v => Sum.elim (x v) (eq34 cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma eq_of_exists_struct2 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (eq_gt_aux_sumMul : ∀ v u, ¬ EqZeroOr c (o097893 (OneLtAnd row c st)) v u → y v u = 0)
    (h6 : FinLtMul row c (o097893 (OneLtAnd row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : Struct10 row c st → 𝓦.W, eq34 cl x θ = y := by
  refine ⟨fun t => y 0 (true, eq22 t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [eq34]
  by_cases fn94 : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right fn94, eq_gt_aux_sumMul _ _ fun h => fn94 h.1]
  rw [ite_eq_left fn94]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases fn94 with rfl | rfl
      exacts [(h6.1 false p hp).symm, (h6.1 true p hp).symm]
    · exact (eq_gt_aux_sumMul _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : Struct10 row c st, eq22 t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (aux518 hc).extend_apply]
      rcases fn94 with rfl | rfl
      exacts [rfl, h6.2 _ (eq583 hc t).2]
    · rw [eq_gt_aux_sumMul v (true, p) fun h => hp ((exists_struct_row_eq hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : rowBoolImp 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → GroupRing}
lemma prod_eqZero_row_eq (hc : 8 * c ≤ z) (θ : Struct10 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, eqZeroOr A row c cl v j (st j) (fun i => fn262 (OneLtAnd row c st) (j, i)) (Sum.elim (x v) (eq34 cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => addMulDef cl j x (condOneCond row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (aux518 hc).extend_apply θ 0 ⟨j, i⟩
  simp only [eqZeroOr, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def elimEqGt18 (A : rowBoolImp 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → GroupRing :=
  j.elim (fun _ => indic ok) fun j => eqZeroOr A row c cl v j (st j) fun i => fn262 (OneLtAnd row c st) (j, i)

lemma prod_indic_not_eqZero (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condOneCond row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : indicMulProd ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, indic (∀ u, ¬ EqZeroOr c (o097893 (OneLtAnd row c st)) v u → y v u = 0) *
        ∏ j, elimEqGt18 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      indic (FinLtMul row c (o097893 (OneLtAnd row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h6 : ok
  swap; · simp [indicMulProd, elimEqGt18, h6, Fintype.prod_option]
  have impEqNoneSum : ∀ f : Fin z → GroupRing, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [indicMulProd, indic_eq_one h6, one_mul, impEqNoneSum, h, ← prod_eq_gt_eq]
  refine Fintype.sum_of_injective (eq34 cl x) (struct_row_imp_injective hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra h8
    exact hy (eq_of_exists_struct2 hc (fun v => aux517 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul h8) v (mem_univ v)))) (aux517 (right_ne_zero_of_mul h8)))
  · simp only [indic_eq_one (finLt_row_o097893_oneLt θ), indic_eq_one (eq_zero114 hc θ _), one_mul, mul_one, Fintype.prod_option, elimEqGt18,
      Option.elim, indic_eq_one h6, ← prod_eqZero_row_eq hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← impEqNoneSum fun j => ∏ v, eqZeroOr A row c cl v j (st j)
      (fun i => fn262 (OneLtAnd row c st) (j, i)) (Sum.elim (x v) (eq34 cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [eqZeroOr, hj]

lemma predAnd_eq_bool_fin (hA : ∀ s side, 𝓦.Pred7 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condOneCond row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    PredAndSumO097893Add (U := Bool × Fin z) (52 * c + 4) (indicMulProd ψ c cl st ok) (FinLtMul row c (o097893 (OneLtAnd row c st)) cl)
      (EqZeroOr c (o097893 (OneLtAnd row c st))) (elimEqGt18 A row c cl st ok) := by
  have hS := o097893_oneLt_row_le (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => prod_indic_not_eqZero h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.fn274 (indic _) (by rw [indic_eq_one_prj]; split_ifs <;> simp)
    · unfold elimEqGt18 eqZeroOr; dsimp only [Option.elim]; split_ifs; exacts [FintypeZeroPredImpGroupRing.comp (hA ..) _, 𝓦.fn274 _ (.inr rfl)]
  · refine (o097893_le_o097893 fun _ h => h.2).trans ?_
    generalize o097893 (OneLtAnd row c st) = r at *
    rw [o097893_eq_sum_o097893_eq_gt]; simp [o097893_eq, Fin.card_filter_val_lt]; omega
  · rw [o097893_eq_sum_one, Fintype.sum_option, ← o097893_eq_sum_one]
    refine add_le_add (by split_ifs <;> simp) ((o097893_le_o097893 (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [o097893_eq, Fin.card_filter_val_lt]))

lemma prod_fin_mul_eq (κ : Fin z → bool2) : ∏ j : Fin z, mul8 (fun s => ψ s (addMulDef cl j x)) (j < c) (κ j) =
    indicMulProd ψ c cl (fun j => eqEq10 (κ j)) (∀ j : Fin z, ImpValidAnd (j < c) (κ j)) x := by
  simp only [mul8, indicMulProd, prod_mul_distrib, prod_indic_eq_indic]

end
end CoreLib.Counting.NSAux.NSEqZeroOr
