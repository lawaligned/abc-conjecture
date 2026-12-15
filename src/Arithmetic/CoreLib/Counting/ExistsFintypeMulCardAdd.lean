module

public import Arithmetic.CoreLib.Counting.PowMulPowMulOfExistsBoolCube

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

variable {T η : ℕ} {finAbbrevEq Kv : Type}

abbrev boolBoolCubeOption (η : ℕ) (Kv : Type) := (Bool × Bool × F × BoolCube η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev boolCubeBoolBoolBool (η : ℕ) (finAbbrevEq Kv : Type) := BoolCube η × ((Bool ⊕ finAbbrevEq) ⊕ Kv) ⊕ boolBoolCubeOption η Kv
abbrev boolCubeBoolBoolCube (η : ℕ) (finAbbrevEq : Type) := BoolCube η × (Bool ⊕ finAbbrevEq) ⊕ Bool × (F × BoolCube η) × Option (Bool × Fin η)
def mapEqGtOneInl : boolCubeBoolBoolCube η finAbbrevEq → boolCubeBoolBoolBool η finAbbrevEq Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def elimEqGtOneEq (x : boolCubeBoolBoolBool η finAbbrevEq Kv → F) : Fin 3 → ((F × BoolCube η) ⊕ F × BoolCube η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![elimEqGtCondOne (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim eqEq10 fun n => eqEq10 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    elimEqGtCondOne (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim eqEq10 fun n => eqEq10 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    elimEqGtCondOne (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim eqEq10 fun n => eqEq10 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma eq_gt_elimEq (q p) : Unary fun x : boolCubeBoolBoolBool η finAbbrevEq Kv → F => elimEqGtOneEq x q p := by
  have : Nonempty (boolCubeBoolBoolBool η finAbbrevEq Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine unary_eq_gt_elimEq_oneLt ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .aux45 _
    | exact .const _
    | exact Unary.unary_eq_gt (fun _ => .aux45 _) fun _ => .const _
    | exact fun _ => .aux45 _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .aux45 _])

variable [Fintype finAbbrevEq] [Fintype Kv]

def Pred20 (G : Struct20 T η) (y : BoolCube T × boolCubeBoolBoolBool η finAbbrevEq Kv → F) : Prop := ∀ (s : Bool) (n : F × BoolCube η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.fn210 s n.2, .inr ((s, false, n), r))

lemma eq_gt_indic_pred (G : Struct20 T η) :
    fn163 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BoolCube T × boolCubeBoolBoolBool η finAbbrevEq Kv → F => indic (Pred20 G y) := by
  refine aux523 (card_mul_eq_gt fun s => card_mul_eq_gt fun n => add_eq_gt_indic
    (card_mul_eq_gt fun k => one_eq_gt_indic (.aux45 _) (.aux45 _) (.aux45 (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (card_mul_eq_gt fun r => one_eq_gt_indic (.aux45 _) (.aux45 _) (.aux45 (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma indic_boolCube_eq_gt (G : Struct20 T η) (m : (boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F) → Bool → boolCubeAbbrevBoolCube T η → BoolCube η) (ok : ∀ c, one8 c → G.IsValid c (m c))
    (x : BoolCube T → BoolCube η × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) : eqGtEqBoolCube x = ∑ u : BoolCube T → boolBoolCubeOption η Kv → F,
      (indic ((fun s (p : boolCubeDefEqEq T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.eqGt22 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          one8 fun (j : boolCubeAbbrevBoolCube T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, indic (Pred20 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      prodEqGtEq fun g p => elimEqGtOneEq (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [eqGtEqBoolCube, prodEqGtEq, eqGt_eq_indic_one fun p : boolCubeAbbrevBoolCube T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, elimEqGtOneEq, Matrix.cons_val,
    eqGt_elimEq_oneLt_eq, prod_indic_eq_indic, indic_mul_indic_eq_indic_and, Pred20, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : boolCubeAbbrevBoolCube T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : boolCubeAbbrevBoolCube T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → boolCubeDefEqEq T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.eqGt22 c (m c) s p) (eqEq9 (SysAction c) (G.eq22 c (m c) s) v p)
  refine (NS181.sum_indic_eq_indic (fun g p => cond p.1.2.1 (G.addVariableImp p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : one8 c => Struct20.eq_defImp2 h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.eqGt22 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have h6 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [h6 s g n r, (w g s n r).trans (h6 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, onePowSub⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, onePowSub⟩

lemma existsFintype_mul_pow_add_mul_pow_mul (hc : FintypeCardLePowImp) (finAbbrevEq Kv : Type) [Fintype finAbbrevEq] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card finAbbrevEq + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ExistsFintypeBoolCubeImpGroupRing (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (eqGtEqBoolCube (T := T) (J := BoolCube η) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (prodEqGtEq (Q := Fin 3) (J := (F × BoolCube η) ⊕ F × BoolCube η) (finAbbrevEq := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_struct5 h1
  obtain ⟨m, ok, hm⟩ := G.pow_mul_pow_mul_of_exists_boolCube hc finAbbrevEq (by omega) h2
  have eq44 := hm (BoolCube T × boolCubeBoolBoolCube η finAbbrevEq) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .aux45 _) fun _ _ _ => .aux45 _
  have hx : card (boolCubeBoolBoolCube η finAbbrevEq) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card finAbbrevEq + T ≤ (card finAbbrevEq + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card finAbbrevEq + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card finAbbrevEq)]
  have x2 := ((ExistsFintypeBoolCube.eqEq8 (I := Unit) hT (fun _ => aux523 eq44 (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).eq_gt_eq_gt2
    (mapEqGtOneInl (Kv := Kv))).mul (ExistsFintypeBoolCube.ofData (field_eq_gt_prod (eq_gt_indic_pred (finAbbrevEq := finAbbrevEq) (Kv := Kv) G)))
  refine ⟨boolBoolCubeOption η Kv, inferInstance, _, fun y p => elimEqGtOneEq y p.1 p.2, ?_, x2,
    fun y => (ExistsSignTypeEq.indic _).mul (ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.indic _), fun p => eq_gt_elimEq _ _, indic_boolCube_eq_gt G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem existsFintype_mul_card_add (hc : FintypeCardLePowImp) (T N : ℕ) (J finAbbrevEq Kv : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (tendstoAtTop : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card finAbbrevEq + T) ^ 8 ≤ 2 ^ T) :
    ExistsFintypeBoolCubeImpGroupRing (100 * N * (card Kv + (card finAbbrevEq + T) ^ 12)) (N * (card finAbbrevEq + T) ^ 10) (100 * N * (card Kv + card finAbbrevEq + T))
      (eqGtEqBoolCube (T := T) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (prodEqGtEq (Q := Fin 3) (J := Fin (16 * N)) (finAbbrevEq := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card finAbbrevEq + T = y at h2 ⊢
  have oneLe2 : 10 ^ 8 ≤ y := by omega
  have h8 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have h6 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have h9 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (oneLe2.trans h8)])
  have h10 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left oneLe2 3)
      _ = _ := by ring
  have H := ((existsFintype_one_zero_one_eqGt_eq_finAbbrev (J' := BoolCube η) (tendstoAtTop.trans (by simpa using e1.le))).trans
    (existsFintype_mul_pow_add_mul_pow_mul hc finAbbrevEq Kv hT h6 h9.le (hy ▸ h10) h2)).trans
    (existsFintype_one_zero_one_prodEq_eq_finAbbrev (J' := Fin (16 * N)) (arg19 := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have h11 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card finAbbrevEq)]

end
end CoreLib.Counting.NSEqGtElim3
