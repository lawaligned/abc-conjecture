module

public import Arithmetic.CoreLib.Counting.FintypeCardLePowImp
public import Arithmetic.CoreLib.Counting.ExistsFintypeOneZeroOneProdEqEqFinAbbrev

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

variable {finAbbrevEq Kv : Type} {η : ℕ}

abbrev abbrev2 (η : ℕ) := BoolCube η × BoolCube η
abbrev fn290 (η : ℕ) := BoolCube η × F × BoolCube η
lemma card_abbrev_eq_pow : card (abbrev2 η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_eq_mul_pow : card (fn290 η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def eq22 (c : abbrev2 η → Bool ⊕ finAbbrevEq → F) (m : abbrev2 η → BoolCube η) (i : abbrev2 η) : fn290 η := (i.1, inlFalseDef c i, m i)
def eqGt22 (c : abbrev2 η → Bool ⊕ finAbbrevEq → F) (m : abbrev2 η → BoolCube η) : fn290 η → Option (Bool × Fin η) → F :=
  eqEq9 (SysAction c) (eq22 c m) fun i => elimOneDef (condOneLemma i.2 (lead c Prod.fst i))

lemma aux518 {c : abbrev2 η → Bool ⊕ finAbbrevEq → F} {m : abbrev2 η → BoolCube η} (h : Struct22 c Prod.fst m) (i j : abbrev2 η) (a : SysAction c i)
    (b : SysAction c j) (e : eq22 c m i = eq22 c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma eq_defImp_of_eqGt_none {V : Type} [Zero V] {c : abbrev2 η → Bool ⊕ finAbbrevEq → F} {m : abbrev2 η → BoolCube η} (h : one8 c)
    (hm : ∀ i, SysAction c i → m (defImp c i) = m i) (hn : Struct22 c Prod.fst m) (v : abbrev2 η → V) (u : fn290 η → V) :
    ((∀ s, eqGt22 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : BoolCube η, ImpExistsAnd (fun n : BoolCube η ⊕ F × BoolCube η =>
          Sum.elim (fun _ => 0) (fun n => eqGt22 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => eqGt22 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : BoolCube η, ImpExistsAnd (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => eqGt22 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => eqGt22 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = eqEq9 (SysAction c) (eq22 c m) v ∧ ∀ i, SysAction c i → v i = v (defImp c i) := by
  have fl : ∀ s, eqGt22 c m s none = 1 ↔ ∃ i, SysAction c i ∧ eq22 c m i = s := eqEq_eq_one_iff (r := none) fun _ => rfl
  have defSumLogStruct : ∀ i, SysAction c i → eqGt22 c m (eq22 c m i) = elimOneDef (condOneLemma i.2 (lead c Prod.fst i)) := fun i a =>
    eqEq_eq12 (aux518 hn) a
  rw [inlFalse_eq_defImp_inlFalse h m Prod.fst Prod.fst, eq_of_impExists_eq (ac := SysAction c) Prod.fst Prod.snd fun i => (inlFalseDef c i, m i),
    eq_zero_of_eq_eqEq (aux518 hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (sysAction_defImp h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (sysAction_defImp h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [eq22, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (defSumLogStruct i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [eq22, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (defSumLogStruct i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype finAbbrevEq] [Fintype Kv]

lemma mul_pow_mul_pow_of_exists_col (hc : FintypeCardLePowImp) (finAbbrevEq : Type) [Fintype finAbbrevEq] (η : ℕ) : ∃ col : (abbrev2 η → Bool ⊕ finAbbrevEq → F) → abbrev2 η → BoolCube η,
    (∀ c, one8 c → (∀ i, SysAction c i → col c (defImp c i) = col c i) ∧ Struct22 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → abbrev2 η → Bool ⊕ finAbbrevEq → F) (o : (ι → F) → fn290 η → Option (Bool × Fin η) → F),
      (∀ j t, Unary (c · j t)) → (∀ s t, Unary (o · s t)) →
      fn163 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card finAbbrevEq + η + 1) ^ 5) fun x => indic (o x = eqGt22 (c x) (col (c x)) ∧ one8 (c x)) := by
  have tendstoAtTop : card (abbrev2 η) = 2 ^ (2 * η) := card_abbrev_eq_pow
  obtain ⟨col, h1, h2⟩ := struct_col hc (abbrev2 η) finAbbrevEq (Fin η) (σ := 2 * η) (η := η) tendstoAtTop.le (by omega)
  have h3 := fun c (h : one8 c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, Unary fun x : ι ⊕ Bool × abbrev2 η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .aux45 _
  have h6 : ∀ j t, Unary fun x : ι ⊕ Bool × abbrev2 η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).eq_gt_eq_gt2 Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic (h1 _ _ (fun _ => Prod.fst) _ h6 (fun _ _ => .const _) (lb false))
    (mul_pow_eq_gt_indic_impExists (M := 3 * 2 ^ (2 * η)) (b := 9 * (card finAbbrevEq + η + 1)) (fn225 := fun _ => Prod.fst) h6 (fun _ _ => .const _)
      (lb true) (card_abbrev_eq_pow.le.trans (by omega)) hM (by simp; omega)))
    (mul_pow_eq_gt_indic_eqGt (M := 3 * 2 ^ (2 * η)) (b := 9 * (card finAbbrevEq + η + 1))
      (ν := fun x => eq22 (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => condOneLemma i.2 fun t => x (.inr (true, i, t))) elimOneElim (fun j => h6 j (.inl true))
      (fun j => unary_eq_gt_elimOne (fun _ => .const _) (h6 j _) (lb false j)) (fun j => unary_eq_gt_condOne (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).eq_gt_eq_gt2 Sum.inl) ((congrArg₂ (· + ·) card_abbrev_eq_pow card_eq_mul_pow).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, impExists_iff_eq_lead]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, h8⟩
      rw [e1, eqGt_iff_eq_eqEq injective_elimOne_eq (aux518 (h3 _ h))] at h8
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [eqGt22, ← e2] using h8
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (eqGt_iff_eq_eqEq injective_elimOne_eq (aux518 (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (abbrev2 η), tendstoAtTop, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card finAbbrevEq + η + 2 * η + 1) ^ 5 ≤ (3 * (card finAbbrevEq + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card finAbbrevEq + η + 1) ^ 3 ≤ (card finAbbrevEq + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card finAbbrevEq + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card finAbbrevEq + η + 1) ^ 5 = y, (card finAbbrevEq + η + 1) ^ 3 = z, (card finAbbrevEq + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev finDefFin (η : ℕ) (Kv : Type) := fn290 η × (Option (Bool × Fin η) ⊕ Kv)

def one5 (x : abbrev2 η × ((Bool ⊕ finAbbrevEq) ⊕ Kv) ⊕ finDefFin η Kv → F) (p : Bool × BoolCube η) :
    (BoolCube η ⊕ F × BoolCube η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (elimEqGtCondOne (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (elimEqGtCondOne (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma eq_gt_one_of_unary_abbrev (p n) : Unary fun x : abbrev2 η × ((Bool ⊕ finAbbrevEq) ⊕ Kv) ⊕ finDefFin η Kv → F => one5 x p n := by
  have : Nonempty (abbrev2 η × ((Bool ⊕ finAbbrevEq) ⊕ Kv) ⊕ finDefFin η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine unary_eq_gt_elimEq_oneLt ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .aux45 _ | exact .const _

lemma aux437 (hc : FintypeCardLePowImp) (finAbbrevEq Kv : Type) [Fintype finAbbrevEq] [Fintype Kv] (η : ℕ) :
    ∃ L : (abbrev2 η × ((Bool ⊕ finAbbrevEq) ⊕ Kv) ⊕ finDefFin η Kv → F) → GroupRing,
      fn163 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card finAbbrevEq + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, ExistsSignTypeEq (L x)) ∧
      ∀ x, eqGt12 x = ∑ a, L (Sum.elim x a) * ∏ p, eqGt12 (one5 (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := mul_pow_mul_pow_of_exists_col hc finAbbrevEq η
  refine ⟨_, aux523 (add_eq_gt_indic (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .aux45 _) fun _ _ => .aux45 _) (card_mul_eq_gt fun s : fn290 η => card_mul_eq_gt fun k : Kv => one_eq_gt_indic
      (.aux45 (.inr (s, .inl none))) (.aux45 (.inr (s, .inr k))) (.aux45 (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_eq_mul_pow, mul_one]), fun x => ExistsSignTypeEq.indic _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, one5, Bool.cond_true, Bool.cond_false, eqGt_elimEq_oneLt_eq, prod_indic_eq_indic,
    indic_mul_indic_eq_indic_and, eqGt_eq_indic_one x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : abbrev2 η → Kv → F := fun i k => x (i, .inr k)
  refine (NS181.sum_indic_eq_indic (fun p => p.2.elim (eqGt22 c (col c) p.1) (eqEq9 (SysAction c) (eq22 c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : one8 c => eq_defImp_of_eqGt_none h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem existsFintype_pow_mul_card_mul_pow_mul (hc : FintypeCardLePowImp) (T η : ℕ) (Q J finAbbrevEq Kv : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv]
    (tendstoAtTop : card J ≤ 2 ^ (2 * η)) :
    ExistsFintypeBoolCubeImpGroupRing (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card finAbbrevEq + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card finAbbrevEq + η + 1)) (prodEqGtEq (T := T) (Q := Q) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (prodEqGtEq (Q := Q × Bool × BoolCube η) (J := Fin 3 × BoolCube η) (finAbbrevEq := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, ExistsFintypeBoolCube.loc2 eq_gt_one2,
      fun x => ExistsSignTypeEq.aux5 fun _ => ExistsSignTypeEq.one_one, fun p => isEmptyElim p.1.1, fun x => by simp [prodEqGtEq]⟩
  obtain ⟨L, l1, field51, addOneMulAddField⟩ := aux437 hc finAbbrevEq Kv η
  have H := ((existsFintype_one_zero_one_prodEq_eq_finAbbrev (T := T) (Q := Q) (Kv := Kv) (tendstoAtTop.trans card_abbrev_eq_pow.ge) (le_refl (card finAbbrevEq))).trans
    (eq_gt_prod_eq one5 l1 field51 eq_gt_one_of_unary_abbrev addOneMulAddField)).trans
    (existsFintype_one_zero_one_prodEq_eq_finAbbrev (Q := Q × Bool × BoolCube η) (J' := Fin 3 × BoolCube η) (arg19 := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card finAbbrevEq + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card finAbbrevEq + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_eq_mul_pow]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card finAbbrevEq = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end CoreLib.Counting.NSEqGtElim3
