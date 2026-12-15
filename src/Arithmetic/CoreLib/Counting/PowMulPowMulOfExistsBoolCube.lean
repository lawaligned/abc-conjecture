module

public import Arithmetic.CoreLib.Counting.BoolCubeAbbrevBoolCube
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

variable {T η : ℕ} {ι finAbbrevEq Kv : Type}

lemma card_boolCube_eq_pow_mul_pow : card (boolCubeAbbrevBoolCube T η) = 2 ^ T * 2 ^ η := by simp
lemma card_boolCube_eq_mul : card (boolCubeDefEqEq T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace Struct20
variable (G : Struct20 T η) {m : (ι → F) → boolCubeAbbrevBoolCube T η → BoolCube η}
lemma unary_eq_gt_one (hm : ∀ i t, Unary (m · i t)) (s i t) : Unary fun x => G.one10 s (m x) i t :=
  (hm i t).map (· + G.eq7 s i.1 t)
lemma unary_eq_gt_mid [Nonempty ι] (hm : ∀ i t, Unary (m · i t)) (i t) : Unary fun x => G.mid (m x) i t := by
  simp only [mid_eq_false_one]
  exact Unary.unary_eq_gt (fun _ => hm i _) fun _ => .const _

def one_one2 (col : (boolCubeAbbrevBoolCube T η → BoolCube T) → boolCubeAbbrevBoolCube T η → BoolCube η) (s : Bool) : boolCubeAbbrevBoolCube T η → BoolCube η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma pow_mul_pow_mul_of_exists_boolCube (hc : FintypeCardLePowImp) (finAbbrevEq : Type) [Fintype finAbbrevEq] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F) → Bool → boolCubeAbbrevBoolCube T η → BoolCube η, (∀ c, one8 c → G.IsValid c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → boolCubeAbbrevBoolCube T η → Bool ⊕ finAbbrevEq → F) (o : (ι → F) → Bool → boolCubeDefEqEq T η → Option (Bool × Fin η) → F),
      (∀ j t, Unary (c · j t)) → (∀ s p t, Unary (o · s p t)) →
      fn163 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card finAbbrevEq + T) ^ 5) fun x => indic (o x = G.eqGt22 (c x) (m (c x)) ∧ one8 (c x)) := by
  have tendstoAtTop : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := struct_col hc (boolCubeAbbrevBoolCube T η) finAbbrevEq (Fin T) (σ := 2 * T) (η := η) (card_boolCube_eq_pow_mul_pow.trans_le tendstoAtTop) (by omega)
  have ok : ∀ c, one8 c → G.IsValid c (G.one_one2 (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (struct_mid_one_false n0)]
  refine ⟨fun c => G.one_one2 (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × boolCubeAbbrevBoolCube T η × Fin η
  have lb : ∀ b j t, Unary fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .aux45 _
  have h6 : ∀ j t, Unary fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).eq_gt_eq_gt2 Sum.inl
  let m : (ι ⊕ B → F) → Bool → boolCubeAbbrevBoolCube T η → BoolCube η := fun x s j t => x (.inr (some s, j, t))
  have boolCubeImpField : ∀ s j t, Unary fun x => G.fn245 (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.unary_eq_gt_mid (lb _) j t]
  have lp : ∀ (s : Bool) (j : boolCubeAbbrevBoolCube T η) t, Unary fun x => cond s (G.one10 false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.unary_eq_gt_one (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic
    (card_mul_eq_gt fun s : Bool => h1 _ _ (fun x => G.fn245 (m x) s) (fun x => m x s) h6 (boolCubeImpField s) (lb (some s)))
    (mul_pow_eq_gt_indic_impExists (b := 10 * (card finAbbrevEq + T)) (fn225 := fun x => G.one10 true (m x true)) h6 (G.unary_eq_gt_one (lb _) _)
      (lb none) (card_boolCube_eq_pow_mul_pow.le.trans (by omega)) hM (by simp; omega)))
    (card_mul_eq_gt fun s : Bool => mul_pow_eq_gt_indic_eqGt (b := 10 * (card finAbbrevEq + T)) (ν := fun x => G.eq22 (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => condOneLemma (cond s (G.one10 false (m x false) i) i.2) fun t => x (.inr (none, i, t))) elimOneElim
      (fun j => h6 j (.inl true)) (fun j => unary_eq_gt_elimOne (boolCubeImpField s j) (h6 j _) (G.unary_eq_gt_one (lb _) s j))
      (fun j => unary_eq_gt_condOne (lp s j) (lb none j)) (fun p t => (lo s p t).eq_gt_eq_gt2 Sum.inl)
      ((congrArg₂ (· + ·) card_boolCube_eq_pow_mul_pow card_boolCube_eq_mul).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.one10 true (G.one_one2 (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.one_one2 (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, impExists_iff_eq_lead]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, h8⟩
      have e : m (Sum.elim x b) = G.one_one2 (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 h8
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [eqGt22, ← e2] using (eqGt_iff_eq_eqEq injective_elimOne_eq ((ok _ h).aux518 s)).1 (h8 s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (eqGt_iff_eq_eqEq injective_elimOne_eq ((ok _ h).aux518 s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (boolCubeAbbrevBoolCube T η), card_boolCube_eq_pow_mul_pow, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card finAbbrevEq + T + 2 * T + 1) ^ 5 ≤ (4 * (card finAbbrevEq + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card finAbbrevEq + T) ^ 3 ≤ (card finAbbrevEq + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card finAbbrevEq + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card finAbbrevEq + T) ^ 5 = y, (card finAbbrevEq + T) ^ 3 = z, (card finAbbrevEq + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end Struct20

end
end CoreLib.Counting.NSEqGtElim3
