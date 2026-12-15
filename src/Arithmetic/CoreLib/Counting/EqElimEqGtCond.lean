module

public import Arithmetic.CoreLib.Counting.ExistsElimEqExistsAnd
public import Arithmetic.CoreLib.Counting.ExistsImpGroupRing
public import Arithmetic.CoreLib.Counting.CardMulCard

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
variable {𝓛 : Struct67} {fn286 optionBoolOption arg46 ι κ : Type}

def elimZeroEq4 (z : Option 𝓛.bool) : Option 𝓛.finAbbrevEq → F := z.elim 0 fun n k => k.elim 1 (𝓛.eqEq10 n)
def elimZeroEqGtElim (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (invFunEncodeLemma_prj 𝓛.b c)

lemma injective_eqEq_eq : (𝓛.eqEq10).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma elimZero_eq_injective : (elimZeroEq4 (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (injective_eqEq_eq (funext fun k => congrFun h (some k)))

def eqElimEqGtCond (ν : fn286 ≃ Within 𝓛) : Option fn286 ↪ (Bool ⊕ 𝓛.finAbbrevEq → F) where
  toFun o k := k.elim (fun b => cond b (elimZeroEq4 (o.map fun o => inPolar (ν o)) none) (indicExistsBoolCube ν o))
    fun k => elimZeroEq4 (o.map fun o => inPolar (ν o)) (some k)
  inj' o o' h := Option.map_injective (inPolar_eq_injective.comp ν.injective) (elimZero_eq_injective (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma eqElim_none_eq_zero (ν : fn286 ≃ Within 𝓛) : eqElimEqGtCond ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [indic_eq_zero (by simp), rfl, rfl]

lemma none_eq_zero_and [Fintype optionBoolOption] [Fintype arg46] (h : card optionBoolOption ≤ 2 ^ card arg46) :
    ∃ o1 : Option optionBoolOption ↪ (Option arg46 → F), o1 none = 0 ∧ ∀ t, o1 (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (optionBoolOption ↪ (arg46 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def elimBindGetLeft?ElimBind {α1 : Type} (f3 : Option fn286 → α1 → F) (o1 : Option optionBoolOption → arg46 → F) (z : Option (fn286 ⊕ optionBoolOption × Bool)) :
    α1 ⊕ arg46 ⊕ Unit → F :=
  Sum.elim (f3 (z.bind Sum.getLeft?)) (Sum.elim (o1 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    indic ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma elimBind_injective {α1 : Type} (f3 : Option fn286 ↪ (α1 → F)) (o1 : Option optionBoolOption ↪ (arg46 → F)) :
    (elimBindGetLeft?ElimBind f3 o1).Injective := fun z z' h => by
  have h1 := f3.injective (funext fun k => congrFun h (.inl k))
  have h2 := o1.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [elimBindGetLeft?ElimBind, Sum.elim_inr, eq_indic_iff_eq, indic_eq_one_iff] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def existsAndEqGt (tg : 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (i : Pred63 𝓛) : Option optionBoolOption :=
  (existsAndEq (fun s : 𝓛.boolCubeFinAdd × 𝓛.fn290 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma injEq_existsAnd [Fintype optionBoolOption] {boolCubeImpField : 𝓛.boolCubeFinAdd → 𝓛.field48 → F} {tg : 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option (fn286 ⊕ optionBoolOption × Bool)}
    {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} {v : (fn286 → Term (𝓛.l + 1)) → GroupRing} (hw : ExistsOneEq E boolCubeImpField tg v)
    (h : #{s : 𝓛.boolCubeFinAdd × 𝓛.fn290 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.field99 * 2 ^ 𝓛.T) :
    InjEqSome tg (existsAndEqGt tg) := by
  let S := fun s : 𝓛.boolCubeFinAdd × 𝓛.fn290 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, existsAndEqGt tg i = some t ↔
      ∃ s : 𝓛.boolCubeFinAdd × 𝓛.fn290, tg s.1 s.2 = some (.inr (t, true)) ∧ fn262 S s = Fintype.equivFin _ i := fun i t => by
    simp only [existsAndEqGt, Option.bind_eq_some_iff (f := fun s : 𝓛.boolCubeFinAdd × 𝓛.fn290 => Option.map _ _), existsAnd_eq_some_iff]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (eq_and_eq14 hw b b').1 (eq_and_eq14 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : fn262 S (j, s) < card (Pred63 𝓛) := by
      refine (lt_abs (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype optionBoolOption] [Fintype arg46] {ν : fn286 ≃ Within 𝓛} {o1 : Option optionBoolOption ↪ (Option arg46 → F)} {abbrevDivNotEq : (ι → F) → Prop}
  {boolCubeImpField : (ι → F) → 𝓛.boolCubeFinAdd → 𝓛.field48 → F} {tg : (ι → F) → 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option (fn286 ⊕ optionBoolOption × Bool)}
  {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} {v : (ι → F) → (fn286 → Term (𝓛.l + 1)) → GroupRing} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {existsAndAndOne : (ι → F) → Pred63 𝓛 → Option optionBoolOption}

lemma existsImp_abbrevDiv_add_mul (h : ExistsImpGroupRing abbrevDivNotEq s a) (c0 : o1 none = 0) (rk : 𝓛.boolCubeFinAdd × 𝓛.fn290 → (Bool ⊕ 𝓛.finAbbrevEq) ⊕ Option arg46 ⊕ Unit → κ)
    (hk : ∀ x, abbrevDivNotEq x → ∀ p k, a x (rk p k) = elimBindGetLeft?ElimBind (eqElimEqGtCond ν) o1 (tg x p.1 p.2) k)
    (h1 : card (𝓛.boolCubeFinAdd × 𝓛.fn290) + card (Pred63 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card arg46 + σ + 10 ^ 5 ≤ q) :
    ExistsImpGroupRing abbrevDivNotEq (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (Pred63 𝓛)) × Option arg46 =>
      o1 (existsAndEqGt (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.existsImp_abbrevDiv_add_eq (Struct69.fn48 (J := 𝓛.boolCubeFinAdd × 𝓛.fn290) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option arg46) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, elimBindGetLeft?ElimBind, Sum.elim_inr, Sum.elim_inl, indic_eq_one_eq, eq_existsAnd_elim_zero, existsAndEqGt, Equiv.apply_symm_apply]
    cases existsAndEq (J := 𝓛.boolCubeFinAdd × 𝓛.fn290) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, abbrevDivNotEq x → ExistsOneEq E (boolCubeImpField x) (tg x) (v x)) (ho : ∀ x, abbrevDivNotEq x → InjEqSome (tg x) (existsAndAndOne x))
  (c0 : o1 none = 0) (c1 : ∀ t, o1 (some t) none = 1) (OneLtOne : Pred63 𝓛 → Option arg46 → κ)
  (hr : ∀ x, abbrevDivNotEq x → ∀ i k, a x (OneLtOne i k) = o1 (existsAndAndOne x i) k)
include hw ho c0 c1 hr

lemma existsImp_abbrevDiv_add_mul2 (h : ExistsImpGroupRing abbrevDivNotEq s a) (k₀ : κ)
    (rk : 𝓛.boolCubeFinAdd × 𝓛.fn290 → (Bool ⊕ 𝓛.finAbbrevEq) ⊕ Option arg46 ⊕ Unit → κ)
    (hk : ∀ x, abbrevDivNotEq x → ∀ p k, a x (rk p k) = elimBindGetLeft?ElimBind (eqElimEqGtCond ν) o1 (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.boolCubeFinAdd × 𝓛.fn290) + card (Pred63 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card arg46 + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : ExistsImpGroupRing abbrevDivNotEq (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.boolCubeFinAdd × 𝓛.fn290) × Option 𝓛.finAbbrevEq =>
      elimZeroEq4 ((eqGtBind ν (existsAndAndOne x) (boolCubeImpField x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.mul_mul_add2 (D := 𝓛.boolCubeFinAdd × 𝓛.fn290 ⊕ Pred63 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (OneLtOne i.1 k)) fun _ => y (OneLtOne i.1 none) * indic (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (OneLtOne i.1 none) * elimZeroEq4 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .aux45 _) ?_ ?_ (elimBind_injective (eqElimEqGtCond ν) o1) (fun x z => elimZeroEq4 (z.bind (existsElimEqExistsAnd ν (existsAndAndOne x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (existsAndAndOne x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.aux45 _, .const _, .const _, .const _, .aux45 _, (Unary.aux45 _).map (· * _)]
  · rintro (p | i) k
    exacts [.aux45 _, (Unary.aux45 _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, elimBindGetLeft?ElimBind]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (eqElim_none_eq_zero ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, existsElim_existsAnd_inl_eq (ho x hx)]; cases k <;> rfl
    · rcases e : existsAndAndOne x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, elimZeroEq4]⟩
        rintro (k | k | k) <;> simp [c0, eqElim_none_eq_zero]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, eqElim_none_eq_zero]
        · rw [Option.map_some, Option.bind_some, existsElim_existsAnd_inr_eq (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (exists_existsAnd_eq_some (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma existsImp_abbrevDiv_add_mul_pow_eq_gt (h : ExistsImpGroupRing abbrevDivNotEq s a) (k₀ : κ) (zModDefOmega : 𝓛.boolCubeFinAdd × 𝓛.fn290 → Option 𝓛.finAbbrevEq → κ)
    (hs : ∀ x, abbrevDivNotEq x → ∀ p k, a x (zModDefOmega p k) = elimZeroEq4 ((eqGtBind ν (existsAndAndOne x) (boolCubeImpField x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.bool + card (𝓛.boolCubeFinAdd × 𝓛.fn290) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : ExistsImpGroupRing abbrevDivNotEq (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.bool × Option (Fin 𝓛.b) =>
      elimZeroEqGtElim ((eqGtBind ν (existsAndAndOne x) (boolCubeImpField x) (tg x)).existsSrcOne p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.mul_mul_add2 (D := Option (𝓛.boolCubeFinAdd × 𝓛.fn290)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.bool) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (OneLtOne (n.1, r.1) none)) fun _ => 1) *
      elimZeroEq4 (some n) k)
    (fun y d => d.elim 0 fun p k => y (zModDefOmega p k)) (fun y d => d.elim 0 fun p k => y (zModDefOmega p none) * elimZeroEqGtElim (some p.1.2.1) k)
    ?_ ?_ ?_ elimZero_eq_injective (fun x z => elimZeroEqGtElim (z.bind (eqGtBind ν (existsAndAndOne x) (boolCubeImpField x) (tg x)).existsSrcOne))
    (fun x n => (elimEqGt14 ν (existsAndAndOne x) n).map fun _ => n)
    (fun x d => d.bind fun p => (eqGtBind ν (existsAndAndOne x) (boolCubeImpField x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (Unary.aux45 _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .aux45 _]
  · rintro (_ | p) k
    exacts [.const _, (Unary.aux45 _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [elimEqGt14, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases existsAndAndOne x (g, r.1) <;> simp [c0, c1, elimZeroEq4]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (eqGtBind ν (existsAndAndOne x) (boolCubeImpField x) (tg x)).src p.1 p.2 with _ | n
    · simp [elimZeroEq4, elimZeroEqGtElim]
    · simp [elimZeroEq4, eqGt_existsAnd_boolCube_existsSrc (ho x hx) (hw x hx) e]
  · rcases e : elimEqGt14 ν (existsAndAndOne x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := eq_some (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (eqGt_existsAnd_boolCube_src (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : elimEqGt14 ν (existsAndAndOne x) p.1 with _ | z
    · rw [(eqGt_existsAnd_boolCube_existsSrc_eq_none_iff (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho OneLtOne hr in
theorem control (hF : Struct69 s fun x => elimOneEq (eqElimEqGtCond ν) o1 (boolCubeImpField x) (tg x))
    (hc : ∀ x, abbrevDivNotEq x → #{p : 𝓛.boolCubeFinAdd × 𝓛.fn290 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.field99 * 2 ^ 𝓛.T)
    (h1 : CardMulCard 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card arg46 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    ExistsImpGroupRing abbrevDivNotEq (s + N * q ^ 100) fun x (y : BoolCube 𝓛.T × Option _) =>
      y.2.elim 1 ((eqGtBind ν (existsAndEqGt (tg x)) (boolCubeImpField x) (tg x)).eqGt24 y.1) := by
  have ho := fun x hx => injEq_existsAnd (hw x hx) (hc x hx)
  have n1 := h1.fn142
  have x2 := h1.oneEq
  have x3 := (hF.on (abbrevDivNotEq := abbrevDivNotEq)).existsImp_abbrevDiv_add_eq (g := fun _ (_ : Unit) => 1) (Struct69.struct_mul_pow_card Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := existsImp_abbrevDiv_add_mul (tg := tg) (ν := ν) (N := 3 * N) (q := q) x3 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := existsImp_abbrevDiv_add_mul2 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have x4 := existsImp_abbrevDiv_add_mul_pow_eq_gt (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (x4.proj fun y : BoolCube 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.fn20 (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [ImpSrcImp.eqGt24, elimZeroEq4, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases ImpSrcImp.src _ _ _ <;> rfl
  · simp only [ImpSrcImp.eqGt24, elimZeroEqGtElim, Option.elim_some, Sum.elim_inr]
    cases ImpSrcImp.existsSrcOne _ _ <;> rfl

end LeMulImp
end
end CoreLib.Counting
