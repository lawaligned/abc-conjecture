module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section

lemma one_eq_gt_one {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    one3 (fun _ => 1) ν v p = v j := by
  subst h
  simp only [one3, true_and, hν.eq_iff]
  exact sum_indic_eq_mul_eq2 j v
lemma one_eq_gt_one_eq_zero {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    one3 (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indic_eq_zero fun e => h ⟨j, e.2⟩, zero_mul]

namespace Struct67
variable (𝓛 : Struct67)
abbrev finAddFinBool := 𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65
abbrev finAddOneOptionFin := (Fin (𝓛.H + 1) × 𝓛.fn293) × (𝓛.field48 ⊕ 𝓛.fn290 × Option 𝓛.finAbbrevEq) ⊕ 𝓛.finAddFinBool × Option (Fin 𝓛.b)
abbrev finOptionAbbrevEqFin := Option (Fin 𝓛.b) ⊕ 𝓛.finAbbrevEq
abbrev finAddFinFinOption := (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) × 𝓛.finOptionAbbrevEqFin

def elimEqGtInrEqEq (rw : 𝓛.finAddOneOptionFin → F) (ad : BoolCube 𝓛.T) (u : 𝓛.finAddFinBool) : 𝓛.finOptionAbbrevEqFin → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.eqEq10 (ad, u))
def elimEqGtElimInl (c : Fin (𝓛.H + 1)) (rw : 𝓛.finAddOneOptionFin → F) (s : 𝓛.fn293 × 𝓛.fn290) : 𝓛.finOptionAbbrevEqFin → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (invFunEncodeLemma_prj 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def elimElimEqElim (c : Fin (𝓛.H + 1)) (rw : 𝓛.finAddOneOptionFin → F) (ad : BoolCube 𝓛.T) (ar : 𝓛.finAddFinFinOption → F) : 𝓛.abbrev2 → 𝓛.finOptionAbbrevEqFin → F :=
  Sum.elim (𝓛.elimEqGtElimInl c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.elimEqGtInrEqEq rw ad (.inr u)))
def SysAction (c : Fin (𝓛.H + 1)) (d : 𝓛.finOptionAbbrevEqFin → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = invFunEncodeLemma_prj 𝓛.b c
def Pred10 (c : Fin (𝓛.H + 1)) (d : 𝓛.finOptionAbbrevEqFin → F) (n : Option 𝓛.bool) : Prop :=
  (𝓛.SysAction c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.eqEq10 m k
def elimEqGtInlOne (c : Fin (𝓛.H + 1)) (rw : 𝓛.finAddOneOptionFin → F) (d : 𝓛.abbrev2 → 𝓛.finOptionAbbrevEqFin → F) (y : 𝓛.boolFinAbbrevAbbrev → F) : 𝓛.boolFinAbbrevAbbrev → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (indic (𝓛.SysAction c (d k.1))) (indic k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end Struct67

namespace ImpSrcImp
variable {𝓛 : Struct67} (p : ImpSrcImp 𝓛)

def eqEq12 (g : BoolCube 𝓛.T) (k : 𝓛.finAddFinFinOption) : F :=
  one3 (fun _ => 1) (𝓛.ψ p.fn68) (fun o => 𝓛.elimEqGtInrEqEq (p.eqGt24 o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma eq_elimEq_eqGt_iff {c : Fin (𝓛.H + 1)} {g : BoolCube 𝓛.T} {d : 𝓛.abbrev2 → 𝓛.finOptionAbbrevEqFin → F}
    (h : ∀ i, 𝓛.Pred10 c (d i) (p.elimEqGt14 c g i)) (y : 𝓛.boolFinAbbrevAbbrev → F) :
    (∀ k, y k = 𝓛.elimEqGtInlOne c (p.eqGt24 g) d y k) ↔ ∀ k, y k = p.eqGt22 c g k := by
  have act : ∀ i, (indic (𝓛.SysAction c (d i)) : F) = p.eqGt22 c g (.inr (i, .inl true)) := fun i =>
    indic_eq_indic (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.eqGt22 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.elimEqGtInlOne c (p.eqGt24 g) d y k = p.eqGt22 c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [Struct67.elimEqGtInlOne, e, eqGt22, indic_mul_indic_eq_indic_and, and_comm]
    · exact act i
    · simp only [Struct67.elimEqGtInlOne, e, eqGt22, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.elimEqGt14 c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma encode_invFun_eq (c : Fin (𝓛.H + 1)) : encode (invFunEncodeLemma_prj 𝓛.b c) = c := encode_invFun_eq_prj (c.2.trans_le hb)

lemma sysAction_elimEq_eqGt_iff (c : Fin (𝓛.H + 1)) (g : BoolCube 𝓛.T) (u : 𝓛.finAddFinBool) :
    𝓛.SysAction c (𝓛.elimEqGtInrEqEq (p.eqGt24 g) g u) ↔ p.existsSrcOne (g, u) = some c := by
  simp only [Struct67.SysAction, Struct67.elimEqGtInrEqEq, eqGt24, Sum.elim_inl, Sum.elim_inr]
  rcases p.existsSrcOne (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← encode_invFun_eq hb c, ← encode_invFun_eq hb c']; exact congrArg encode e

variable {p} (ok : p.IsValid)
include ok

omit hb in
lemma eqGt_inr_inl_some (g : BoolCube 𝓛.T) (q : 𝓛.finAddOneFinAbbrev) (t : Fin 𝓛.b) : p.eqGt24 g (.inr (.inl q, some t)) = p.fn68 (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [eqGt24, fn68, e]

lemma encode_eq_existsSrc_one_inl (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) (c : Fin (𝓛.H + 1)) : encode (p.fn68 o) = c ↔ p.existsSrcOne (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [fn68, e, encode_invFun_eq hb, Fin.ext_iff]
lemma abs_encode_eq_le_add (c : Fin (𝓛.H + 1)) : #{o | encode (p.fn68 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [encode_eq_existsSrc_one_inl hb ok] using ok.2.2.2.2 c
lemma encode_lt_add_one (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) : encode (p.fn68 o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(encode_eq_existsSrc_one_inl hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.FinAddOneAbsEncode)
include hψ

lemma pred_eq_gt_eqEq (c : Fin (𝓛.H + 1)) (g : BoolCube 𝓛.T) (a : 𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) {S : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.fn68 o = (g, a) ∧ p.existsSrcOne (o.1, .inl o.2) = some c) :
    𝓛.Pred10 c (fun k => p.eqEq12 g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.fn68 (abs_encode_eq_le_add hb ok) (encode_lt_add_one hb ok)).1
  have EqOneAndEqOne : ∀ o, 𝓛.ψ p.fn68 o = (g, a) → (fun k => p.eqEq12 g (a, k)) = 𝓛.elimEqGtInrEqEq (p.eqGt24 o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => one_eq_gt_one inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [EqOneAndEqOne _ e]
    refine ⟨by simpa using (p.sysAction_elimEq_eqGt_iff hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.fn68 o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [EqOneAndEqOne o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.sysAction_elimEq_eqGt_iff hb ..).1 a'⟩⟩ h
    · exact absurd ((one_eq_gt_one_eq_zero _ h').symm.trans a'.1) zero_ne_one

lemma pred_elimElim_eqGt_eqEq (c : Fin (𝓛.H + 1)) (g : BoolCube 𝓛.T) (i : 𝓛.abbrev2) :
    𝓛.Pred10 c (𝓛.elimElimEqElim c (p.eqGt24 g) g (p.eqEq12 g) i) (p.elimEqGt14 c g i) := by
  rcases i with s | q | r | u
  · simp only [Struct67.Pred10, Struct67.SysAction, Struct67.elimElimEqElim, Struct67.elimEqGtElimInl, eqGt24, elimEqGt14, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [Struct67.elimElimEqElim, elimEqGt14, Sum.elim_inr, Sum.elim_inl]
    exact pred_eq_gt_eqEq hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (encode_eq_existsSrc_one_inl hb ok o c).1
      ((hψ p.fn68 (abs_encode_eq_le_add hb ok) (encode_lt_add_one hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [Struct67.elimElimEqElim, elimEqGt14, Sum.elim_inr, Sum.elim_inl]
    exact pred_eq_gt_eqEq hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [Struct67.Pred10, Struct67.elimElimEqElim, elimEqGt14, Sum.elim_inr, p.sysAction_elimEq_eqGt_iff hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end ImpSrcImp

end
end CoreLib.Counting
