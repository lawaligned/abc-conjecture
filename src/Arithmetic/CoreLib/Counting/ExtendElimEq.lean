module

public import Arithmetic.CoreLib.Counting.ProdIndicEqFalse

@[expose] public section

namespace CoreLib.Counting.NSElimZeroCard
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G α1 bool L Y X : Type} [Fintype H] [Fintype G] [Fintype α1] [Fintype bool] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def Pred21 (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (fn271 fl v p.1, p.2)) : ℤ)

lemma pred_eq_gt_eq_gt {Λ : Type} {M : ℕ} {addLePow : DecidableEq H} {oneLeField2 : Fintype (H × G)}
    {mulFieldLeField : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @ExistsImpFin H (H × G) _ addLePow oneLeField2 mulFieldLeField (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (h6 : (L → F) → Λ) : Pred21 Y fl (fun y v => h6 fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let fn17 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (h6 x) fun p => fn17 fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => fn17)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg fn17 (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [fn271, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [fn271, ha]

lemma mono_eq_groupRing_mul (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : GroupRing) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma mono_zero_eq_groupRing2 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : GroupRing) := by
  rw [mono_eq_groupRing_mul]; simp [mono, ← AddMonoidAlgebra.one_def]
def oneOne2 (p : Prop) : SignType := if p then 1 else 0
lemma mono_oneOne_zero_eq (j : ℕ) (p : Prop) : mono j (oneOne2 p, 0) = indic p := by
  by_cases h : p <;> simp [mono_zero_eq_groupRing2, oneOne2, h]
lemma extend3 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : Struct4 X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : finOptionFin J z ↪ (bool → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def inlFailEq (u : (bool2 ⊕ bool) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (lemma2 nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (oneOne2 (I (toX fun p => u (.inr p))), 0) fun d => B.fn67 lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def extendElimEq (v : H) (u : (bool2 ⊕ bool) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (lemma2 nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (oneOne2 (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma abs_inlFail_toX_abs {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(inlFailEq lo hi B I toX nm u).2| ≤ D := by
  rw [inlFailEq]
  split_ifs
  · refine extend3 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [Struct4.fn67, abs_le] <;> omega
  · simp
lemma abs_extendElim_abs_le {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(extendElimEq B nm v₀ A v u).2| ≤ D := by
  refine extend3 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def eqEq13 (j : ℕ) : ImpImpImp H G bool L Y where
  boolImpGroupRing u := mono j (inlFailEq lo hi B I toX nm u)
  impBoolImp v u := mono j (extendElimEq B nm v₀ A v u)
  good c y h := by simp [inlFailEq, h, mono_zero_eq_groupRing2]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (fn271 fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_eqEq_toX_lemma (j : ℕ) (st : finOptionFin J z) (y : H × L → F) :
    ∑ u, (eqEq13 lo hi B I toX nm v₀ A j).fn170 fl (lemma2 nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [ImpImpImp.fn170, eqEq13, inlFailEq, extendElimEq, Sum.elim_inl, Sum.elim_inr, (lemma_injective nm).extend_apply, lemma_inl_eq_one, ← mul_sum]
  rcases st with a | o
  · have : ¬ fn236 (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, mono_zero_eq_groupRing2, Sum.elim_inl, Struct4.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => mono_eq_groupRing_mul _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ fn94 => by simp [fn94, mono_zero_eq_groupRing2]) (by simp)]
    simp
  · have : fn236 (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, mono_oneOne_zero_eq, prod_indic_eq_indic]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (fn271 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_indic_eq_indic2 (p := True) (by simp) (by simp), indic_true_eq_one, mul_one]
    rcases o with _ | d
    exacts [mono_oneOne_zero_eq _ _, rfl]

lemma sum_eqEq_toX_eq (j : ℕ) {c : bool2 ⊕ bool → F} (hc : ¬ ∃ st, lemma2 nm st = c) (y : H × L → F) :
    ∑ u, (eqEq13 lo hi B I toX nm v₀ A j).fn170 fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [eqEq13, extendElimEq, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma eqEq_toX_eq_gt (j : ℕ) (s : Tri) (x : α1 → H × L → F) :
    (eqEq13 lo hi B I toX nm v₀ A j).eq44 fl κ s x = B.fn212 lo hi j κ I (fun b => toX (x b)) s := by
  rw [ImpImpImp.eq44, finOption_indic_pred_mul nm s (fun b c => ∑ u, (eqEq13 lo hi B I toX nm v₀ A j).fn170 fl c (x b) u)
    fun b c hc => sum_eqEq_toX_eq lo hi B I toX nm v₀ A fl j hc _]
  simp only [sum_eqEq_toX_lemma lo hi B I toX nm v₀ A fl hA, Struct4.fn212]

end
end CoreLib.Counting.NSElimZeroCard
