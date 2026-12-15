module

public import Arithmetic.CoreLib.Counting.ElimZeroCardLe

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

variable {H G α1 bool L Y P : Type} [Fintype H] [Fintype G] [Fintype α1] [Fintype bool] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def fn271 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure ImpImpImp (H G bool L Y : Type) where
  boolImpGroupRing : ((bool2 ⊕ bool) ⊕ H × L → F) → GroupRing
  impBoolImp : H → ((bool2 ⊕ bool) ⊕ L ⊕ (Bool × G) × Y → F) → GroupRing
  good : ∀ c y, c fail ≠ 1 → boolImpGroupRing (Sum.elim c y) = 1

variable (T : ImpImpImp H G bool L Y) (fl : G → Equiv.Perm H)

def ImpImpImp.fn170 (c : bool2 ⊕ bool → F) (x : H × L → F) (u : (H × G) × Y → F) : GroupRing :=
  T.boolImpGroupRing (Sum.elim c x) * ∏ v, T.impBoolImp v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (fn271 fl v p.1, p.2)))
def ImpImpImp.eq44 (κ : ℕ) (s : Tri) (X : α1 → H × L → F) : GroupRing :=
  ∑ c : α1 → bool2 ⊕ bool → F, indic (ElimZeroCardLe κ s c) * ∏ b, ∑ u, T.fn170 fl (c b) (X b) u

def ImpImpImp.pDigit (c : α1 → bool2 ⊕ bool → F) (sl : Fin (2 * κ) → H × L → F) : GroupRing :=
  ∑ y : α1 × H × L → F, indic ((∀ q : α1 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = fn48 (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.boolImpGroupRing (Sum.elim (c b) fun p => y (b, p))

lemma ImpImpImp.pDigit_eq_gt_eq {c : α1 → bool2 ⊕ bool → F} (h : ElimZeroCardLe κ none c) (X : α1 → H × L → F) :
    T.pDigit (κ := κ) c (fun i => fn48 (fun b => c b fail = 1) X i) = ∏ b, T.boolImpGroupRing (Sum.elim (c b) (X b)) := by
  let := Val.fn283
  let y₀ : α1 × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : α1 × H × L → F, ((∀ q : α1 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      fn48 (fun b => c b fail = 1) X i = fn48 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : fn262 (fun b => c b fail = 1) q.1 < 2 * κ :=
          (lt_abs (S := fun b => c b fail = 1) hq).trans_le (by convert h.abs_fail_eq_one)
        have := h2 ⟨_, hlt⟩
        rw [eq594 (S := fun b => c b fail = 1) hq, eq594 (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold fn48
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [ImpImpImp.pDigit, key, sum_indic_eq_mul_eq2]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev Struct67 (κ : ℕ) (H α1 bool L P : Type) := α1 × (bool2 ⊕ bool) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : Struct67 κ H α1 bool L P)
def ImpImpImp.fn21 (Θ : P → F) : GroupRing :=
  indic (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (indic (ElimZeroCardLe κ none fun b k => Θ (e (.inl (b, k)))) *
    T.pDigit (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def ImpImpImp.fn144 (v : H) (Θ : P → F) (x : α1 → L → F) (w : α1 → (Bool × G) × Y → F) : GroupRing :=
  indic (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = fn48 (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.impBoolImp v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma ImpImpImp.ring (X : α1 → H × L → F) :
    ∑ u : α1 → (H × G) × Y → F, ∑ Θ : P → F, T.fn21 e Θ *
      ∏ v, T.fn144 e v Θ (fun b l => X b (v, l)) (fun b p => u b (fn271 fl v p.1, p.2)) = T.eq44 fl κ none X := by
  rw [sum_comm]
  let Φ : (α1 × (bool2 ⊕ bool) ⊕ Fin (2 * κ) × H × L → F) → GroupRing := fun a =>
    indic (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = fn48 (fun b => a (.inl (b, fail)) = 1) X i) *
      (indic (ElimZeroCardLe κ none fun b k => a (.inl (b, k))) * T.pDigit (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : α1 → (H × G) × Y → F, ∏ b, ∏ v, T.impBoolImp v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (fn271 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : α1 → (H × G) × Y → F, T.fn21 e Θ *
      ∏ v, T.fn144 e v Θ (fun b l => X b (v, l)) (fun b p => u b (fn271 fl v p.1, p.2)) =
      indic (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [ImpImpImp.fn21, ImpImpImp.fn144, Φ, prod_mul_distrib, prod_indic_eq_indic, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, indic_eq_indic (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = fn48 (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : α1 → Prop) i v l, fn48 S (fun b l => X b (v, l)) i l = fn48 S X i (v, l) := fun S i v l => by
        unfold fn48; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [indic_not_exists_eq 0 e e.injective Φ, sum_eq_eq, ImpImpImp.eq44, ← eq_gt_eq_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [eq_gt_eq_sum fun sl : Fin (2 * κ) → H × L → F => indic (∀ i : Fin (2 * κ), sl i =
    fn48 (fun b => c (b, fail) = 1) X i) * (indic (ElimZeroCardLe κ none fun b k => c (b, k)) * T.pDigit (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => fn48 (fun b => c (b, fail) = 1) X i), sum_indic_eq_mul_eq2]
  by_cases hc : ElimZeroCardLe κ none fun b k => c (b, k)
  · rw [T.pDigit_eq_gt_eq hc, mul_assoc, sum_prod_eq_prod fun b (u : (H × G) × Y → F) => ∏ v, T.impBoolImp v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (fn271 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [ImpImpImp.fn170, mul_sum]
  · simp only [indic_eq_zero hc, zero_mul]

def ImpIffImp (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma prod_indic_eq_false {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : ImpIffImp fl) (i₀ : G) (f : H → Z → GroupRing) :
    ∑ θ : H × G → Z, ∏ v, (indic (∀ p, θ (fn271 fl v p) = θ (fn271 fl v (false, i₀))) * f v (θ (fn271 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra h6
  have h1 : ∀ v p, θ (fn271 fl v p) = θ (v, i₀) := fun v =>
    aux517 (left_ne_zero_of_mul fun h0 => h6 (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [fn271, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end CoreLib.Counting.NSElimZeroCard
