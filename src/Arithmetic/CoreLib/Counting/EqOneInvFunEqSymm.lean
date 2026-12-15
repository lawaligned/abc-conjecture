module

public import Arithmetic.CoreLib.Counting.EqElimEqGtCond
import Arithmetic.CoreLib.Counting.PermImpCardMul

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
variable {𝓛 : Struct67} {fn286 optionBoolOption arg46 ι : Type} [Fintype optionBoolOption] [Fintype arg46]

lemma existsOne_eq_gt_boolCube {boolCubeFinAdd field48 fn290 : Type} [Fintype boolCubeFinAdd] {l : ℕ} {E : (field48 ⊕ fn290 × BoolCube l → F) → GroupRing} {boolCubeImpField : boolCubeFinAdd → field48 → F}
    {tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)} {v : (fn286 → Term l) → GroupRing} (h : ExistsOneEq E boolCubeImpField tg v) (τ : Equiv.Perm boolCubeFinAdd) :
    ExistsOneEq E (fun j => boolCubeImpField (τ j)) (fun j => tg (τ j)) v := by
  have u : ∀ z, (∃! s : boolCubeFinAdd × fn290, tg s.1 s.2 = z) → ∃! s : boolCubeFinAdd × fn290, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl fn290)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (boolCubeImpField j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma boolCube_abs_exists_one {boolCubeFinAdd fn290 : Type} [Fintype boolCubeFinAdd] [Fintype fn290] (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool))
    (τ : Equiv.Perm boolCubeFinAdd) : #{s : boolCubeFinAdd × fn290 | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : boolCubeFinAdd × fn290 | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl fn290)) fun s => by simp

variable {ν : fn286 ≃ Within 𝓛} {o1 : Option optionBoolOption ↪ (Option arg46 → F)} {abbrevDivNotEq : (ι → F) → Prop}
  {boolCubeImpField : (ι → F) → 𝓛.boolCubeFinAdd → 𝓛.field48 → F} {tg : (ι → F) → 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option (fn286 ⊕ optionBoolOption × Bool)}
  {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} {v : (ι → F) → (fn286 → Term (𝓛.l + 1)) → GroupRing} {s N q σ : ℕ}

lemma perm_boolCube_struct_add (hF : Struct69 s fun x => elimOneEq (eqElimEqGtCond ν) o1 (boolCubeImpField x) (tg x)) (h1 : CardMulCard 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card arg46 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.boolCubeFinAdd,
    Struct69 (s + N * q ^ 50) (fun x => elimOneEq (eqElimEqGtCond ν) o1 (fun j => boolCubeImpField x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : BoolCube 𝓛.T × 𝓛.fn293, wt (fun s => indicExistsBoolCube ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => indicExistsBoolCube ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.fn290 := by
  have hr := h1.fn38 (arg46 := arg46) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := Struct69.perm_imp_card_mul (q := q ^ 2)
    ((Equiv.prodAssoc (BoolCube 𝓛.T) 𝓛.fn293 (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (arg2 := 𝓛.field48 ⊕ 𝓛.fn290 × ((Bool ⊕ 𝓛.finAbbrevEq) ⊕ Option arg46 ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (elimOneEq (eqElimEqGtCond ν) o1 (boolCubeImpField x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (elimOneEq (eqElimEqGtCond ν) o1 (boolCubeImpField x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => indicExistsBoolCube ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem impSrc_abbrevDiv_imp_impImp (c0 : o1 none = 0) (c1 : ∀ t, o1 (some t) none = 1)
    (hF : Struct69 s fun x => elimOneEq (eqElimEqGtCond ν) o1 (boolCubeImpField x) (tg x)) (hw : ∀ x, abbrevDivNotEq x → ExistsOneEq E (boolCubeImpField x) (tg x) (v x))
    (hc : ∀ x, abbrevDivNotEq x → #{p : 𝓛.boolCubeFinAdd × 𝓛.fn290 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.field99 * 2 ^ 𝓛.T)
    (h1 : CardMulCard 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card arg46 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.fn290 ≤ 2 ^ 𝓛.T) : ∃ impImp : (ι → F) → ImpSrcImp 𝓛,
    (∀ x, abbrevDivNotEq x → (impImp x).IsValid ∧ ∀ w, (impImp x).val E w = v x fun o => w (ν o)) ∧
    ExistsImpGroupRing abbrevDivNotEq (s + N * q ^ 50 + N * q ^ 100) fun x (y : BoolCube 𝓛.T × Option _) => y.2.elim 1 ((impImp x).eqGt24 y.1) := by
  obtain ⟨τ, t1, t2⟩ := perm_boolCube_struct_add hF h1 h2 (by omega)
  have hw' := fun x hx => existsOne_eq_gt_boolCube (hw x hx) (τ x)
  have hc' := fun x hx => (boolCube_abs_exists_one (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => injEq_existsAnd (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨eqGt_existsAnd_boolCube_isValid (ho x hx) (hw' x hx) h4 (t2 x), eqGt_existsAnd_boolCube_eq (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

def eqOneInvFunEqSymm (𝓛 : Struct67) : 𝓛.fn3 × BoolCube 𝓛.T' ≃ Within 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def fn129 (𝓛 : Struct67) : (BoolCube 𝓛.T → 𝓛.fn3 → F) ≃ (Unit → 𝓛.fn3 × BoolCube 𝓛.T' → Term (𝓛.l + 1)) where
  toFun y _ o := 𝓛.symmOneSymmOneDef y (eqOneInvFunEqSymm 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [Struct67.symmOneSymmOneDef, eqOneInvFunEqSymm]
  right_inv w := by funext _ o j; simp [Struct67.symmOneSymmOneDef, eqOneInvFunEqSymm]

lemma existsAbs_mul_div_pow_aux_sum_mul {P : FrameDefFintype} {k : ℕ} {R : Type} [Fintype R] {fn225 : R → Option (ℕ × Bool)}
    {f : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing} {V : (R → F) → (𝓛.fn3 × BoolCube 𝓛.T' → Term (𝓛.l + 1)) → GroupRing}
    (h : EqSomeImpLeOne P k (fun w : 𝓛.fn3 × BoolCube 𝓛.T' → Term (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) fn225 V) (hQ : 1 ≤ P.Q) (e : R ↪ BoolCube 𝓛.T × Fin 𝓛.k₀)
    (L : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing) (h1 : ∀ y, SupportedBetween 0 P.i₀ (L y)) (h2 : ∑ y, nrm P.Struct60.D (L y) ≤ 2 ^ P.c) :
    ExistsAbsSub (2 * k / 2 ^ P.Struct60.s) (aux25 P.Struct60.H P.i₀ (∑ y, L y * f y)) (aux25 P.Struct60.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : BoolCube 𝓛.T × Fin 𝓛.k₀ → F, indic ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ NSAux.And3 P.σ fn225 fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.symmOneSymmOneDef y (eqOneInvFunEqSymm 𝓛 o))) := by
  have H := h.2 Unit (by simpa) (fun w => L ((fn129 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(fn129 𝓛).symm.sum_comp fun y => nrm P.Struct60.D (L y)])
  rw [← (fn129 𝓛).sum_comp, ← (fn129 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((fn129 𝓛).left_inv y).symm
  simp only [← indic_mul_indic_eq_indic_and, mul_assoc]
  rw [indic_not_exists_eq 0 e e.injective fun κ => indic (NSAux.And3 P.σ fn225 κ) * V κ fun o => 𝓛.symmOneSymmOneDef y (eqOneInvFunEqSymm 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma fn23 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.field99 + 𝓛.field65 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.fn293 * (u + card 𝓛.field48 + card 𝓛.fn290) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ CardMulCard 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.boolCubeFinAdd * u ≤ A * 2 ^ 𝓛.T := by
  have h6 : card 𝓛.boolCubeFinAdd = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.fn293) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.field99 + 𝓛.field65 + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.fn293 * u +
      (𝓛.H + 1) * card 𝓛.fn293 * (card 𝓛.field48 + card 𝓛.fn290) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [CardMulCard, h6, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [h6, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma mul_pow_mul_le_pow_mul_add {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have h6 : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans h6
  have h8 : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans h6
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, h8.trans (pow_le_pow12 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma one_add_mul_pow {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end LeMulImp
end
end CoreLib.Counting
