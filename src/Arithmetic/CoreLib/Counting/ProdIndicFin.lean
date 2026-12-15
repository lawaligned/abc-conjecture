module

public import Arithmetic.CoreLib.Counting.ExistsAndEqSomeIff
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.Lemmas11

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n h6 : ℕ} {𝓜 : ImpFintypeBase l} (e : ∀ k, 𝓜.fn294 k ↪ Fin a) (cd : 𝓜.fn298 → Fin h6 → F)
abbrev finDefEqEq (h6 l a n : ℕ) := Fin h6 ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def eqEq5 (f3 : Fin h6 → F) (sh : Fin a × Fin l → F) (u : Fin a → Term l) : GroupRing :=
  ∏ k, if f3 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def Option2 {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma ne_some_imp_eq {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : Option2 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [Option2, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {finAddOneAddOne α1 : Type} [Fintype finAddOneAddOne] [Fintype α1]
def Indic (f4 : finAddOneAddOne → finDefEqEq h6 l a n → F) (field98 : α1 → Fin n → F) (w : α1 → Term l) : GroupRing :=
  ∑ u : finAddOneAddOne × Fin a → Term l, indic (Option2 (Sum.elim (fun j k => f4 j.1 (.inr (.inr (j.2, k)))) field98) (Sum.elim u w)) *
    ∏ j, eqEq5 e cd (fun k => f4 j (.inl k)) (fun k => f4 j (.inr (.inl k))) fun r => u (j, r)

private lemma card_add_card_mul_add_one_add [Val] {ι : Type} {s : ℕ} (h : ∀ k, BoolCubeImpEqGtEq s (𝓜.base k)) (f3 : Fin h6 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BoolCube l → ι) :
    fn163 (card 𝓜.fn298 + (card 𝓜.fn298 * (5 * h6 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.fn298 * (10 * s))))) fun x =>
      eqEq5 e cd (fun k => x (f3 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have x2 := Struct69.fn190 (g := fun (x : ι → F) k => indic ((fun i => x (f3 i)) = cd k)) fun k => struct_mul_add_one f3 (cd k)
  have args := Struct69.piProd fun r => struct_mul_pow_add (ι := ι ⊕ 𝓜.fn298) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := card_mul_eq_gt_prod fun k => impGroup2 ((ι ⊕ 𝓜.fn298) ⊕ Fin a × BoolCube l) _ _ _ (Unary.aux45 (.inl (.inr k)))
    (eq_gt_eq_gt11 (h k) fun p => .inr (e k p.1, p.2))
  refine (x2.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [eqEq5, Sum.elim_inl, Sum.elim_inr, indic_eq_one_iff]

private lemma mul_pow_eq_gt [Val] {ι : Type} {s q : ℕ} (h : ∀ k, BoolCubeImpEqGtEq s (𝓜.base k)) (f3 : Fin h6 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BoolCube l → ι) (h2 : card 𝓜.fn298 + h6 ≤ q) (h3 : a + 999 ≤ q)
    (h8 : 1000 ≤ q) (h4 : l ≤ q) (h9 : 2 ^ l ≤ s) : fn163 (s * q ^ 25) fun x =>
      eqEq5 e cd (fun k => x (f3 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine aux523 (card_add_card_mul_add_one_add e cd h f3 sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * h6 + 1 ≤ q ^ 2 := by nlinarith
  have x2 : card 𝓜.fn298 + card 𝓜.fn298 * (5 * h6 + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (pow_le_pow11 (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma mul_pow_eq_gt_indic_eq_gt [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, BoolCubeImpEqGtEq s (𝓜.base k))
    (f4 : finAddOneAddOne → finDefEqEq h6 l a n → ι) (field98 : α1 → Fin n → ι) (w : α1 → BoolCube l → ι) (hi : card finAddOneAddOne ≤ N) (ho : card α1 ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.fn298 + h6 ≤ q) (h3 : a + 999 ≤ q)
    (h8 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (h9 : 2 ^ l ≤ s) : fn163 (N * (s * q ^ 50)) fun x =>
      Indic e cd (fun j k => x (f4 j k)) (fun j k => x (field98 j k)) fun j k => x (w j k) := by
  have elimEqEqGtEq : card (Option (finAddOneAddOne × Fin a ⊕ α1)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := fintypeTag2 (ι ⊕ (finAddOneAddOne × Fin a) × BoolCube l) _ (Fin n) (BoolCube l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (f4 j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (field98 j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (elimEqEqGtEq.trans hσ)
    (by rintro (_ | _ | _) _; exacts [Unary.const _, Unary.aux45 _, Unary.aux45 _])
    (by rintro (_ | _ | _) _; exacts [Unary.const _, Unary.aux45 _, Unary.aux45 _])
  have Sec87 := card_mul_eq_gt_prod fun j => mul_pow_eq_gt (ι := ι ⊕ (finAddOneAddOne × Fin a) × BoolCube l) e cd h (fun k => .inl (f4 j (.inl k)))
    (fun k => .inl (f4 j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h8 h4 h9
  refine (elim_of_card_add (cons.mul Sec87)).mono ?_ fun x => by rw [Indic, ← eq_gt_eq_sum]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have x3 := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma eqEq_eq_one_or (hc : cd.Injective) (f3 sh u) :
    eqEq5 e cd f3 sh u = 1 ∨ ∃ k x, eqEq5 e cd f3 sh u = 𝓜.base k x := by
  by_cases h : ∃ k, f3 = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [eqEq5, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma supportedBetween_indic_field {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, SupportedBetween lo hi (𝓜.base k x)) (f4 : finAddOneAddOne → finDefEqEq h6 l a n → F)
    (field98 : α1 → Fin n → F) (w : α1 → Term l) : SupportedBetween lo hi (Indic e cd f4 field98 w) := by
  refine SupportedBetween.aux16 fun u _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun j _ => ?_)
  rcases eqEq_eq_one_or e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [ExistsSignTypeEq.one_one.f670928, h k x]

private lemma nrm_indic_field_le {D field53 : ℕ} (hc : cd.Injective) (h : ∀ k x, nrm D (𝓜.base k x) ≤ 2 ^ field53)
    (f4 : finAddOneAddOne → finDefEqEq h6 l a n → F) (field98 : α1 → Fin n → F) (w : α1 → Term l) :
    nrm D (Indic e cd f4 field98 w) ≤ 2 ^ (card finAddOneAddOne * (a * 2 ^ l + field53)) := by
  have h10 : ∀ f3 sh u, nrm D (eqEq5 e cd f3 sh u) ≤ 2 ^ field53 := fun f3 sh u => by
    rcases eqEq_eq_one_or e cd hc f3 sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [nrm_one_eq_one.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : finAddOneAddOne → GroupRing), (∀ j, nrm D (f j) ≤ 2 ^ field53) →
      nrm D (indic p * ∏ j, f j) ≤ 2 ^ (card finAddOneAddOne * field53) := fun p f hf =>
    calc _ ≤ nrm D (indic p) * nrm D (∏ j, f j) := nrm_mul_le_nrm
      _ ≤ 1 * ∏ _j : finAddOneAddOne, (2 : ℝ) ^ field53 := mul_le_mul (nrm_indic_le_one p)
          ((nrm_prod_mem_le _ _).trans (prod_le_prod₀ (fun j _ => zero_le_nrm _ _) fun j _ => hf j))
          (zero_le_nrm _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (nrm_sum_mem_le _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => h10 _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma indic_zero_finAdd_imp (h0 : ∀ k, cd k ≠ 0) : Indic e cd (0 : finAddOneAddOne → finDefEqEq h6 l a n → F) (0 : α1 → Fin n → F) 0 = 1 := by
  have h10 : ∀ sh u, eqEq5 e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have h11 : ∀ u : finAddOneAddOne × Fin a → Term l, Option2 (Sum.elim (fun (_ : finAddOneAddOne × Fin a) (_ : Fin n) => (0 : F)) (0 : α1 → Fin n → F))
      (Sum.elim u (0 : α1 → Term l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [Indic, Pi.zero_apply, h10, h11]
  exact (sum_indic_eq_mul_eq2 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev finAddOneFinPow := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev finPowOne := Σ p : finAddOneFinPow J M, Fin (2 ^ p.1.1 * 1)
abbrev Pred67 (h6 l a : ℕ) := finAddOneFinPow J M × Bool × Fin (2 ^ J * γ + 1) × finDefEqEq h6 l a J
end
noncomputable section
variable {l a h6 : ℕ} {𝓜 : ImpFintypeBase l} (e : ∀ k, 𝓜.fn294 k ↪ Fin (a + 1)) (cd : 𝓜.fn298 → Fin h6 → F) (J M γ : ℕ)
def prodIndicFin (x : Pred67 J M γ h6 l (a + 1) ⊕ finPowOne J M × BoolCube l → F) : GroupRing :=
  ∏ p : finAddOneFinPow J M, Indic e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_finAdd_pow_one (h : J ≤ M) (t : ℕ) : ∑ p : finAddOneFinPow J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma card_finPow_eq_add (h : J ≤ M) : card (finPowOne J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_finAdd_pow_one h 1
lemma card_pred_le_add (h : J ≤ M) :
    card (Pred67 J M γ h6 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (h6 + a * (l + J)) := by
  have field161 : card (finAddOneFinPow J M) ≤ card (finPowOne J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← card_finPow_eq_add h]
  exact Nat.mul_le_mul field161 (by simp [mul_assoc, mul_add a])
lemma prodIndic_zero_eq_one (h0 : ∀ k, cd k ≠ 0) : prodIndicFin e cd J M γ 0 = 1 := prod_eq_one fun p _ => indic_zero_finAdd_imp e cd h0
theorem add_one_mul_pow_mul_pow_prodIndic [Val] {s q : ℕ} (h : ∀ k, BoolCubeImpEqGtEq s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.fn298 + h6 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (h9 : 2 ^ l ≤ s) :
    fn163 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (prodIndicFin e cd J M γ) := by
  have : Nonempty (Pred67 J M γ h6 l (a + 1) ⊕ finPowOne J M × BoolCube l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have tendstoAtTop : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have le_mul_pow_mul_and : ∀ p : finAddOneFinPow J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (pow_le_pow12 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine aux523 (fn163.sum_eq_gt_prod fun p : finAddOneFinPow J M => mul_pow_eq_gt_indic_eq_gt e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (le_mul_pow_mul_and p) (by nlinarith) h2 (by omega) (by omega) h4 tendstoAtTop h9) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_finAdd_pow_one hM, mul_assoc _ γ, le_refl]
theorem nrm_prodIndic_le_pow {D field53 lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, nrm D (𝓜.base k x) ≤ 2 ^ field53 ∧ SupportedBetween lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : nrm D (prodIndicFin e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + field53)) ∧
      SupportedBetween lo hi (prodIndicFin e cd J M γ x) := by
  refine ⟨(nrm_prod_mem_le _ _).trans ?_, SupportedBetween.aux5 fun p _ => supportedBetween_indic_field e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => zero_le_nrm _ _) fun p _ => nrm_indic_field_le e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_finAdd_pow_one hM, mul_assoc _ γ]

end
end CoreLib.Counting
