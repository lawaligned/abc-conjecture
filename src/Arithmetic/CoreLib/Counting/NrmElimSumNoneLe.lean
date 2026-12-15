module

public import Arithmetic.CoreLib.Counting.ElimLeEq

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

namespace NSAnd2

@[reducible] def one_one {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, field61 := Unit, var := fun _ => i, φ := fun _ => φ }

lemma nrm_elimSum_none_le {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ Grid x w ⊕ Bool × Grid (x + 1) w → F) → GroupRing}
    (G : Bool → (Fin 4 × Grid x w → F) → GroupRing) (h : ∀ c v y, nrm D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    nrm D (elimSumFin A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → GroupRing) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, nrm D (f j) ≤ 2 ^ b) →
      nrm D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (nrm_sum_mem_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, elimSumFin, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (nrm_prod_mem_le _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => zero_le_nrm _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem existsFin6 [V : Val] {E fn298 Y α1 eqGtOneSubWindowInd : Type} [Fintype E] [Fintype α1] [Fintype fn298] [Fintype eqGtOneSubWindowInd]
    {S : ImpImp4 (eqGtOneSubWindowInd → F) E fn298 Y} {x w N i D a σ Z s s' : ℕ} {p : AbbrevTriEq} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.Struct57 i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.Struct57 i φ → S.Struct59 V i)
    (Q : Tri → fn298 → ℕ → Prop) (e : α1 × Y → Grid x w) (hw : 0 < w) (hq : card α1 * card eqGtOneSubWindowInd + N ≤ w)
    (hm : ∀ cd : α1 → eqGtOneSubWindowInd → F, wt (S.maskOneDef cd (some false)) + wt (S.maskOneDef cd (some true)) ≤ x * w)
    (hN : ∀ cd : α1 → eqGtOneSubWindowInd → F, S.EqGtFlag (Q none) cd → wt (S.maskOneDef cd none) ≤ N)
    (h1 : card α1 + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (α1 × E) + (x + 1) * w ≤ Z) (h4 : card (α1 × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card fn298 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (fn103 : ∀ X : Fin 4 × Grid x w → F, (∀ t, nrm D (S.fn212 i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      Struct6 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.fn212 i (Q t) fun b v r => X (v, e (b, r))) : ExistsFinAdd D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (α1 × eqGtOneSubWindowInd ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (one_one i φ).IsValid D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (one_one i φ).Le V := fun _ => hφ
  have oneVarsVariable : S.Struct59 (one_one i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have h6 : ∀ c v, @fn163 (one_one i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @aux523 (one_one i φ) _ _ _ _ (ImpImp4.pow_mul_card_add (V := one_one i φ) oneVarsVariable hw h1 h2 h3 h4 hσ c v) hs
  have h8 : ∀ b, @fn163 (one_one i φ) _ s fun X : Fin 4 × Grid x w → F =>
      S.fn212 i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := one_one i φ
    refine aux523 (add_eq_gt_elim (ImpImp4.card_eqGt_add_mul (ι := Unit ⊕ Fin 4 × Grid x w) oneVarsVariable (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => Unary.aux45 _) 0) (le_trans ?_ hs)
    have a1 : (card fn298 + 1) * Z * 1 ≤ (card fn298 + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card fn298 + 2) h1
    rw [Fintype.card_prod α1 eqGtOneSubWindowInd]
    nlinarith [Nat.zero_le (card fn298 * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have n746359 := fun c v y => @fn163.nrm_le2 (one_one i φ) _ _ _ _ _ _ (h6 c v) ok y
  have h9 := fun b y => @fn163.nrm_le2 (one_one i φ) _ _ _ _ _ _ (h8 b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.fn212 i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => aux523 ((h6 c v).lift' le) hs', fun b => aux523 ((h8 b).lift' le) hs',
    fun c v y => ⟨@fn163.f670928 (one_one i φ) _ _ _ _ _ _ (h6 c v) ok y, (n746359 c v y).trans up⟩, fun b y => (h9 b y).trans up,
    fun _ _ _ _ _ _ => ImpImp4.eq579, fun _ _ _ => ImpImp4.inr_eq_zero hm, fun X => ?_⟩
  have key : elimSumFin (S.ring i (Q none) q e) (fun b X => S.fn212 i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.fn212 i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [ImpImp4.prod_ring_elim_eq hw hm hN X, rfl]
  rw [key]
  refine fn103 X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (nrm_elimSum_none_le _ n746359 X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (h9 b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma aux12 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * dimOf w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [dimOf, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma le_mul_pow_mul_and {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have h6 : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have zeroDefGe : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have x2 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have x5 := Nat.mul_le_mul_right m zeroDefGe
  have x3 := Nat.div_mul_le_self w (12 * n)
  have x4 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma mul_div_add_mul_le_mul_and {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have x5 := Nat.mul_le_mul_left C h2
  have falseTrueDef := Nat.mul_le_mul_left C' h2
  have addMul2 := Nat.mul_le_mul_right w hC
  have x6 := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma add_mul_add_one_mul_add_mul {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem absLe_mul_add_mul {x C C' β n b J K : ℕ} {B : Struct4 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, ExistsImpFin (NS3 := fun _ => Fin (2 ^ n)) fn192 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (tendstoAtTop : card (finOptionFin J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, AbsLeAddMulAnd x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, fn232, x5, fn233⟩ := aux304 (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (finOptionFin J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using tendstoAtTop)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → finOptionFin J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.eqEq10 enc dec).struct_of_exists_fin (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [ImpImp4.eqEq10]
      split_ifs
      exacts [fn233 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := aux12 x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ Grid x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨field7, x2, κ, x3, x4⟩ := le_mul_pow_mul_and hb hn hm hw hx
  have powMulField : x' * m * n = x' * w := by rw [hm]; ring
  have mul_le_add5 : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have h6 : card (Fin (x' * m) × fn291 n) = 6 * (x' * w) := by simp [← powMulField]; ring
  have h8 : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine existsFin6 (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * dimOf w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (ElimLeEq κ) e field7 (by simpa using x3) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [h6, add_mul x']; omega)
    (by rw [h6]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (add_mul_add_one_mul_add_mul hx field7 (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [ImpImp4.maskOne_eq_sum_mask, ImpImp4.maskOne_eq_sum_mask, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => fn232 _).trans_eq (by simp [powMulField])
  · have h' : Pred27 κ none fun c => dec (cd c) := (elimLe_eq_gt_elimEq ..).1 (by simpa only [ImpImp4.EqGtFlag, ImpImp4.eqEq10, sf] using h)
    rw [ImpImp4.maskOne_eq_sum_mask]
    refine (sum_le_sum fun c _ => x5 (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (abs_isRight_le_mul h')).trans_eq (by ring)
  have key : ∀ t, (S.eqEq10 enc dec).fn212 i (ElimLeEq κ t) (fun c v r => X (v, e (c, r))) = B.fn212 ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => eq41 n fun r => X (v, e (c, r))) t := fun t => by
    rw [ImpImp4.eqEq_eq11 _ hd]
    simp only [ImpImp4.fn212, Struct4.fn212, st, ImpImp4.EqGtFlag, sf, elimLe_eq_gt_elimEq]
  simp only [key] at h ⊢
  have h9 : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, powMulField]
    exact Nat.mul_le_mul_left _ mul_le_add5
  obtain ⟨c1, c2⟩ := mul_div_add_mul_le_mul_and hC hC' x2 x4 h9
  convert struct51 hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(eq41 n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end NSAnd2
end
end CoreLib.Counting
