module

public import Arithmetic.CoreLib.Counting.ZeroLtCardAndMulCardLe
public import Arithmetic.CoreLib.Counting.ExistsTermImpBool
public import Arithmetic.CoreLib.Counting.NrmLeNrm
import Arithmetic.CoreLib.Counting.OneZeroRefl
import Arithmetic.CoreLib.Counting.ExistsFintypePow
import Arithmetic.CoreLib.Counting.Lemmas14

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def ExistsFintypeImpOptionBool {l} (𝓜 : ImpFintypeBase l) (P : FrameDefFintype) (k σ₁ a I n : ℕ) {fn286 : Type} [Fintype fn286] (f : (fn286 → Term l) → GroupRing) : Prop :=
  ∃ (R X Λ C optionBoolOption : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype optionBoolOption)
    (st : X → Λ → (R → F) → Option (Option (fn286 ⊕ optionBoolOption × Bool))) (op : X → C → (R → F) → (Λ → Term l) → GroupRing)
    (fn225 : R → Option (ℕ × Bool)) (V : (R → F) → (fn286 → Term l) → GroupRing), EqSomeImpLeOne P k f fn225 V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card optionBoolOption ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, ExistsFintypeImpDecImp (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, ExistsFintypeImpDecImp (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.Pred7 Λ (op v c κ)) ∧
    (∀ κ, And3 σ₁ fn225 κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : optionBoolOption → Term l, indic (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → Term l, indic (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (v4 V : Val) (D i₀ l s I : ℕ) (p : AbbrevTriEq), 0 < D → v4.Le V → v4.IsValid D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → v4.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @ExistsTermExistsBool V D j p l s ∧ @ExistsTermImpBool V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : ImpFintypeBase l, card 𝓜.fn298 ≤ card (@finImpSignType v4) + a * I ∧ (∀ k, card (𝓜.fn294 k) ≤ v4.a + a) ∧
      (∀ k, @BoolCubeImpEqGtEq V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (Pl : Type) [Fintype Pl] (P : FrameDefFintype), 1 ≤ y →
        card Pl ≤ y → n = (v4.a + 3) ^ 2 * y * 2 ^ T' → (v4.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.Struct60.D → P.i₀ = i₀ → P.Struct60.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Struct60.s ≤ P.h →
        p.Struct11 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BoolCube T → Pl → F) → GroupRing, @field30 v4 _ _ y f → ExistsFintypeImpOptionBool 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × BoolCube T' → Term l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma eqSome_add {p : FrameDefFintype} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → GroupRing}
    {fn225 : R → Option (ℕ × Bool)} {V : (R → F) → X → GroupRing} (H : EqSomeImpLeOne p k f fn225 V) (he : ∀ κ x, SupportedBetween 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.Struct60.Flat p.i₀ (p.i₀ + (k + k')) p.h) : EqSomeImpLeOne p (k + k') f fn225 V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).aux32 hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma existsFintype_add {l D₀ field53 z k k' km σ₁ arg69 nR N K x2 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : ImpFintypeBase l} {v4 : Val}
    {h : PredProdEqLemma 𝓜 v4} {fn286 D : Type} [Fintype fn286] [Fintype D] {Γ : Struct51 (Fin z) z} {P : FrameDefFintype} {p : AbbrevTriEq}
    {f : (fn286 → Term l) → GroupRing}
    (H : ExistsFintypeNonempty ⟨eqTermPred h D₀ field53, fn286, z, Γ, P, p, k, km, σ₁, arg69, f⟩ 0 D nR N K x2 s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.Struct60.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (h9 : 2 * B' ≤ a * n) : ExistsFintypeImpOptionBool 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, fn225, V, a2, hR, ⟨C, _, st, op, mulPowLe2, mulPow2, cardFinPowLePow, addMulAddFieldAdd, fieldLePow, x3, x4, x5⟩,
    a3, -, h6⟩, h8⟩ := H
  dsimp only at *
  have c0 : Γ.fn65 0 = Γ.S + 1 := by simp [Struct51.fn65]
  have h10 : Γ.fn65 0 ≤ 2 ^ (a * I) := by omega
  have falseTrueDef : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, And3 σ₁ fn225 κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    pow_mul_sum_le (h6 κ hκ) (by exact_mod_cast h8)
  have he : ∀ κ x, SupportedBetween 0 (P.i₀ + k) (V κ x) := fun κ x => x5 κ x ▸ SupportedBetween.aux16 fun a _ =>
    (SupportedBetween.aux5 fun v _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun j _ => (fieldLePow v j κ).2.1 _)).mul (ExistsSignTypeEq.indic _).f670928
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => NSCondInvOne.elimEqGtMapInl π (m · · κ) (st · · κ) v i,
    fun v j κ => NSCondInvOne.elimEqGt16 π cl (m · · κ) (op · · κ) v j, fn225, V, eqSome_add hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => NSCondInvOne.elimEq_one_eq_some_inl _ _ _ (x4 κ o), fun κ t => NSCondInvOne.exists_bool_fin_elimEq .., fun κ x => (x5 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(Alg.map (cardFinPowLePow v i) (Option.map (·.map Sum.inl))).existsFintype_pow h10 h10,
      (Alg.map (a3 ..) (NSCondInvOne.ltSomeInr π fn286 v i)).existsFintype_pow falseTrueDef h10]
  · rintro v (i | i)
    exacts [(Alg.map (addMulAddFieldAdd v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).existsFintype_pow h10 h10,
      (Alg.map (a3 ..) (NSCondInvOne.ltEqGt cl (Term l) i)).existsFintype_pow falseTrueDef h10]
  · rintro v (i | i) κ
    · exact ((fieldLePow v i κ).eq_gt_eq_gt2 fun j => some (Sum.inl j)).1
    · simp only [NSCondInvOne.elimEqGt16, NSCondInvOne.ltEqGt, Sum.elim_inr]
      split_ifs
      exacts [(EqOneOr.eq (D := D₀) (field53 := field53) (i := 0) h ..).1, .inl rfl]
  · have x6 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have h11 := NSCondInvOne.mul_le6 π cl (m · · κ) (st · · κ) (op · · κ)
    have x7 := x3 κ hκ
    rw [← o097893_eq, ← o097893_eq]
    exact h11.trans (by omega)
  · rw [← o097893_eq]
    refine (Nat.mul_le_mul_left _ (NSCondInvOne.o097893_eq_gt_exists π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans h9
  · exact NSCondInvOne.value2 π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma eqGt21 {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : FintypeZeroIsValidImp hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : ImpFintypeBase l} {v4 : Val} (hM : PredProdEqLemma 𝓜 v4) {p : AbbrevTriEq} {P : FrameDefFintype}
    (hV : v4.IsValid P.Struct60.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : v4.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (eqTermPred hM P.Struct60.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (v4.a + 3) ^ 2 * y * 2 ^ T') (hT : (v4.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.Struct60.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Struct60.s ≤ P.h)
    (hp : p.Struct11 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (BoolCube T → Pl → F) → GroupRing} (hφ : @field30 v4 _ _ y φ) :
    ExistsFintypeImpOptionBool 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × BoolCube T' → Term l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, Struct23 c (card D) a I z := ⟨_, aux12 hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := le_mul_pow_mul_and a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have inlAbbrevFinPow : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have mulPowLe2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have mulPow2 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.mulLe).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have cardFinPowLePow : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have h9 : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (oneZeroRefl hM P.Struct60.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (h9.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' inlAbbrevFinPow mulPowLe2 mulPow2
    (field113 hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have addMulAddFieldAdd : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [h9] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine existsFintype_add (h := hM) H hF inlAbbrevFinPow cardFinPowLePow ?_ addMulAddFieldAdd ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem one6 (hR : ExistsGeFintype) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BoolCube k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 x2 x3 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 x2 x3
  obtain ⟨a, a1, a2, a3, h6, h8⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (BoolCube k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BoolCube k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun v4 V D₀ i₀ l s I p x4 hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, x5, x6, x7⟩ := of_exists9 fl β ld x4 hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (x5 k).trans (Nat.add_le_add_left h8 _), x6, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ h6
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ x8 rfl hF hc hp φ hφ
  exact eqGt21 hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 x8)⟩) hs hI hα (x7 _ x8) ε hy hP
    hn hT hσ hF hc hp hφ

end
end CoreLib.Counting.NSAux
