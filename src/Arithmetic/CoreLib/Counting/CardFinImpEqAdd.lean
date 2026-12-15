module

public import Arithmetic.CoreLib.Counting.ElimOneEq
public import Arithmetic.CoreLib.Counting.ExistsLam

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

open NSAux

@[reducible] def Val.eqEq13 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.aux16 (V V' : Val) : Val := ⟨V.a + V'.a, V.field61 ⊕ V'.field61, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.eqEq_struct (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.eqEq13 lo k φ).Struct57 j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.eqEq_isValid_lo' (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.eqEq13 lo k φ).IsValid D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.aux515 : V.Le (V.aux16 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.aux516 : V'.Le (V.aux16 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.Struct57.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.Struct57 j ψ) (h' : V.Le V') : V'.Struct57 j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.IsValid.aux16 (h : V.IsValid D lo hi) (h' : V'.IsValid D lo hi) : (V.aux16 V').IsValid D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.IsValid.mono (h : V.IsValid D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.IsValid D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_finImp_eq_add : card (@finImpSignType V) = 6561 + card V.field61 * (4 * 4 ^ V.a) := by
  have h9 : card SignType = 3 := rfl
  simp [h9]
end

def mulPowDiv (K C C' l : ℕ) : AbbrevTriEq := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * dimOf (2 ^ l)⟩

def ImpImp6 (a e K n₀ : ℕ) : Prop := ∀ (v4 : Val) (D₁ i₀ l I C C' n M γ n2 : ℕ), v4.IsValid D₁ 0 i₀ → 1 ≤ I →
  v4.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@finImpSignType v4) + a * I < 2 ^ n2 →
  ∃ (V : Val) (E : (Pred67 (a * I + 1) M γ n2 l (v4.a + a + 1) ⊕ finPowOne (a * I + 1) M × BoolCube l → F) → GroupRing),
    V.IsValid D₁ 0 (i₀ + e * I) ∧ V.a = v4.a + K * n ∧ card V.field61 ≤ card v4.field61 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, nrm D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((v4.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * dimOf (2 ^ l)))) ∧
      SupportedBetween 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@finImpSignType v4) + a * I + n2 ≤ q → v4.a + a + 1000 ≤ q → l ≤ q →
      @fn163 V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * dimOf (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (Pl : Type) [Fintype Pl] (P : FrameDefFintype) (fn276 : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (v4.a + 3) ^ 2 * y * 2 ^ T' → (v4.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.Struct60.D → P.i₀ = i₀ → P.Struct60.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * dimOf (2 ^ l)) + 3) + P.Struct60.s ≤ P.h →
      (mulPowDiv K C C' l).Struct11 P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ fn276 false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ fn276 true * 2 ^ M →
      ∀ f : (BoolCube T → Pl → F) → GroupRing, @field30 v4 _ _ y f →
        Pred54 P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + n2 + (v4.a + a + 1) * (l + (a * I + 1))) (2 ^ M) fn276 E
          fun x : Pl × BoolCube T' → Term l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma one_le_dimOf (w : ℕ) : 1 ≤ dimOf w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def Imp5 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Struct57 j φ₁ → V.Struct57 j φ₂ →
        @ExistsTermExistsBool V D j (mulPowDiv K C C' l) l (K * 2 ^ l * dimOf (2 ^ l)) ∧
          @ExistsTermImpBool V D j (mulPowDiv K C C' l) l (K * 2 ^ l * dimOf (2 ^ l)) _ _ _ _ _ fl β ld

private lemma add_mul_le4 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma mul_add_le_mul2 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma existsTerm_mulPow_mul_pow {h6 β K C C' n l D j : ℕ} {φ} (h : AbsLeAddMulAnd 4 h6 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (h6 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Struct57 j φ) :
    @ExistsTermExistsBool V D j (mulPowDiv K C C' l) l (K * 2 ^ l * dimOf (2 ^ l)) := by
  have aux22 := h.2 V D j (2 ^ l) 4 hV (add_mul_le4 hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * dimOf (2 ^ l) := Nat.le_mul_of_pos_right _ (one_le_dimOf _)
  refine (existsTerm_mul_add_pow aux22).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (h6 * 2 ^ l * dimOf (2 ^ l) + 2 ^ l) ≤ 1000 * (h6 * 2 ^ l * dimOf (2 ^ l) + 2 ^ l * dimOf (2 ^ l)) := by omega
      _ = 1000 * (h6 + 1) * 2 ^ l * dimOf (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * dimOf (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (mul_add_le_mul2 hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma existsTerm_mulPow_mul_pow_mul_dimOf_pow {k d β ld n3 b K C C' n l D j : ℕ} {g : Fin d → BoolCube k} {φ}
    (h : AbsLeAdd g β ld n3 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < n3) (h1 : n3 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Struct57 j φ) :
    @ExistsTermImpBool V D j (mulPowDiv K C C' l) l (K * 2 ^ l * dimOf (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : n3 * 2 ^ l * dimOf (2 ^ l) ≤ K * 2 ^ l * dimOf (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (add_mul_le4 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using mul_add_le_mul2 (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma imp_eq_and_eq (h₁ : ZeroLtImpExistsOne) {k d β ld h8 b n3 : ℕ} {g : Fin d → BoolCube k} (h0 : 0 < n3)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → n3 * (C + b) ≤ C' → h8 * (C + C') ^ 3 ≤ n → ∃ φ, AbsLeAdd g β ld n3 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ Imp5 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨x2, x3, h6, -, hq⟩ := absLe_of_exists_zero h₁ 4
  have hb : 1 + b ≤ n3 * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, x4, x5, x6, field103⟩ : ∃ K, 160 * (1 + x3) ≤ K ∧ 1000 * (h6 + 1) ≤ K ∧ n3 * (1 + b) ≤ K ∧ 16 + n3 ≤ K :=
    ⟨160 * (1 + x3) + 1000 * (h6 + 1) + n3 * (1 + b) + (16 + n3), by omega, by omega, by omega, by omega⟩
  refine ⟨K, x2 + h8, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((mul_add_le_mul2 hC x4).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((mul_add_le_mul2 hC x6).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (add_mul_le4 hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (add_mul_le4 hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨existsTerm_mulPow_mul_pow q hC x4 x5 hl hK hD V v₁, existsTerm_mulPow_mul_pow_mul_dimOf_pow r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + n3 * n ≤ (16 + n3) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ field103

private lemma struct_and_struct {v4 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : v4.IsValid D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.IsValid D 0 (i₀ + m) ∧ V.a = v4.a + A ∧ card V.field61 ≤ card v4.field61 + 2 * m ∧ v4.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.Struct57 j φ₁ ∧ V.Struct57 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.eqEq13 i₀ m φ₁).aux16 (Val.eqEq13 i₀ m φ₂)).aux16 pad
  refine ⟨v4.aux16 new, ?_, ?_, ?_, Val.aux515, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).aux16
      (((Val.eqEq_isValid_lo' h₁ zero_le le_rfl).aux16 (Val.eqEq_isValid_lo' h₂ zero_le le_rfl)).aux16 fun t => t.elim)
  · show v4.a + (a₁ + a₂ + (A - (a₁ + a₂))) = v4.a + A
    omega
  · show card (v4.field61 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.eqEq_struct l r).mono Val.aux515).mono Val.aux515).mono Val.aux516
  · exact (((Val.eqEq_struct l r).mono Val.aux516).mono Val.aux515).mono Val.aux516

private lemma injective_and_ne_zero {A : Type} [Fintype A] {n2 : ℕ} (h : card A < 2 ^ n2) :
    ∃ cd : A → Fin n2 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := none_eq_zero (A := A) (K := Fin n2) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma impImp2 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : Imp5 fl β ld K n₀) (hc : Core a e fl β ld) : ImpImp6 a e K n₀ := by
  intro v4 D i₀ l I C C' n M γ n2 hV hI hα hC hC' hn hl x2 hD hγ hγ' hM x3
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, x4⟩ := hT D l C C' n hC hC' hn hl x2 hD
  obtain ⟨V, ok, arity, aux230, le, struct3⟩ := struct_and_struct (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have zeroLt4 : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * dimOf (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (one_le_dimOf _))
  obtain ⟨𝓜, kinds, args, Sec65, eqGt21⟩ := hc v4 V D i₀ l _ I (mulPowDiv K C C' l) zeroLt4 le hV hs hI hα
    fun j l r => x4 V j (struct3 j l r).1 (struct3 j l r).2
  obtain ⟨cd, inj, nz⟩ := injective_and_ne_zero (kinds.trans_lt x3)
  have em : ∀ k, 𝓜.fn294 k ↪ Fin (v4.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, prodIndicFin em cd (a * I + 1) M γ, ok, arity, aux230, prodIndic_zero_eq_one em cd nz, nrm_prodIndic_le_pow em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => add_one_mul_pow_mul_pow_prodIndic em cd Sec65 hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨fn163.nrm_le2 (Sec65 k) ok fun p => x p.1 p.2, fn163.f670928 (Sec65 k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P fn276 oneLe2 hPl hn₁ hT' hσ x5 hi flat le_mul_pow_mul_and struct_divTo_eqEq_eq x6 x7 f hf
  refine field24 em inj nz (eqGt21 T' T y n₁ σ₁ ε Pl P oneLe2 hPl hn₁ hT' hσ x5 hi flat (le_trans ?_ le_mul_pow_mul_and) struct_divTo_eqEq_eq f hf)
    rfl hγ hγ' hM fn276 (by simpa using x6) x7
  have : 2 ^ l + 2 * (K * 2 ^ l * dimOf (2 ^ l)) + (mulPowDiv K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * dimOf (2 ^ l)) + 3 := by
    simp only [mulPowDiv]; omega
  gcongr

theorem heightFn (h₁ : ZeroLtImpExistsOne) (h₂ : ExistsGeExists) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ ImpImp6 a e K n₀ := by
  obtain ⟨K₀, imp_bool_fin_imp⟩ := absLe_of_exists_ge h₂
  obtain ⟨ν, k₀, x2⟩ := one6 (aux121 existsLam) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, x3, x4, h8, b, n3, x5, hr⟩ := imp_bool_fin_imp ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := x2 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) x3 (by simpa using x4)
  obtain ⟨K, n₀, K1, hT⟩ := imp_eq_and_eq h₁ x5 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, impImp2 K1 hT hc⟩

end
end CoreLib.Counting
