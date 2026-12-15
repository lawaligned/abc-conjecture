module

public import Arithmetic.CoreLib.Counting.EqGtOneEqSome
public import Arithmetic.CoreLib.Counting.ZeroLtCardAndMulCardLe

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ field53 km σ₁ arg69 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : ImpFintypeBase l} {v4 : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev oneZeroRefl (h : PredProdEqLemma 𝓜 v4) (D₀ field53 z : ℕ) [Fact (2 ≤ z)] (P : FrameDefFintype) (p : AbbrevTriEq) (km σ₁ arg69 : ℕ) {fn286 : Type}
    [Fintype fn286] (f : (fn286 → Term l) → GroupRing) : FintypeZeroFinFintype :=
  ⟨eqTermPred h D₀ field53, fn286, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, arg69, f⟩

def fn140.fn76 {A : Type} (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (arg : C → A → BoolCube T × (Pl ⊕ U)) (φ : C → (A → F) → GroupRing)
    (t₀ : A) : fn140 C A Pl U → Bool → (Option A → Term l) → GroupRing
  | .inl c, false => fun a => indic (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma fn140.prod_one_eq_indic {A : Type} [Fintype A] (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (arg : C → A → BoolCube T × (Pl ⊕ U))
    (φ : C → (A → F) → GroupRing) (t₀ : A) (a : fn140 C A Pl U × BoolCube T' → Option A → Term l) :
    ∏ v, ∏ b, fn140.fn76 ε arg φ t₀ v.1 b (a v) = indic (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, fn140.fn76, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_indic_eq_indic]
  rw [mul_comm]
  exact congrArg (· * _) (indic_eq_indic ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_eq_add : card (@fn294 v4) = v4.a + 3 := by simp [add_comm]

lemma imp_oneZero_field_zero (h : PredProdEqLemma 𝓜 v4) (hm : 2 * 2 ^ l ≤ field53) (ha : v4.a + 3 ≤ z) {P : FrameDefFintype} {p : AbbrevTriEq}
    (hV : v4.IsValid D₀ 0 P.i₀) (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (arg : C → @fn294 v4 → BoolCube T × (Pl ⊕ U))
    (rel : C → @finImpSignType v4) {f : (BoolCube T → Pl → F) → GroupRing}
    (hf : ∀ x, f x = ∑ u : BoolCube T → U → F, ∏ g, ∏ c, @finImpSignType.ev v4 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (fn140 C (@fn294 v4) Pl U)} {ρ : Equiv.Perm (@fn294 v4)} (s1 : ∀ p, fn140.fn154 arg (σ p) = fn140.fn154 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, fn140.fn154 arg q = fn140.fn154 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (abbrevDivNotEq : (Empty → F) → Prop)
    {f' : (Pl × BoolCube T' → Term l) → GroupRing} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    Imp4 (oneZeroRefl h D₀ field53 z P p km σ₁ arg69 f') 0 (card (fn140 C (@fn294 v4) Pl U × BoolCube T') * (v4.a + 6)) abbrevDivNotEq (fun _ => f')
      fun _ (a : fn140 C (@fn294 v4) Pl U × BoolCube T' → Option (@fn294 v4) → Term l) =>
        indic ((∀ p g, a (p, g) none = a (σ p, g + (fn140.offPart ε arg p - fn140.offPart ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (fn140.fn132 ρ p, g) (some r)) := by
  have mulDefEqFieldSub := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => fn140.eqGt4 v i, fun v b _ => fn140.fn76 ε arg (fun c => @finImpSignType.ev v4 (rel c))
    (.inl 0) v.1 b, by simp [Struct51.fn65]; omega, by simp [Struct51.fn65]; omega,
    fun _ _ => (Alg.const _).mono (by simp [Struct51.fn65]) zero_le, fun _ _ => (Alg.const _).mono (by simp [Struct51.fn65]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => fn140.eqGt_one_eq_some o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact EqOneOr.eq h ..
    · simp only [fn140.fn76]
      split_ifs
      exacts [EqOneOr.eq35 h hV hm (rel c.1) some _, EqOneOr.one_one]
    all_goals exact EqOneOr.one_one
  · refine (sum_le_card_nsmul _ _ (card (Option (@fn294 v4)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_eq_add, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← fn140.prod_eq_gt_arg ε arg x (fun c => @finImpSignType.ev v4 (rel c)) (.inl 0)]
    refine (fn140.sum_eq_sum10 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @finImpSignType.ev v4 (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_indic_eq_indic, fn140.prod_one_eq_indic, ← mul_assoc, mul_right_comm, indic_mul_indic_eq_indic_and, indic_mul_indic_eq_indic_and]
    exact congrArg (· * _) (indic_eq_indic ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma card_le_mul_card {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (fn140 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem field113 (h : PredProdEqLemma 𝓜 v4) (hm : 2 * 2 ^ l ≤ field53) (ha : v4.a + 3 ≤ z) {P : FrameDefFintype} {p : AbbrevTriEq}
    (hV : v4.IsValid D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BoolCube T → Pl → F) → GroupRing} (hf : @field30 v4 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((v4.a + 3) ^ 2 * y * 2 ^ T'))) :
    ExistsFintypeNonempty (oneZeroRefl h D₀ field53 z P p km σ₁ arg69 fun x : Pl × BoolCube T' → Term l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (v4.a + 3) (2 * (v4.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := eq_of_exists_perm2 (fn140.fn154 arg)
  obtain ⟨ρ, r2⟩ := eq566 (@fn294 v4)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = v4.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @fn294 v4 := (Fintype.equivFinOfCardEq (card_eq_add.trans hα.symm)).symm
  have hY : card (fn140 C (@fn294 v4) Pl U) ≤ 2 * α * y := by
    simpa only [card_eq_add, hα] using card_le_mul_card (A := @fn294 v4) (card_eq_add ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (fn140 C (@fn294 v4) Pl U × BoolCube T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := imp_oneZero_field_zero (km := km) (σ₁ := σ₁) (arg69 := arg69) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (And3 σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (fn140 C (@fn294 v4) Pl U × BoolCube T') = x2 at hX hS
  have hB' : card D * (x2 * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have h6 : 4 * (x2 * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (fn140 C (@fn294 v4) Pl U × BoolCube T') := fun b => Equiv.prodShear (cond b (fn140.fn132 ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (fn140.offPart ε arg p - fn140.offPart ε arg (σ p)))
  let cell : Bool → Fin z → Option (@fn294 v4) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (x2 * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    mem_centralizerRange_iff_exists.2 ⟨_, fun p => cond (β k) 0 (fn140.offPart ε arg p - fn140.offPart ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@fn294 v4), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, EqSomeImpLeOne.aux37 _, (hS.mono le_rfl ?_).congr fun ω a => indic_eq_indic ?_, fun _ _ => AlgPowAdd.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (x2 * v4.a)]
  · nlinarith [Nat.zero_le (x2 * v4.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (x2 * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end CoreLib.Counting.NSAux
