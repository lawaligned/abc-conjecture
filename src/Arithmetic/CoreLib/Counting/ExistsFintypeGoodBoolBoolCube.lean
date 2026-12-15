module

public import Arithmetic.CoreLib.Counting.FinBoolCubeAdd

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

namespace ExistsAtTopDiv
variable {𝓛 : Struct67} {x c s α sc n2 : ℕ}

def fn248 (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (g : BoolCube 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : GoodBoolCubeImp 𝓛 x) (MonOneAddDiv : Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 ⊕ Bool × 𝓛.finBoolCubeAbbrev → F) → GroupRing)
    (w : BoolCube 𝓛.T → fn299 𝓛 → F) (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (u : BoolCube 𝓛.T → finAddOneAddOne 𝓛 → F) : GroupRing :=
  indic (P.good (fn248 γ)) * ((P.impImp (fn248 γ)).indicInrInl γ (oneInrDef w) * (P.impImp (fn248 γ)).indicEqOne 0 γ (inlOneCons 0 w) (defImpSrcBoolCube u 0)) *
    (P.impImp (fn248 γ)).indicEqOne 1 γ (inlOneCons 1 w) (defImpSrcBoolCube u (.last _)) *
    ∏ c, MonOneAddDiv c fun g i => fn193 (P.impImp (fn248 γ)) w γ u g (elimEqGtInrInl c i)

def eqInvFunEq (𝓛 : Struct67) : (BoolCube 𝓛.T → finAddOneAddOne 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.boolCubeImpFinAdd) where
  toFun := defImpSrcBoolCube
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma eq_eq_gt (P : GoodBoolCubeImp 𝓛 x) (MonOneAddDiv : Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 ⊕ Bool × 𝓛.finBoolCubeAbbrev → F) → GroupRing)
    (w : BoolCube 𝓛.T → fn299 𝓛 → F) :
    ∑ b : BoolCube 𝓛.T → finBoolCubeAdd 𝓛 ⊕ finAddOneAddOne 𝓛 → F, term P MonOneAddDiv w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.linForm (oneInrDef w) (fun c z a b => MonOneAddDiv c (fn251 z a b)) (inlOneCons 0 w) (inlOneCons 1 w) := by
  rw [@eq_gt_elim Val.fn283]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (eqInvFunEq 𝓛) _ _ fun u => ?_
  simp only [term, eq_gt_elimEq_eq_eqGt_defImp_castSucc]
  rfl

def ExistsFintypeGoodBoolBoolCube (𝓛 : Struct67) (x sc n2 : ℕ) : Prop :=
  @ExistsFintypeBoolCube Val.fn283 _ _ _ sc n2 fun (P : GoodBoolCubeImp 𝓛 x) (y : BoolCube 𝓛.T → Fin 𝓛.k₀ ⊕ field46 𝓛 → F) =>
    indic (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = fn190 (P.impImp fun g k => y g (.inl k)))

lemma eq_iff_inl_eq {p : ImpSrcImp 𝓛} {y : BoolCube 𝓛.T → field46 𝓛 → F} : y = fn190 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.eqGt22 c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.fn68 (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = indic (p.existsSrcOne (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma aux512 (V : Val) : Val.fn283.Le V := fun t => Empty.elim t

variable [V : Val] {MonOneAddDiv : Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 ⊕ Bool × 𝓛.finBoolCubeAbbrev → F) → GroupRing}

lemma existsFintype_card_field_add (hc : ExistsFintypeGoodBoolBoolCube 𝓛 x sc n2) (hn : 𝓛.FintypeExistsBoolCube c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, ExistsFintypeUnitEq s α (MonOneAddDiv c)) :
    ExistsFintypeBoolCube (card (field46 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.field99 + 𝓛.field65) + 2 * (c * card 𝓛.finAddOneFinAbbrev * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (n2 + (𝓛.H + 1) * α)
      fun (P : GoodBoolCubeImp 𝓛 x) (y : BoolCube 𝓛.T → fn299 𝓛 ⊕ finBoolCubeAdd 𝓛 ⊕ finAddOneAddOne 𝓛 → F) => term P MonOneAddDiv (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨x2, mulPowLe2, mulPow2⟩ := groupRing_field_pow_add (𝓛 := 𝓛)
  obtain ⟨x3, l1, field51⟩ := aux499 hn hb 0 0
  obtain ⟨x4, r1, r2⟩ := aux499 hn hb 1 (.last _)
  have eqGt22 := (ExistsFintypeBoolCube.lift' (aux512 V) hc).eq_gt_eq_gt2
    (κ := finBoolVariableDef 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := ExistsFintypeBoolCube.aux5 fun c => ((hB c).eq37 fun _ : GoodBoolCubeImp 𝓛 x => ()).eq_gt_eq_gt2 (elimEqGtInrInl c)
  have eq44 := eqGt22.mul ((ExistsFintypeBoolCube.ofData (fn186.mul (fn186.mul mulPowLe2 l1) r1)).mul cells)
  refine (ExistsFintypeBoolCube.elim eq44 (fun P y => fn190 (P.impImp fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = fn190 (P.impImp fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (fn190 (P.impImp fun g k => y g (.inr (.inl (.inl k)))) g)) =
        fn193 (P.impImp (fn248 fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (fn248 fun g k => y g (.inr (.inl k))) := hg
    rw [indic_eq_one ⟨hg, rfl⟩, indic_eq_one rfl, term, indic_eq_one hg', e, mulPow2, field51 _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [indic_eq_zero hg, zero_mul]
    by_cases h : b = fn190 (P.impImp fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (fn248 fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, indic_eq_zero hg']
      simp only [zero_mul, mul_zero]
    · rw [indic_eq_zero h, zero_mul]

lemma eq_gt_indic_eq_of_existsFintype_mul (𝓛 : Struct67) : ExistsFintypeUnitEq (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.finAddOneFinAbbrev + 𝓛.field65)) 𝓛.T
    fun y : BoolCube 𝓛.T → 𝓛.fn3 ⊕ fn299 𝓛 → F =>
      indic ((fun g k => y g (.inr k)) = fun g (k : fn299 𝓛) => 𝓛.symmOneSymmOneDef (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((ExistsFintypeBoolCube.lift' (aux512 V) (eq_gt_indic_inr_of_existsFintype_mul 𝓛.ε (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) fun _ => True)).eq_gt_eq_gt2
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => indic_eq_indic ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [Struct67.symmOneSymmOneDef] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [Struct67.symmOneSymmOneDef] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma existsFintype_card_add_mul (hc : ExistsFintypeGoodBoolBoolCube 𝓛 x sc n2) (hn : 𝓛.FintypeExistsBoolCube c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, ExistsFintypeUnitEq s α (MonOneAddDiv c)) :
    ExistsFintypeBoolCube (card (fn299 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.finAddOneFinAbbrev + 𝓛.field65) + (card (finBoolCubeAdd 𝓛 ⊕ finAddOneAddOne 𝓛) +
             (card (field46 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.field99 + 𝓛.field65) + 2 * (c * card 𝓛.finAddOneFinAbbrev * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (n2 + (𝓛.H + 1) * α)) fun (P : GoodBoolCubeImp 𝓛 x) (y : BoolCube 𝓛.T → 𝓛.fn3 → F) =>
      P.linForm (fun a => 𝓛.symmOneSymmOneDef y (a.1, .inr a.2)) (fun c z a b => MonOneAddDiv c (fn251 z a b)) (𝓛.fn230 0 y) (𝓛.fn230 1 y) := by
  have fn129 : ExistsFintypeBoolCube _ _ fun (P : GoodBoolCubeImp 𝓛 x) (w : BoolCube 𝓛.T → fn299 𝓛 → F) =>
      P.linForm (oneInrDef w) (fun c z a b => MonOneAddDiv c (fn251 z a b)) (inlOneCons 0 w) (inlOneCons 1 w) :=
    (existsFintype_card_field_add hc hn hb hB).aux16.mono le_rfl le_rfl fun P w => eq_eq_gt P MonOneAddDiv w
  refine ExistsFintypeBoolCube.elim (((eq_gt_indic_eq_of_existsFintype_mul 𝓛).eq37 fun _ => ()).mul (fn129.eq_gt_eq_gt2 (κ := 𝓛.fn3 ⊕ fn299 𝓛) .inr))
    (fun _ y g k => 𝓛.symmOneSymmOneDef y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.symmOneSymmOneDef y (g, k.1) k.2
  · subst h; rfl
  · rw [indic_eq_zero h, zero_mul, zero_mul]

omit V in
lemma pow_mul2 {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (h6 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have h8 : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have h9 : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans h9)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (h6.trans h9)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) h8).trans h7
  have h10 : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma add_field_mul_add (W field65 field70 field99 H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + field65) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + field65) + (field70 + (field99 + field65)) * (L * 2) + (H + 1 + 1) * (W * L) + field99 +
      L * 2 * (field99 + field65) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (field70 + (field99 + field65))) := by
  have := Nat.mul_le_mul_left field99 hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (field65 * L), Nat.zero_le (field70 * L), Nat.zero_le (field99 * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * field65 * L), Nat.zero_le (l * field70 * L), Nat.zero_le (l * field99 * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma mul_pow_add_pow_add_pow (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev + 1) + (c + 1) * (card 𝓛.finAddOneFinAbbrev + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (fn299 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.finAddOneFinAbbrev + 𝓛.field65) + (card (finBoolCubeAdd 𝓛 ⊕ finAddOneAddOne 𝓛) +
        (card (field46 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.field99 + 𝓛.field65) +
        2 * (c * card 𝓛.finAddOneFinAbbrev * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.finAddOneFinAbbrev + (𝓛.l + 2) * card 𝓛.finAbbrevEqFinBool) := by
  have h1 := pow_mul2 (A := (𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev) h5 h6 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := add_field_mul_add (card 𝓛.finAddOneFinAbbrev) 𝓛.field65 𝓛.field70 𝓛.field99 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (fn299 𝓛) = (card 𝓛.finAddOneFinAbbrev + 𝓛.field65) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (finBoolCubeAdd 𝓛 ⊕ finAddOneAddOne 𝓛) = 𝓛.k₀ + (𝓛.field70 + (𝓛.field99 + 𝓛.field65)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.finAddOneFinAbbrev * 2 ^ 𝓛.l) := by simp [pow_succ]
  have h8 : card (field46 𝓛) = (𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev + (card 𝓛.finAddOneFinAbbrev * 𝓛.b + 𝓛.field99) := by simp
  have falseTrueDef : card 𝓛.finAbbrevEqFinBool = 𝓛.field70 + (𝓛.field99 + 𝓛.field65) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, h8, falseTrueDef, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.finAddOneFinAbbrev)]
  omega

omit V in
lemma add_mul_pow_add {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end ExistsAtTopDiv

end
end CoreLib.Counting
