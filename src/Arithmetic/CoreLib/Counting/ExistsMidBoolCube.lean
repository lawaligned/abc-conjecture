module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.SumIndicEq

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

variable {ι κ κ' : Type} {T : ℕ}

def fn153 [Val] (Struct60 : Frame) (i c : ℕ) (p : F670928AddEq) [Fintype ι] (f : (BoolCube T → ι → F) → GroupRing)
    (g : (BoolCube T → κ → F) → GroupRing) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BoolCube T → ι ⊕ A → F) → GroupRing) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    ExistsFintypeUnitEq p.s p.α L ∧ (∀ x, nrm Struct60.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ SupportedBetween 0 (i + p.f670928) (L x)) ∧ (∀ k, Unary (r · k)) ∧
    ∀ h, FintypeImpGroupRing Struct60 h i p.f670928 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : BoolCube T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma unary_eq_gt2 {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : Unary φ) (hr : ∀ k, Unary (r · k)) :
    Unary fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma card_boolCube_imp_le {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (BoolCube T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (BoolCube T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_nrm_le_pow_add_mul_pow {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BoolCube T → A → F) → GroupRing}
    (hw : ∀ u, nrm D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, nrm D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_nrm_le_pow (card_boolCube_imp_le h) hw

private lemma pow_mul_pow_le_pow_mul_pow {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma FintypeImpGroupRing.fintypeImp_struct_unit_eq {Struct60 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → GroupRing} (H : FintypeImpGroupRing Struct60 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → GroupRing)
    (r : Z' → A → Z) (he : ∀ z y, SupportedBetween 0 i (M z y)) (hn : ∀ z, ∑ y, nrm Struct60.D (M z y) ≤ 2 ^ m) :
    FintypeImpGroupRing Struct60 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.mul_one_mul (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).fintypeImp_struct_eq_gt_eq_gt
    (Equiv.punitProd Unit).symm

private lemma Box.aux521 [Val] [Fintype ι] {Struct60 : Frame} {h i : ℕ} {p q : F670928AddEq} {f : (BoolCube T → ι → F) → GroupRing}
    (H : Box Struct60 h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box Struct60 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, x2, h6⟩ := e
  refine ⟨S, _, B, hS.trans h6, hB.mono e2 x2 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_mul_pow_le_pow_mul_pow e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {Struct60 : Frame} {i c c' s α a : ℕ} {p q : F670928AddEq}
  {f : (BoolCube T → ι → F) → GroupRing} {g : (BoolCube T → κ → F) → GroupRing} {k : (BoolCube T → κ' → F) → GroupRing}
lemma fn153.mono (H : fn153 Struct60 i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h : p.Le q) : fn153 Struct60 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, x2, h6⟩ := h
  exact ⟨A, _, L, r, hA.trans h6, hL.mono e2 x2 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_mul_pow_le_pow_mul_pow e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma fn153.ofData (H : ExistsFintypeBoolCubeImpGroupRing s α a f g) : fn153 Struct60 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, ExistsFintypeBoolCube.lift' (V := Val.fn283) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).nrm_le2, (hs x).f670928⟩, hr,
    fun h => (FintypeImpGroupRing.aux37 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma fn153.trans (H : fn153 Struct60 i c p f g) (H' : fn153 Struct60 (i + p.f670928) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    fn153 Struct60 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have h8 z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have h9 z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, h8, Sum.elim_inr]
  have h10 : ∀ j, Unary (snd · j) := by
    rintro (j | j)
    exacts [(hr j).eq_gt_eq_gt2 _, .aux45 _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.eq_gt_eq_gt2 _).mul (hL'.comp snd h10), fun x => ⟨?_, ?_⟩, fun j => unary_eq_gt2 (hr' j) h10, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (nrm_mul_le_pow_add (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show SupportedBetween 0 (i + (p.f670928 + q.f670928)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).fintypeImp_struct_unit_eq
      (fun (z : BoolCube T → ι → F) (u : BoolCube T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_nrm_le_pow_add_mul_pow hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [eq_gt_elim, h8, h9, mul_sum, mul_assoc]

lemma fn153.both (H : fn153 Struct60 i c p f g) (hk : ∀ x, ExistsSignTypeEq (k x)) : fn153 Struct60 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have h8 z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.eq_gt_eq_gt2 _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.aux45 _, (hr j).eq_gt_eq_gt2 _]
  · have field38 := FintypeImpGroupRing.fintypeImp_struct_unit_eq (c := c) (m := 0) (hR h)
      (fun (z : BoolCube T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).f670928) fun z => by simpa using (hk _).nrm_le2
    refine field38.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [Counting.both, Fintype.sum_unique]
    · simp only [Counting.both, Fintype.sum_unique, h8, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma existsFintype_card_mul_card_mul_pow_add (𝓛 : Struct67) (Φ : (BoolCube 𝓛.T → 𝓛.fn293 × 𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) :
    ExistsFintypeBoolCubeImpGroupRing (card 𝓛.fn293 * card 𝓛.fn290 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.fn293 * card 𝓛.fn290 * 2 ^ (𝓛.l + 1)) (𝓛.fn237 Φ)
      (both (eqGtEqBoolCube (J := 𝓛.abbrev2) (finAbbrevEq := 𝓛.finAbbrevEq) (Kv := BoolCube (𝓛.l + 1))) Φ) := by
  let A := (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1)
  have hA : card A = card 𝓛.fn293 * card 𝓛.fn290 * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, indic (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.elimEqGt5 (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => ExistsSignTypeEq.aux5 fun g => ExistsSignTypeEq.indic _, ?_, fun x => ?_⟩
  · let _ := Val.fn283
    have v (j : 𝓛.Pred36 ⊕ A) : Unary fun x : 𝓛.Pred36 ⊕ A → F => x j := .aux45 j
    exact ExistsFintypeBoolCube.loc2 (aux523 (card_mul_eq_gt fun a : A => one_eq_gt_indic (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .aux45 _
  · simp only [Struct67.fn237, both, eqGtEqBoolCube, prod_indic_eq_indic, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def ExistsMidBoolCube [Val] (Struct60 : Frame) (𝓛 : Struct67) (E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) (h i₁ k₁ c m i₂ r : ℕ) (p : F670928AddEq) : Prop :=
  ∃ mid : (BoolCube 𝓛.T → 𝓛.Pred36 → F) → GroupRing,
    FintypeImpGroupRing Struct60 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.fn237 (prodEqGtStructureImpSrc E) z) (fun z _ _ => mid z) ∧
    (∀ x, nrm Struct60.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ SupportedBetween 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box Struct60 h i p mid

theorem existsMid_struct_f670928_add [Val] {Struct60 : Frame} {𝓛 : Struct67} {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} [Fintype κ] {g : (BoolCube 𝓛.T → κ → F) → GroupRing}
    {h i₁ c i₂ r : ℕ} {p q : F670928AddEq} (H : fn153 Struct60 i₁ c p (𝓛.fn237 (prodEqGtStructureImpSrc E)) g) (hg : ∀ x, ExistsSignTypeEq (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box Struct60 h i q g) :
    ExistsMidBoolCube Struct60 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(nrm_sum_mem_le _ _).trans (sum_nrm_le_pow_add_mul_pow hA fun u => ?_), SupportedBetween.aux16 fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact nrm_mul_le_nrm.trans ((mul_le_of_le_one_right (zero_le_nrm _ _) (hg _).nrm_le2).trans (hn _).1)
  · exact (hn _).2.mul (hg _).f670928
  let own (x : (𝓛.Pred36 ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.Pred36 ⊕ A) : F := x (j.map .inl id)
  have h8 z a b u g : own (Sum.elim (fn251 (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.add_sumPrimes_eqInl_add (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).eq_gt_eq_gt2 _) (hL.eq_gt_eq_gt2 _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (FintypeImpGroupRing.aux37 _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).aux521 (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [h8, indic_eq_one (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma existsFintype_zero_prodEq_eq {Q boolCubeAddOneDefEqGt : Type} [Fintype Q] {t : ℕ} (E : (boolCubeAddOneDefEqGt → F) → GroupRing) :
    ExistsFintypeBoolCubeImpGroupRing 0 0 0 (prodEqGtStructureImpSrc (T := T) (J := Q × BoolCube t) E)
      (prodEqGtStructureImpSrc (J := Q) fun x : BoolCube t × boolCubeAddOneDefEqGt → F => ∏ g, E fun k => x (g, k)) := by
  convert ExistsFintypeBoolCubeImpGroupRing.comp (T := T) (g := prodEqGtStructureImpSrc (J := Q) fun x : BoolCube t × boolCubeAddOneDefEqGt → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × BoolCube t) × boolCubeAddOneDefEqGt → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .aux45 _) using 2 with x
  simp only [prodEqGtStructureImpSrc, Fintype.prod_prod_type]

end
end CoreLib.Counting
