module

public import Arithmetic.CoreLib.Counting.InlTrueEqOneAnd
public import Arithmetic.CoreLib.Counting.Lemmas9
public import Arithmetic.CoreLib.Counting.Lemmas3
import Arithmetic.CoreLib.Counting.EqGtInl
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

structure F670928AddEq where
  f670928 : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add F670928AddEq := ⟨fun p q => ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def F670928AddEq.Le (p q : F670928AddEq) : Prop := p.f670928 ≤ q.f670928 ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def fn251 {S : Type} (z : BoolCube T → ι → F) (a b : BoolCube T → S → F) : BoolCube T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (Struct60 : Frame) (h i : ℕ) (p : F670928AddEq) [Fintype ι] (f : (BoolCube T → ι → F) → GroupRing) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (BoolCube T → ι ⊕ Bool × S → F) → GroupRing), card S ≤ p.S ∧ ExistsFintypeUnitEq p.s p.α B ∧
    (∀ x, nrm Struct60.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ SupportedBetween 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Struct60.s ≤ h →
      FintypeImpGroupRing Struct60 h i p.f670928 c (fun z (a b : BoolCube T → S → F) => f z * indic (a = b)) fun z a b => B (fn251 z a b)

def ExistsFintypeBoolCubeImpGroupRing (s α a : ℕ) (f : (BoolCube T → ι → F) → GroupRing) (g : (BoolCube T → κ → F) → GroupRing) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BoolCube T → ι ⊕ A → F) → GroupRing) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @ExistsFintypeUnitEq Val.fn283 _ _ s α L ∧ (∀ x, ExistsSignTypeEq (L x)) ∧ (∀ k, Unary (r · k)) ∧
    ∀ x, f x = ∑ u : BoolCube T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def prodEqGtEq {Q J finAbbrevEq Kv : Type} [Fintype Q] (x : BoolCube T → Q × J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) : GroupRing :=
  ∏ g, ∏ q, eqGt12 fun p => x g (q, p)
def prodDeductionEq {Q J finAbbrevEq Kv : Type} [Fintype Q] (x : BoolCube T → Q × J × (finAbbrevEq ⊕ Kv) → F) : GroupRing :=
  ∏ g, ∏ q, Deduction fun p => x g (q, p)
def eqGtEqBoolCube {J finAbbrevEq Kv : Type} (x : BoolCube T → J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) : GroupRing :=
  eqGt12 (J := BoolCube T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (BoolCube T → ι → F) → GroupRing) (g : (BoolCube T → κ → F) → GroupRing) (x : BoolCube T → ι ⊕ κ → F) : GroupRing :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (Struct60 : Frame) (T h i : ℕ) (p : F670928AddEq)
def FintypeCardLe8 (W N τ v : ℕ) : Prop := ∀ (Q J finAbbrevEq Kv : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card finAbbrevEq ≤ τ → card Kv ≤ v → Box Struct60 h i p (prodEqGtEq (T := T) (Q := Q) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
def FintypeCardLe9 (W N b : ℕ) : Prop := ∀ (Q J finAbbrevEq Kv : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card finAbbrevEq + card Kv ≤ b → Box Struct60 h i p (prodDeductionEq (T := T) (Q := Q) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
def FintypeCardLe11 (N τ v : ℕ) : Prop := ∀ (J finAbbrevEq Kv : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kv],
  card J ≤ N → card finAbbrevEq ≤ τ → card Kv ≤ v → Box Struct60 h i p (eqGtEqBoolCube (T := T) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
end

def FlatAndLe (V : Val) (Struct60 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  Struct60.Flat i₀ i₁ h ∧ Struct60.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, AbsLeAddMulAnd (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.Struct57 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ Struct60.D

section
variable {s s' α α' a a' : ℕ} {f : (BoolCube T → ι → F) → GroupRing} {g : (BoolCube T → κ → F) → GroupRing} {k : (BoolCube T → κ' → F) → GroupRing}
lemma ExistsFintypeBoolCubeImpGroupRing.mono (H : ExistsFintypeBoolCubeImpGroupRing s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : ExistsFintypeBoolCubeImpGroupRing s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @ExistsFintypeBoolCube.mono Val.fn283 _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma ExistsFintypeBoolCubeImpGroupRing.trans (H : ExistsFintypeBoolCubeImpGroupRing s α a f g) (H' : ExistsFintypeBoolCubeImpGroupRing s' α' a' g k) : ExistsFintypeBoolCubeImpGroupRing (s + s') (α + α') (a + a') f k := by
  let := Val.fn283
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, Unary (φ · j) := by
    rintro (j | j)
    exacts [(hr j).eq_gt_eq_gt2 ρ, .aux45 _]
  have h6 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.eq_gt_eq_gt2 ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => unary_eq_gt3 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', eq_gt_elim, mul_sum, mul_assoc, φ, h6, Sum.elim_inr]
lemma ExistsFintypeBoolCubeImpGroupRing.comp (r : (ι → F) → κ → F) (hr : ∀ j, Unary (r · j)) : ExistsFintypeBoolCubeImpGroupRing 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.fn283
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (ExistsFintypeBoolCube.loc2 eq_gt_one2).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .one_one, fun j => (hr j).eq_gt_eq_gt2 _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {Struct60 : Frame} {h i i₁ : ℕ} {p q : F670928AddEq}
private lemma Box.aux520 (H : Box Struct60 h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box Struct60 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, x2, h8⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans h8, hB.mono e2 x2 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box Struct60 h i p f) (e : p.Le q) (hF : Struct60.Flat i (i + q.f670928) h) : Box Struct60 h i q f := by
  refine Box.aux520 (p := { p with f670928 := q.f670928 }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.aux32 (hF.aux36 (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box Struct60 h i p f) (e : ∀ x, f' x = f x) : Box Struct60 h i p f' := by rwa [funext e]
lemma Box.ofData (H : @ExistsFintypeUnitEq Val.fn283 _ _ s α f) (hf : ∀ x, ExistsSignTypeEq (f x)) : Box Struct60 h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (ExistsFintypeBoolCube.existsFintype7 H).eq_gt_eq_gt2 _,
    fun x => ⟨by simpa using (hf _).nrm_le2, (hf _).f670928⟩, fun c _ =>
      (FintypeImpGroupRing.aux37 _).congr (fun _ _ _ => rfl) fun z a b => by simp [fn251, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def mapInlOmit : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma comp_mapInl_eq_eqGt (z : BoolCube T → ι → F) (a b : BoolCube T → S ⊕ S' → F) (g : BoolCube T) :
    fn251 z a b g ∘ mapInlOmit = fn251 z (eqGtInl _ S S' a).1 (eqGtInl _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma eq_gt_elim_bool (w : BoolCube T → κ → F) (z : BoolCube T → ι → F) (a b : BoolCube T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => fn251 z a b g (.inr (p.1, .inr p.2))) =
      fn251 w (eqGtInl _ S S' a).2 (eqGtInl _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.add_sumPrimes_eqInl_add {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (BoolCube T → (ι ⊕ Bool × S) ⊕ A → F) → GroupRing)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, Unary (r · j)) (hL : ExistsFintypeUnitEq s α L)
    (hn : ∀ x, nrm Struct60.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ SupportedBetween 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + Struct60.s ≤ h → FintypeImpGroupRing Struct60 h i e c (fun z (a b : BoolCube T → S → F) => f z * indic (a = b))
      fun z a b => ∑ u : BoolCube T → A → F, L (fun g => Sum.elim (fn251 z a b g) (u g)) *
        g fun h => r (Sum.elim (fn251 z a b h) (u h))) (H' : Box Struct60 h (i + e) p g) :
    Box Struct60 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, h8, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map mapInlOmit id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, Unary (φ · j) := by
    rintro (j | j)
    exacts [(hr j).eq_gt_eq_gt2 ρ, .aux45 _]
  have h6 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ mapInlOmit) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : BoolCube T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.eq_gt_eq_gt2 ρ).mul (hB.comp φ hφ)).aux16.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (nrm_sum_mem_le _ _).trans ((sum_nrm_le_pow_add_card_mul (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact nrm_mul_le_pow_add (hn _).1 (h8 _).1
    · rw [add_right_comm]
      rfl
  · change SupportedBetween 0 (i + (e + p.f670928)) _
    rw [← add_assoc]
    exact SupportedBetween.aux16 fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (h8 _).2
  change c + (m + card A + p.cm) * 2 ^ T + Struct60.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).aux24 (BoolCube T → S' → F)).fintypeImp_struct_eq_gt_eq_gt (eqGtInl _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).mul_one_mul
    (fun z (a b : BoolCube T → S → F) (u : BoolCube T → A → F) => L fun g => Sum.elim (fn251 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (fn251 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_nrm_le_pow_add_card_mul fun _ => (hn _).1).fintypeImp_struct_eq_gt_eq_gt (eqGtInl _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [indic_eq_groupRing_eq, mul_assoc]
  · simp only [φ, h6, comp_mapInl_eq_eqGt, Sum.elim_inl, eq_gt_elim_bool]
lemma Box.use (H : ExistsFintypeBoolCubeImpGroupRing s α a f g) (H' : Box Struct60 h i p g) : Box Struct60 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have h6 (z : BoolCube T → ι → F) (a b : BoolCube T → Empty → F) (g : BoolCube T) (u : A → F) :
      Sum.elim (fn251 z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.add_sumPrimes_eqInl_add (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).eq_gt_eq_gt2 ρ) ((ExistsFintypeBoolCube.existsFintype7 hL).eq_gt_eq_gt2 ρ)
    (fun x => ⟨by simpa using (hs _).nrm_le2, (hs _).f670928⟩)
    (fun c _ => (FintypeImpGroupRing.aux37 _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').aux520 ?_ (add_comm _ _)
  · simp only [h6, e z, Subsingleton.elim a b, indic_true_eq_one, mul_one]
  · change 0 + p.f670928 ≤ p.f670928 + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box Struct60 h i p f) (H' : Box Struct60 h (i + p.f670928) q g) (hf : ∀ x, ExistsSignTypeEq (f x)) (hg : ∀ x, ExistsSignTypeEq (g x))
    (hF : Struct60.Flat i (i + (p.f670928 + q.f670928)) h) : Box Struct60 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have h6 (z : BoolCube T → ι ⊕ κ → F) (a b : BoolCube T → S → F) (u : BoolCube T → Empty → F) :
      (fun g j => Sum.elim (fn251 z a b g) (u g) (ρ j)) = fn251 (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.add_sumPrimes_eqInl_add (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .aux45 _) (hB.eq_gt_eq_gt2 ρ) (fun x => hn _) (fun c hc => ((hR c hc).aux519 (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').aux520 ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [h6, Fintype.sum_unique]
    rfl
  · change p.f670928 + q.f670928 ≤ p.f670928 + q.f670928 ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.aux24 (H : Box Struct60 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BoolCube T → ι ⊕ Bool × S → F) → GroupRing, ExistsFintypeUnitEq (p.s + card S) p.α B ∧
    (∀ x, nrm Struct60.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ SupportedBetween 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Struct60.s ≤ h →
      FintypeImpGroupRing Struct60 h i p.f670928 c (fun z (a b : BoolCube T → S → F) => f z * indic (a = b)) fun z a b => B (fn251 z a b) := by
  obtain ⟨S₀, _, B, h8, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (h8.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (BoolCube T → S → F) ≃ (BoolCube T → S₀ → F) × (BoolCube T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (eqGtInl _ S₀ R)
  have h6 (z : BoolCube T → ι → F) (a b : BoolCube T → S → F) :
      (fun g j => fn251 z a b g (ρ j)) = fn251 z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * indic ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (ExistsSignTypeEq.indic _).f670928⟩, fun c hc => ?_⟩
  · exact ((hB.eq_gt_eq_gt2 ρ).mul (eq_gt_indic_eq_of_existsFintype_card _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact nrm_mul_le_pow_add (m := 0) (hn _).1 (by simpa using nrm_indic_le_one _)
  · refine (((hR c hc).aux24 (BoolCube T → R → F)).fintypeImp_struct_eq_gt_eq_gt E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, indic_mul_indic_eq_indic_and, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [h6]
      rfl
end

end
end CoreLib.Counting
