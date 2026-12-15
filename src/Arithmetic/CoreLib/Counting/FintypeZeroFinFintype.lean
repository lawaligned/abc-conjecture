module

public import Arithmetic.CoreLib.Counting.FintypeZeroPredImpGroupRing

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

structure FintypeZeroPred where
  W : Type
  [oneLe7 : Fintype W] [addLePow : Zero W]
  Pred7 : ℕ → ∀ Λ : Type, ((Λ → W) → GroupRing) → Prop
  eq_gt_eq_gt2 : ∀ {i Λ Λ' f}, Pred7 i Λ f → ∀ r : Λ → Option Λ', Pred7 i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), Pred7 i Λ fun a => indic (a j = a k)
  fn274 : ∀ {i Λ} (c : GroupRing), c = 0 ∨ c = 1 → Pred7 i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → Pred7 i Λ f → Pred7 i' Λ f
  D : ℕ
  field53 : ℕ
  lw : ℕ
  f670928 : ∀ {i Λ f}, Pred7 i Λ f → ∀ a, SupportedBetween 0 i (f a)
  nrm : ∀ {i Λ f}, Pred7 i Λ f → ∀ a, nrm D (f a) ≤ 2 ^ field53
  card : card W ≤ 2 ^ lw
attribute [instance] FintypeZeroPred.oneLe7 FintypeZeroPred.addLePow
abbrev FintypeZeroPred.at (𝓕 : FintypeZeroPred) (i : ℕ) : FintypeZeroPredImpGroupRing := ⟨𝓕.W, 𝓕.Pred7 i, 𝓕.eq_gt_eq_gt2, 𝓕.eq, 𝓕.fn274⟩

structure FintypeZeroFinFintype where
  𝓕 : FintypeZeroPred
  fn286 : Type
  [fin : Fintype fn286]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : Struct51 (Fin z) z
  P : FrameDefFintype
  p : AbbrevTriEq
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (fn286 → 𝓕.W) → GroupRing
attribute [instance] FintypeZeroFinFintype.hz FintypeZeroFinFintype.fin
abbrev FintypeZeroFinFintype.addAbbrevFintypeZero (𝒜 : FintypeZeroFinFintype) : FintypeZeroPredImpGroupRing := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev FintypeZeroFinFintype.W (𝒜 : FintypeZeroFinFintype) := 𝒜.𝓕.W
abbrev FintypeZeroFinFintype.Pred7 (𝒜 : FintypeZeroFinFintype) := 𝒜.𝓕.Pred7 (𝒜.P.i₀ + 𝒜.k)
abbrev FintypeZeroFinFintype.up (𝒜 : FintypeZeroFinFintype) (c : ℕ) : FintypeZeroFinFintype := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev FintypeZeroFinFintype.next (𝒜 : FintypeZeroFinFintype) (e : ℕ) : FintypeZeroFinFintype := { 𝒜 with k := 𝒜.k + e }
def FintypeZeroFinFintype.IsValid (𝒜 : FintypeZeroFinFintype) : Prop := 𝒜.𝓕.D = 𝒜.P.Struct60.D ∧ 𝒜.P.Struct60.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.field53 + 𝒜.p.m + 3) + 𝒜.P.Struct60.s ≤ 𝒜.P.h ∧ 𝒜.p.Struct11 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def And3 {R : Type} [Fintype R] (σ₁ : ℕ) (fn225 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, abs3 fn225 κ j ≤ σ₁

variable {𝒜 : FintypeZeroFinFintype} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def Imp4 (𝒜 : FintypeZeroFinFintype) (c N : ℕ) (abbrevDivNotEq : (R → F) → Prop) (V : (R → F) → (𝒜.fn286 → 𝒜.W) → GroupRing)
    (ElimTrueEq : (R → F) → (X → Λ → 𝒜.W) → GroupRing) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.fn286))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → GroupRing), card Λ ≤ 𝒜.Γ.fn65 c ∧ card C ≤ 𝒜.Γ.fn65 c ∧
    (∀ v i, AlgLemmaMono 𝒜.Γ c (st v i)) ∧ (∀ v j, AlgLemmaMono 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.Pred7 _ (op v j κ)) ∧
    (∀ κ, abbrevDivNotEq κ → ∑ v, (o097893 (st v · κ ≠ none) + o097893 (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, indic (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * ElimTrueEq κ a

variable {ElimTrueEq : (R → F) → (X → Λ → 𝒜.W) → GroupRing} {abbrevDivNotEq : (R → F) → Prop} {V : (R → F) → (𝒜.fn286 → 𝒜.W) → GroupRing}
lemma Imp4.mono (h : Imp4 𝒜 c N abbrevDivNotEq V ElimTrueEq) (hc : c ≤ c') (hN : N ≤ N') : Imp4 𝒜 c' N' abbrevDivNotEq V ElimTrueEq := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (le286 hc), h2.trans (le286 hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (h6 κ hκ).trans hN, h7⟩
lemma Imp4.up (h : Imp4 𝒜 c N abbrevDivNotEq V ElimTrueEq) : Imp4 (𝒜.up c) 0 N abbrevDivNotEq V ElimTrueEq := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [Struct51.up, Struct51.fn65]), h2.trans (by simp [Struct51.up, Struct51.fn65]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma Imp4.congr (h : Imp4 𝒜 c N abbrevDivNotEq V ElimTrueEq) {x2} (e : ∀ ω a, x2 ω a = ElimTrueEq ω a) : Imp4 𝒜 c N abbrevDivNotEq V x2 := by
  rwa [funext₂ e]
lemma abs_eq_gt_inl (fn225 : R → Option (ℕ × Bool)) (elimEqGtElimEq : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    abs3 fn225 (fun r => ω (.inl r)) j ≤ abs3 (Sum.elim fn225 elimEqGtElimEq) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma And3.eq_gt6 {σ₁ : ℕ} {fn225 : R → Option (ℕ × Bool)} {elimEqGtElimEq : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : And3 σ₁ (Sum.elim fn225 elimEqGtElimEq) ω) : And3 σ₁ fn225 fun r => ω (.inl r) :=
  fun j => (abs_eq_gt_inl fn225 elimEqGtElimEq ω j).trans (h j)
lemma And3.trivObj (σ₁ : ℕ) (fn225 : R → Option (ℕ × Bool)) : And3 σ₁ fn225 0 := fun j => by simp [abs3]

private lemma nrm_prod_indic_mul {𝓕 : FintypeZeroPred} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → GroupRing) (h : ∀ v j, 𝓕.Pred7 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    nrm 𝓕.D ((∏ v, indic (t v) * ∏ j, op v j (a v)) * indic q) ≤ 2 ^ (card X * card C * 𝓕.field53) := by
  have node : ∀ v, nrm 𝓕.D (indic (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.field53) := fun v =>
    calc _ ≤ nrm 𝓕.D (indic (t v)) * nrm 𝓕.D (∏ j, op v j (a v)) := nrm_mul_le_nrm
      _ ≤ 1 * ∏ j, nrm 𝓕.D (op v j (a v)) :=
        mul_le_mul (nrm_indic_le_one _) (nrm_prod_mem_le ..) (zero_le_nrm ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.field53 :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => zero_le_nrm ..) fun j _ => 𝓕.nrm (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ nrm 𝓕.D (∏ v, indic (t v) * ∏ j, op v j (a v)) * nrm 𝓕.D (indic q) := nrm_mul_le_nrm
    _ ≤ (∏ v, nrm 𝓕.D (indic (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (nrm_prod_mem_le ..) (nrm_indic_le_one _) (zero_le_nrm ..) (prod_nonneg fun _ _ => zero_le_nrm ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.field53)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => zero_le_nrm ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma card_imp_mul_card (𝓕 : FintypeZeroPred) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem Imp4.aux29 {U B : Type} [Fintype U] [Fintype B] {fn225 : R → Option (ℕ × Bool)} (ok : 𝒜.IsValid) (hk : 𝒜.k < 𝒜.km)
    (hR : EqSomeImpLeOne 𝒜.P 𝒜.k 𝒜.f fn225 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → Tri → GroupRing) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → GroupRing)
    (hg : ∀ κ a u, Struct6 𝒜.P.Struct60.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, indic (∀ c, b (.inl c) = indic (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.fn65 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : Imp4 𝒜 c N (And3 𝒜.σ₁ fn225) V fun κ a => indic (q κ a) * ∏ u, indic (I κ a u)) :
    ∃ V', EqSomeImpLeOne 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim fn225 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      Imp4 (𝒜.next 1) c N (And3 𝒜.σ₁ (Sum.elim fn225 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => indic (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, oneLe10, zeroAddLePow, x2, hN, x3, hV⟩ := h
  obtain ⟨hD, hF, hc, x4⟩ := ok
  let M : (R → F) → (𝒜.fn286 → 𝒜.W) → (X → Λ → 𝒜.W) → GroupRing := fun κ x a =>
    (∏ v, indic (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * indic (q κ a)
  have hep : ∀ κ x a, SupportedBetween 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (SupportedBetween.aux5 fun v _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun j _ => 𝒜.𝓕.f670928 (x2 v j κ) _)).mul (ExistsSignTypeEq.indic _).f670928
  have h9 : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have h10 : ∀ x, ∑ κ, ∑ a, nrm 𝒜.P.Struct60.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.field53)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.field53) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ nrm_prod_indic_mul _ _ (op · · κ) (x2 · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.field53) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.field53) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_imp_mul_card 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ h9)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.Struct60.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.aux36 le_rfl (by omega) (by omega)
  refine ⟨_, hR.aux29 hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep h10 (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) x4, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => Alg.comp (oneLe10 v i) Sum.inl,
    fun v j => Alg.comp (zeroAddLePow v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (x2 ..),
    fun ω hω => hN _ hω.eq_gt6, fun ω => x3 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma o097893_eq_sum_o097893_eq_gt {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : o097893 p = ∑ a, o097893 fun b => p (a, b) := by
  simp only [o097893_eq_sum_one, Fintype.sum_prod_type]
lemma o097893_eq_o097893_eq_gt_inl_add {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    o097893 p = o097893 (fun a => p (.inl a)) + o097893 fun b => p (.inr b) := by simp only [o097893_eq_sum_one, Fintype.sum_sum_type]
lemma o097893_le_o097893 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : o097893 p ≤ o097893 q :=
  le22 id fun a ha => ⟨a, h a ha, rfl⟩

lemma field20 {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → GroupRing) (T' : X × S → (U → W) → GroupRing)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = indic (∀ u, w u = d))
    (G : (Y → U → W) → GroupRing) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [eq_gt_one, ← indic_not_exists_eq (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_indic_eq_indic,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_le_sum2 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma Imp4.fam {S : Type} [Fintype S] (h : Imp4 𝒜 c N abbrevDivNotEq V ElimTrueEq) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, AlgPowAdd 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    Imp4 𝒜 (card S + c + 2 * c' + 414) N abbrevDivNotEq V fun ω (a : X' → S × Λ → 𝒜.W) =>
      ElimTrueEq ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.fn65 c → card S * m ≤ 𝒜.Γ.fn65 (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((mul_le_add8 _).trans (le286 (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).aux220 (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).aux220 (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (h6 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [FintypeZeroPredImpGroupRing.comp (𝓦 := 𝒜.addAbbrevFintypeZero) (h5 ..) _, 𝒜.𝓕.fn274 1 (.inr rfl)]
  ·
    simp only [o097893_eq_sum_o097893_eq_gt, ← sum_add_distrib]
    refine sum_le_sum2 _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (o097893_le_o097893 fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [h8, field20 0 _ (hi κ) (fun v w => indic (∀ i, IsSaturated x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => indic (∀ i,
      IsSaturated x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, IsSaturated]]
    simp only [prod_mul_distrib, prod_indic_eq_indic, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q α1 α2 P : Type} [Fintype Q] [Fintype α1] [Fintype α2] [Fintype P] {en : P → Bool → α2} {c₁ c₂ : ℕ}
def PredAndSumO097893Add {𝓦 : FintypeZeroPredImpGroupRing} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (α2 → Λ → 𝓦.W) → GroupRing)
    (g' : (α2 → Λ ⊕ U → 𝓦.W) → Prop) (lv : α2 → U → Prop) (op : α2 → C → (Λ ⊕ U → 𝓦.W) → GroupRing) : Prop :=
  (∀ v c, 𝓦.Pred7 _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : α2 → U → 𝓦.W, (∏ v, indic (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * indic (g' fun v => Sum.elim (x v) (y v))
lemma Imp4.imp_add_card_add {U C' : Type} [Fintype U] [Fintype C'] (hU : Struct50 𝒜.z c₂ U) (hC : Struct50 𝒜.z c₂ C')
    (verschiebungEqPow : Q → α2 → α1 → X) (fn94 : ∀ q v, (verschiebungEqPow q v).Injective)
    {g : Q → α1 → (R → F) → (α2 → Λ → 𝒜.W) → GroupRing} {g' : Q → α1 → (R → F) → (α2 → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → α1 → (R → F) → ℕ}
    {lv : Q → α1 → (R → F) → α2 → U → Prop} {op' : Q → α1 → (R → F) → α2 → C' → (Λ ⊕ U → 𝒜.W) → GroupRing}
    (oneLe10 : ∀ q o v u, AlgPowAdd 𝒜.Γ c₁ (lv q o · v u)) (zeroAddLePow : ∀ q o v u, AlgPowAdd 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, PredAndSumO097893Add (𝓦 := 𝒜.addAbbrevFintypeZero) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, abbrevDivNotEq ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : Imp4 𝒜 c N abbrevDivNotEq V fun ω a => ElimTrueEq ω a * ∏ q, ∏ o, g q o ω fun v => a (verschiebungEqPow q v o)) :
    Imp4 𝒜 (c + card (Q × α2) + c₁ + c₂ + 2) (N + N') abbrevDivNotEq V
      fun ω (a : X → Λ ⊕ (Q × α2) × U → 𝒜.W) => ElimTrueEq ω (fun x l => a x (.inl l)) *
        indic (∀ q o, g' q o ω fun v l => a (verschiebungEqPow q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let pl : (Q × α1) × α2 → X × Q × α2 := fun s => (verschiebungEqPow s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : verschiebungEqPow q v o = verschiebungEqPow q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [fn94 _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.fn65 c → Struct50 𝒜.z c₂ B →
      card (A ⊕ (Q × α2) × B) ≤ 𝒜.Γ.fn65 (c + card (Q × α2) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (add_le_add17 a (le_trans ((Struct50.fn274 _).aux5 b) pow_le11)).trans (le286 (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × α2 → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → GroupRing),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have h9 : ∀ y, (∀ u, AlgPowAdd 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, AlgPowAdd 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.Pred7 _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨oneLe10 _ _ _, zeroAddLePow _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => AlgPowAdd.const _, fun _ => AlgPowAdd.const _, fun _ _ => 𝒜.𝓕.fn274 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × α2) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((h9 _).1 _).map fun p => if p then some none else none).algLemma_add.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [AlgLemmaMono.mono (Alg.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((h9 _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).algLemma_add.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [FintypeZeroPredImpGroupRing.comp (𝓦 := 𝒜.addAbbrevFintypeZero) (h5 ..) _, FintypeZeroPredImpGroupRing.comp (𝓦 := 𝒜.addAbbrevFintypeZero) ((h9 _).2.2 _ _) _]
  ·
    simp only [o097893_eq_o097893_eq_gt_inl_add, o097893_eq_sum_o097893_eq_gt (α := Q × α2), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (o097893_le_o097893 fun j => mt fun e => by rw [e]; rfl)) (h6 κ hκ)) (le_trans (sum_le_sum2 pl hi (fun s =>
      o097893 (lv s.1.1 s.1.2 κ s.2) + o097893 (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (o097893_le_o097893 (by simp)) (o097893_le_o097893 fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × α2) × U → 𝒜.W) → GroupRing,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h8, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : α1) => _), ← sum_prod_eq_prod, ← eq_gt_eq_sum]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := field20 0 pl hi _ (fun s w => indic (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × α1, indic (g' s.1 s.2 ω fun v => Sum.elim (a (verschiebungEqPow s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × α1), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have h10 : ∀ (p : Prop) w, IsSaturated x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, IsSaturated]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, h10, ← indic_mul_indic_eq_indic_and, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × α2), Prod.forall (α := Q × α2), ← prod_indic_eq_indic (X := Q × α2),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := α1), ← prod_indic_eq_indic (X := Q), ← prod_indic_eq_indic (X := α1), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => indic (g' q o ω w))
    (funext fun v => e2 (verschiebungEqPow q v o) (q, v))]
  ring

lemma Imp4.imp_add_card_add_abbrevDiv_imp_eq {U C' : Type} [Fintype U] [Fintype C'] (hU : Struct50 𝒜.z c₂ U) (hC : Struct50 𝒜.z c₂ C')
    (verschiebungEqPow : Q → α2 → α1 → X) (fn94 : ∀ q v, (verschiebungEqPow q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → α1 → (R → F) → (α2 → Λ → 𝒜.W) → GroupRing} {ld : Q → α1 → (R → F) → P → ℕ} {m : Q → α1 → (R → F) → ℕ}
    {lv : Q → α1 → (R → F) → α2 → U → Prop} {op' : Q → α1 → (R → F) → α2 → C' → (Λ ⊕ U → 𝒜.W) → GroupRing}
    (oneLe10 : ∀ q o v u, AlgPowAdd 𝒜.Γ c₁ (lv q o · v u)) (zeroAddLePow : ∀ q o v u, AlgPowAdd 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, PredAndSum (𝓦 := 𝒜.addAbbrevFintypeZero) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, abbrevDivNotEq ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : Imp4 𝒜 c N abbrevDivNotEq V fun ω a => ElimTrueEq ω a * ∏ q, ∏ o, g q o ω fun v => a (verschiebungEqPow q v o)) :
    Imp4 𝒜 (c + card (Q × α2) + c₁ + c₂ + 2) (N + N') abbrevDivNotEq V
      fun ω (a : X → Λ ⊕ (Q × α2) × U → 𝒜.W) => ElimTrueEq ω (fun x l => a x (.inl l)) *
        indic (∀ q o, ImpEq en (ld q o ω) fun v s => a (verschiebungEqPow q v o) (.inr ((q, v), cl s))) :=
  Imp4.imp_add_card_add (g' := fun q o ω w => ImpEq en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC verschiebungEqPow fn94 oneLe10 zeroAddLePow hg hm h

lemma Imp4.rw {T : Type} (verschiebungEqPow : Q → α2 → α1 → X) (fn94 : ∀ q v, (verschiebungEqPow q v).Injective)
    {ν : Q → α1 → (R → F) → T} (hν : ∀ q o, AlgPowAdd 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (α2 → Λ → 𝒜.W) → GroupRing) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      ExistsFintypeImpGroupRingCard (𝓦 := 𝒜.addAbbrevFintypeZero) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, abbrevDivNotEq ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : Imp4 𝒜 c N abbrevDivNotEq V fun ω a => ElimTrueEq ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (verschiebungEqPow q v o)) :
    Imp4 𝒜 (c + card (Q × α2) + c₁ + card P + 5) (N + card α2 * N') abbrevDivNotEq V
      fun ω (a : X → Λ ⊕ (Q × α2) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => ElimTrueEq ω (fun x l => a x (.inl l)) *
        indic (∀ q o, ImpEq en (ld q (ν q o ω)) fun v s => a (verschiebungEqPow q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : α2 → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      PredAndSum (𝓦 := 𝒜.addAbbrevFintypeZero) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card α2 * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.eqOne3 (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact Imp4.imp_add_card_add_abbrevDiv_imp_eq (((Struct50.fn274 P).aux5 Struct50.fin).aux16 Struct50.fin) (Struct50.fin.mono (by omega)) verschiebungEqPow fn94 _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end CoreLib.Counting.NSAux
