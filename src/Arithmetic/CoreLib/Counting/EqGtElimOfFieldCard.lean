module

public import Arithmetic.CoreLib.Counting.CardMulEqGt
import Arithmetic.CoreLib.Counting.Lemmas2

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
variable [Val]
def ImpGroupRingImp : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → GroupRing) (b : (ι → F) → F), Unary b → fn163 s Φ →
  fn163 (10 * s) fun x => if b x = 1 then Φ x else 1
def FintypeTagImp : Prop := ∀ (ι J finAbbrevEq Kv : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → finAbbrevEq → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, Unary (tag · j k)) → (∀ j k, Unary (val · j k)) →
  fn163 (1000 * card J * (card finAbbrevEq + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    indic (∀ j j', tag x j = tag x j' → val x j = val x j')
def FintypeFinImpTagImp : Prop := ∀ (ι J finAbbrevEq Kv : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → finAbbrevEq → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, Unary (tag · j k)) → (∀ j k, Unary (val · j k)) → ∃ Θ : (BoolCube T → ι → F) → GroupRing,
  field30 (1000 * card J * (card finAbbrevEq + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = indic (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def FintypeActImp : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, Unary (act · j)) → (∀ j k, Unary (val · j k)) → (∀ j k, Unary (out · j k)) →
  fn163 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    indic (∀ i : Fin n, out x i = fn48 (act x · = 1) (val x) i)
def FintypeAddCard : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BoolCube T → D ⊕ P → F) → GroupRing),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ field30 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BoolCube T × P → F) → GroupRing, DefStructImp (s * 2 ^ T) Φ → ∃ d : BoolCube T → D → F,
      ∀ x : BoolCube T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure MonoBoolCubeImp : Prop where
  mono : ∀ {T ι s s'} {Θ : (BoolCube T → ι → F) → GroupRing}, field30 s Θ → s ≤ s' → field30 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → GroupRing}, fn163 s Φ → field30 s fun x : BoolCube T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ field60 : (BoolCube T → ι → F) → GroupRing}, field30 s Θ → field30 s' field60 → field30 (s + s') fun x => Θ x * field60 x
  add : ∀ {T ι s s'} {Θ field60 : (BoolCube T → ι → F) → GroupRing}, field30 s Θ → field30 s' field60 →
    field30 (10 * (s + s') + T + 1) fun x => Θ x + field60 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BoolCube T → ι ⊕ B → F) → GroupRing}, field30 s Θ →
    field30 (card B + s) fun x => ∑ b : BoolCube T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BoolCube T → ι → F) → GroupRing} {f : (κ → F) → ι → F}, field30 s Θ → (∀ i, Unary (f · i)) →
    field30 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BoolCube T → ι → F) → GroupRing}, field30 s Θ →
    fn163 (2 ^ T * s) fun x : BoolCube T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma eq_gt_one2 : fn163 s fun _ : ι → F => 1 :=
  (fn163.sum_eq_gt_prod (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma add_le_mul_pow_of_imp_fin (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → GroupRing),
    (∀ y, ExistsSignTypeEq (f y)) → (∀ i, Unary (a · i)) → Unary o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ fn163 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, aux524 (fn163.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).aux220 .one_one) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, Unary fun x : ι ⊕ F → F => x (.inr t) := fun t => Unary.aux45 _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).eq_gt_eq_gt2 Sum.inl) (v c)
    obtain ⟨s0, h0, x4⟩ := k 0
    obtain ⟨s1, h1, x2⟩ := k 1
    refine ⟨_, ?_, aux524 (elim_of_card_add ((card_mul_eq_gt fun c => one_eq_gt_indic ((ha 0).eq_gt_eq_gt2 Sum.inl) (ho.eq_gt_eq_gt2 Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (x4.mul x2))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem mul_pow_card (ι : Type) [Fintype ι] (Φ : (ι → F) → GroupRing) (hΦ : ∀ x, ExistsSignTypeEq (Φ x) := by tac_intros) :
    fn163 (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := add_le_mul_pow_of_imp_fin (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => Unary.aux45 _)
    (Unary.aux45 _)
  refine aux524 (aux523 (elim_of_card_add ((one_eq_gt_indic (Unary.aux45 (.inr ())) (Unary.aux45 (.inr ())) (Unary.aux45 (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_indic_eq_mul_eq2 (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma one_eq_gt_eq (arg : fn294 → ι) (rel : finImpSignType) : fn163 1 fun x => rel.ev fun t => x (arg t) :=
  prod_rel_eq_gt_of_iff_exists.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma eq_gt_eq_one_eq_gt_signType {b : (ι → F) → F} (hb : Unary b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    fn163 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, Unary fun x : ι ⊕ F → F => x (.inr t) := fun t => Unary.aux45 _
  have w : ∀ t, Unary fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => Unary.aux45 _
  have k := fun c => fn163.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine aux524 (aux523 (elim_of_card_add ((card_mul_eq_gt fun c => one_eq_gt_indic (w 0) (hb.eq_gt_eq_gt2 Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma eq_gt_eq_one_eq_gt_one {b : (ι → F) → F} (hb : Unary b) (arg : fn294 → ι) (rel : finImpSignType) :
    fn163 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact eq_gt_eq_one_eq_gt_signType hb (fun t => arg (.inl t)) rel
  have v : Unary fun x : ι ⊕ Unit → F => x (.inr ()) := Unary.aux45 _
  refine aux524 (aux523 (elim_of_card_add ((one_eq_gt_indic (hb.eq_gt_eq_gt2 Sum.inl) (Unary.aux45 (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (one_eq_gt_eq (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → GroupRing), ∑ u : Unit → F, indic (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_indic_eq_mul_eq2 (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, finImpSignType.ev]
theorem impGroup : ImpGroupRingImp := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := prod_rel_eq_gt_of_iff_exists.1 h
  refine aux524 (aux523 (elim_of_card_add ((card_mul_eq_gt_prod fun c => eq_gt_eq_one_eq_gt_one (hb.eq_gt_eq_gt2 Sum.inl) (arg c) (rel c)).mul
    (card_mul_eq_gt fun a : A => one_eq_gt_indic (hb.eq_gt_eq_gt2 Sum.inl) (Unary.aux45 (.inr a)) (Unary.aux45 (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_indic_eq_mul_eq2 (K := GroupRing) (0 : A → F) fun _ => 1).symm

lemma eq_gt_elim {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → GroupRing) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ field60 : (BoolCube T → ι → F) → GroupRing}
lemma field182 (h : field30 s Θ) (hs : s ≤ s') (e : ∀ x, field60 x = Θ x) : field30 s' field60 := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma field_eq_gt_prod {Ψ : (BoolCube T × ι → F) → GroupRing} (h : fn163 s Ψ) :
    field30 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := prod_rel_eq_gt_of_iff_exists.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_eq_prod]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma eq_gt_elim_of_field_card {B : Type} [Fintype B] {Θ : (BoolCube T → ι ⊕ B → F) → GroupRing} (h : field30 s Θ) :
    field30 (card B + s) fun x => ∑ b : BoolCube T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, eq_gt_elim]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma field_add_eq_gt (h : field30 s Θ) (h' : field30 s' field60) : field30 (s + s') fun x => Θ x * field60 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', x3, x2, x4, h6⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel x3, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, h6, eq_gt_elim, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma field_eq_gt_eq_gt {f : (κ → F) → ι → F} (h : field30 s Θ) (hf : ∀ i, Unary (f · i)) :
    field30 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).aux36 fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [finImpSignType.eq241]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma eq_gt_eq_gt_of_pow_mul (h : field30 s Θ) : fn163 (2 ^ T * s) fun x : BoolCube T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine prod_rel_eq_gt_of_iff_exists.2 ⟨BoolCube T × A, BoolCube T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma field_eq_one (h : field30 s Θ) (b : ι) (v : F) : ∃ field60 : (BoolCube T → ι → F) → GroupRing, field30 (10 * s) field60 ∧
    ∀ x c, (∀ g, x g b = c) → field60 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : Unary fun x : BoolCube T × (ι ⊕ A) → F => indic (x (0, .inl b) = v) :=
    (Unary.aux45 _).map fun c => indic (c = v)
  refine ⟨_, field182 (eq_gt_elim_of_field_card (field_eq_gt_prod ((card_mul_eq_gt_prod fun c => eq_gt_eq_one_eq_gt_one hb (arg c) (rel c)).mul
    (card_mul_eq_gt fun a : A => one_eq_gt_indic hb (Unary.aux45 (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_indic_eq_indic] using (sum_indic_eq_mul_eq2 (K := GroupRing) (0 : BoolCube T → A → F) fun _ => 1)
lemma eq_zero113 {b : BoolCube T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma field_mul_add_one (h : field30 s Θ) (h' : field30 s' field60) : field30 (10 * (s + s') + T + 1) fun x => Θ x + field60 x := by
  obtain ⟨A, a1, a2⟩ := field_eq_one (field_eq_gt_eq_gt (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => Unary.aux45 _) (.inr ()) 0
  obtain ⟨B, mulPowLe2, mulPow2⟩ := field_eq_one (field_eq_gt_eq_gt (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => Unary.aux45 _) (.inr ()) 1
  refine field182 (eq_gt_elim_of_field_card (field_add_eq_gt (field_eq_gt_prod (card_mul_eq_gt fun i : Fin T => one_eq_gt_indic (Unary.aux45 (Pi.single i 1, .inr ()))
    (Unary.aux45 (0, .inr ())) (Unary.aux45 (0, .inr ())) fun p q _ => p = q)) (field_add_eq_gt a1 mulPowLe2))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then field60 x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra h6
    rw [prod_indic_eq_indic] at h6
    have := aux517 (left_ne_zero_of_mul h6)
    exact hu ⟨u 0 (), funext₂ fun g _ => (eq_zero113 (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, mulPow2 _ c fun _ => rfl]; simp

theorem monoBool : MonoBoolCubeImp := ⟨fun h hs => field182 h hs fun _ => rfl,
  fun h => field182 (field_eq_gt_prod (eq_gt_eq_gt11 h (0, ·))) le_rfl fun _ => by simp, field_add_eq_gt, field_mul_add_one, eq_gt_elim_of_field_card, field_eq_gt_eq_gt, eq_gt_eq_gt_of_pow_mul⟩
lemma field30.lift' {V V' : Val} (h : V.Le V') {Θ : (BoolCube T → ι → F) → GroupRing} (H : @field30 V _ _ s Θ) :
    @field30 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose x3 r e using fun c => finImpSignType.aux345 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), x3, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma field30.lift (H : @field30 Val.fn283 _ _ s Θ) : field30 s Θ := field30.lift' (Val.aux512 _) H
end
end CoreLib.Counting
