module

public import Arithmetic.CoreLib.Counting.ImpGroup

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
variable {ι κ : Type} {s s' : ℕ}

lemma mul_pow_card_eq {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, Unary (g · k)) (Φ : (K → F) → GroupRing)
    (hΦ : ∀ x, ExistsSignTypeEq (Φ x) := by tac_intros) : fn163 (8 * 2 ^ card K) fun x => Φ (g x) := (mul_pow_card K Φ hΦ).comp hg
lemma card_eq_gt_indic_eq {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, Unary (f · k)) (hg : ∀ k, Unary (g · k)) :
    fn163 (card K) fun x => indic (f x = g x) :=
  (card_mul_eq_gt fun k => one_eq_gt_indic (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma encode_eq_zero_add {n} (c : Fin (n + 1) → F) : encode c = (c 0).val + 2 * encode fun i => c i.succ := by
  simp only [encode_eq_sum_mul_prj, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma eq_invFun {n k} {a : Fin n → F} (h : encode a = k) : a = invFunEncodeLemma_prj n k :=
  injective_encode_eq_prj (by rw [encode_invFun_eq_prj (h ▸ encode_lt_pow_prj a), h])

lemma mul_add_one_eq_gt_indic_encode (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, Unary (a · i)) → (∀ i, Unary (b · i)) → (∀ i, Unary (c · i)) → Unary ci →
    fn163 (257 * n + 1) fun x => indic (encode (c x) = encode (a x) + encode (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => aux524 (one_eq_gt_indic hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [encode_eq_sum_mul_prj]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : Unary fun x : ι ⊕ Unit → F => x (.inr ()) := Unary.aux45 _
    refine aux523 (card_add_eq_gt (add_eq_gt_indic (mul_pow_card_eq (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).eq_gt_eq_gt2 Sum.inl, (hb 0).eq_gt_eq_gt2 Sum.inl, (hc 0).eq_gt_eq_gt2 Sum.inl, hi.eq_gt_eq_gt2 Sum.inl, v])
      fun w => indic ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).eq_gt_eq_gt2 Sum.inl)
        (fun i => (hb _).eq_gt_eq_gt2 Sum.inl) (fun i => (hc _).eq_gt_eq_gt2 Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, encode_eq_zero_add (a x), encode_eq_zero_add (b x), encode_eq_zero_add (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (encode fun i => a x i.succ) = A, (encode fun i => b x i.succ) = B, (encode fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma mul_card_add_one_mul_add_one [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, Unary (a · j i)) (ho : ∀ i, Unary (o · i)) :
    fn163 (300 * (card J + 1) * (w + 1)) fun x => indic (encode (o x) = ∑ j, encode (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, Unary (a · j i)) → (∀ i, Unary (o · i)) →
      fn163 (300 * (#S + 1) * (w + 1)) fun x => indic (encode (o x) = ∑ j ∈ S, encode (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (mul_add_one_eq_gt_indic_encode w ho ho ho (Unary.const 0)).mono (by simp; omega) fun x =>
        indic_eq_indic (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine aux523 (card_add_eq_gt (add_eq_gt_indic (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).eq_gt_eq_gt2 Sum.inl) fun i => Unary.aux45 _) (mul_add_one_eq_gt_indic_encode w (fun i => (ha j i).eq_gt_eq_gt2 Sum.inl)
        (fun i => Unary.aux45 (.inr i)) (fun i => (ho i).eq_gt_eq_gt2 Sum.inl) (Unary.const 0)))
        (fun x => invFunEncodeLemma_prj w (∑ j ∈ S, encode (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨eq_invFun h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := encode_lt_pow_prj (o x)
      have e : encode u = _ := h.1 ▸ encode_invFun_eq_prj (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def aux24 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma encode_aux_eq_encode {n w} (h : n ≤ w) (a : Fin n → F) : encode (aux24 w a) = encode a := by
  rw [encode_eq_sum_mul_prj, encode_eq_sum_mul_prj, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [aux24, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [aux24, this, this.trans_le h]
lemma unary_eq_gt_aux [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, Unary (a · i)) (i) :
    Unary fun x => aux24 w (a x) i := Unary.unary_eq_gt (fun _ => h _) fun _ => Unary.const _

lemma card_mul_add_eq {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (fn94 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : fn163 s fun x : ι ⊕ G × Fin w → F => indic (∀ g, encode (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : fn163 s' fun x : ι ⊕ G × Fin w → F => indic (p (fun i => x (.inl i)) fun g => encode fun i => x (.inr (g, i)))) :
    fn163 (card G * w + (s + s')) fun x => indic (p x (v x)) := by
  refine aux523 (card_add_eq_gt (add_eq_gt_indic h h') (fun x k => invFunEncodeLemma_prj w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (eq_invFun (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [encode_invFun_eq_prj (fn94 ..), implies_true, true_and] using h

lemma mul_card_add_pow [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, Unary (a · j k)) (ho : ∀ j k, Unary (o · j k))
    (hg : ∀ j k, Unary (g · j k)) : fn163 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => indic (∀ j, o x j = g x (a x j)) := by
  refine (fintypeTag2 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, Unary.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => indic_eq_indic
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma mul_card_add_one7 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, Unary (act · j))
    (tendstoAtTop : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    fn163 (20 * (card J + 1) * (w + 1)) fun x => indic (fn82 (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, Unary fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => Unary.aux45 _
  have hc : ∀ (p : J → Prop) t, encode (invFunEncodeLemma_prj (w + 1) (fn82 p t)) = fn82 p t := fun p t =>
    encode_invFun_eq_prj ((card_le_univ _).trans_lt tendstoAtTop)
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (card_add_one_mul (fun j => (ha j).eq_gt_eq_gt2 Sum.inl) fun t k => v (t, k))
    (Counting.NS181.mul_add_one_eq4 (w + 1) (fun k => v (.last _, k)) (fun k => Unary.const (invFunEncodeLemma_prj (w + 1) n k))
      (Unary.const 1) (Unary.const 1))) (fun x p => invFunEncodeLemma_prj (w + 1) (fn82 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, encode_invFun_eq_prj hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (injective_encode_eq_prj ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma eq_gt_indic {ι : Type} {a b c e : (ι → F) → F} (ha : Unary a) (hb : Unary b) (hc : Unary c) (he : Unary e)
    (p : F → F → F → F → Prop) : fn163 128 fun x => indic (p (a x) (b x) (c x) (e x)) :=
  mul_pow_card_eq (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => indic (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma eq592 (h : ∀ j, S j → v j = v' j) : fn48 S v = fn48 S v' := funext fun i => by
  unfold fn48; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma eq588 {K : Type} (v : J → K → F) (i k) : fn48 S v i k = fn48 S (v · k) i := by
  unfold fn48; split_ifs <;> rfl
lemma indic_eq_one_iff {p : Prop} : (indic p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma extend_zero_eq_extend {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma eq_gt_extend_eq_unary {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    Unary fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := Unary.unary_eq_gt (fun _ => .aux45 _) fun _ => .const _

lemma add_eq_gt_elim {D : Type} {Φ : (D ⊕ ι → F) → GroupRing} (h : fn163 s Φ) (d : D → F) :
    fn163 (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : Unary fun x : ι ⊕ Unit → F => x (.inr ()) := Unary.aux45 _
  refine aux524 (aux523 (elim_of_card_add ((one_eq_gt_indic z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [Unary.const _, Unary.aux45 _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_indic_eq_mul_eq2 (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma mul_add_pow_le_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma mul_add_mul_eq_gt_eq_one {Φ Ψ : (ι → F) → GroupRing} {b : (ι → F) → F} (hb : Unary b) (h : fn163 s Φ) (h' : fn163 s' Ψ) :
    fn163 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  aux524 ((impGroup2 _ _ _ _ hb h).mul (impGroup2 _ _ _ _ (hb.map fun a => indic (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma indic_groupRing_eq_indic (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then indic p else indic q : GroupRing) = indic ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma mul_pow2 {A : ℕ} {Φ : (ι → F) → GroupRing} (h : ExistsFinsetLe A Φ) (hΦ : ∀ x, ExistsSignTypeEq (Φ x) := by tac_intros) :
    fn163 (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact aux523 (aux524 (mul_pow_card_eq (K := s) (fun k => .aux45 k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma sum_indic_not_exists {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → GroupRing) :
    ∑ y, indic (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [indic_eq_zero fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [indic_eq_one_prj, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def dimOf (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_eq_sum_elim3 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → GroupRing) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_eq_eq f
lemma eq_zero_or_eq_one (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end CoreLib.Counting
