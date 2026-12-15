module

public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem
public import Arithmetic.CoreLib.Counting.NrmMulLeNrm

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev finBool (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev fn290 (R : Type) := Bool ⊕ Bool × Option R
abbrev optionBoolOption (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev boolOptionBoolFin (R : Type) (τ w : ℕ) := (Bool ⊕ optionBoolOption R τ) ⊕ Fin w
abbrev fn286 (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev boolFinBool (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × finBool R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (finBool R w ⊕ Bool × L → F) → GroupRing)

def fn155 (u : Bool × Fin 3 × Fin k → F) (b i) := encode fun j => u (b, i, j)
def fn222 (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (indic (fn155 u false 0 < e)) fun p => indic (cond p.2 (fn155 u false 1 < fn155 u p.1 2) (fn155 u p.1 2 < fn155 u false 1)))
def fn18 (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def eq22 (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × finBool R w → F)
    (g : Option (Bool × Bool) → F) : fn290 R → boolOptionBoolFin R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (indic b)) (Sum.elim (indic <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (indic <| some p = ·) (fn18 e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def eqOneTrue (g g' : F) (m : finBool R w → F) (x : Bool × L → F) : GroupRing :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else indic (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def EqOneAndPredTrue (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : fn290 R × boolOptionBoolFin R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × finBool R w → F) : Prop :=
  (∀ p, y p = eq22 e₁ e₂ e₃ c u m (fn222 e u) p.1 p.2) ∧ Pred8 e (fn155 u true) (fn155 u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def fn144 (e : ℕ) (x : fn286 τ L ⊕ fn290 R × boolOptionBoolFin R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × finBool R w → F) : GroupRing :=
  indic (EqOneAndPredTrue e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, eqOneTrue A (fn222 e u (s, true)) (fn222 e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def fn140 (e : ℕ) (x : fn286 τ L ⊕ fn290 R × boolOptionBoolFin R τ w → F) : GroupRing := ∑ u, ∑ v, ∑ m, fn144 e₁ e₂ e₃ A e x u v m

lemma mul_add_mul_add_mul_card_finBool {ι : Type} [Nonempty ι] (hA : ∀ b, fn163 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → finBool R w → F}
    {x : (ι → F) → Bool × L → F} (hg : Unary g) (hg' : Unary g') (hm : ∀ j, Unary (m · j)) (hx : ∀ j, Unary (x · j)) :
    fn163 (10 * s + 10 * (10 * s + 10 * (card (finBool R w) + card L))) fun z => eqOneTrue A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, fn163 s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact mul_add_mul_eq_gt_eq_one hg (host _) (mul_add_mul_eq_gt_eq_one hg' (host _) (add_eq_gt_indic (card_eq_gt_indic_eq hm fun _ => .const 0)
    (card_eq_gt_indic_eq (fun i => hx (false, i)) fun i => hx (true, i))))

lemma eq_gt_eq_gt_of_struct_card {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    Struct69 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => fn222 e fun p => x (r p) := by
  let _ := Val.fn283
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, Unary (a · i)) → (∀ i, Unary (b · i)) →
      fn163 (5 * k + 1) fun x => indic (x o = indic (encode (a x) < encode (b x))) := fun o a b =>
    aux524 (NS181.mul_add_one_eq4 k a b (.const 0) (.aux45 o)) fun x => by simp [eq_indic_iff_eq]
  have h6 : ∀ b i j, Unary fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .aux45 _
  refine aux524 (card_mul_eq_gt ?_) fun x => indic_eq_indic funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [aux524 (lt (b := fun _ => invFunEncodeLemma_prj k e) _ (h6 false 0) fun _ => .const _) fun x => by rw [encode_invFun_eq_prj he]; rfl,
    lt _ (h6 s 2) (h6 false 1), lt _ (h6 false 1) (h6 s 2)]

lemma eq_gt_indic_eq_gt_eq_gt {ι : Type} (rc : Option (Bool × Fin τ) → ι) (f3 : Bool × Fin 3 × Fin k → ι) (leAddOne : Bool × finBool R w → ι)
    (h8 : Option (Bool × Bool) → ι) (o : ι) (p : fn290 R × boolOptionBoolFin R τ w) : fn163 128 fun x : ι → F => indic (x o =
      eq22 e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (f3 i)) (fun i => x (leAddOne i)) (fun i => x (h8 i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : Unary fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, Unary f → fn163 128 fun x => indic (x o = f x) := fun h =>
    eq_gt_indic (.aux45 o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.aux45 _)
  · exact v (.const _)
  · exact v (.aux45 _)
  · exact v (eq_gt_extend_eq_unary e₂ (fun p => f3 (b, p)) i)
  · exact v (.aux45 _)
  · exact eq_gt_indic (.aux45 _) (.aux45 _) (.aux45 _) (by cases t; exacts [.const _, .aux45 _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact eq_gt_indic (.aux45 _) (.aux45 _) (eq_gt_extend_eq_unary e₁ (fun q => f3 (false, cond q.1 1 0, q.2)) i)
      (eq_gt_extend_eq_unary e₁ (fun q => f3 (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [eq_gt_extend_eq_unary e₃ (fun j => leAddOne (s, .inl j)) i, .aux45 _])

lemma eq_indic_eq3 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (f3 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → GroupRing, fn163 (200 * k + 100) Φ ∧ ∀ x, x g = indic (fn155 (fun i => x (f3 i)) false 0 < e) →
      Φ x = indic (Pred8 e (fn155 (fun i => x (f3 i)) true) (fn155 (fun i => x (f3 i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : Unary fun _ : ι → F => (0 : F) := .const _
  have h6 : ∀ b i j, Unary fun x : ι → F => x (f3 (b, i, j)) := fun _ _ _ => .aux45 _
  refine ⟨_, aux523 ((card_eq_gt_indic_eq (h6 false 0) (h6 true 0)).mul (mul_add_mul_eq_gt_eq_one (.aux45 g)
    (add_eq_gt_indic (mul_add_one_eq_of_imp_fin k (h6 true 1) (fun _ => c0) (h6 false 1) (.const 1))
      (mul_add_one_eq_of_imp_fin k (h6 false 2) (fun _ => c0) (h6 true 2) (.const 1)))
    (add_eq_gt_indic (card_eq_gt_indic_eq (h6 false 0) fun i => .const (invFunEncodeLemma_prj k e i))
      (add_eq_gt_indic (card_eq_gt_indic_eq (h6 false 1) fun _ => c0) (card_eq_gt_indic_eq (h6 true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : encode (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.encode_eq_sum_mul_prj]
  rw [indic_groupRing_eq_indic, indic_mul_indic_eq_indic_and, hx]
  refine indic_eq_indic ?_
  simp only [← injective_encode_eq_prj.eq_iff, z, encode_invFun_eq_prj he, Pred8, fn155, indic_eq_one_iff, ZMod.val_one]
  omega

lemma mul_card_card (hA : ∀ b, fn163 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    fn163 (1000 * (s + card (fn290 R × boolOptionBoolFin R τ w) + card (boolFinBool R k w L) + 1)) (fn140 e₁ e₂ e₃ A e) := by
  let ι := (fn286 τ L ⊕ fn290 R × boolOptionBoolFin R τ w) ⊕ boolFinBool R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let f3 : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := eq_indic_eq3 he f3 (.inr none)
  have slots := card_mul_eq_gt fun p => eq_gt_indic_eq_gt_eq_gt e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) f3
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := card_mul_eq_gt fun p : Fin 3 × Fin k => one_eq_gt_indic (ι := κ) (.aux45 (.inl (.inl (.inl (.inl none)))))
    (.aux45 (f3 (true, p))) (.aux45 (f3 (false, p))) fun a b c => a ≠ 1 → b = c
  have fn242 := card_mul_eq_gt_prod fun s : Bool => mul_add_mul_add_mul_card_finBool A (ι := κ) hA (.aux45 (.inr (some (s, true))))
    (.aux45 (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .aux45 _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .aux45 _
  refine aux523 (aux524 (elim_of_card_add ((eq_gt_eq_gt_of_struct_card he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul fn242))) fun x => ?_) (by simp; omega)
  simp only [sum_eq_eq, fn140, fn144]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, f3, indic_mul_indic_eq_indic_and, EqOneAndPredTrue, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma supportedBetween_add_one_eqOne (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    SupportedBetween i (i + 1) (eqOneTrue A g g' m x) ∧ nrm D (eqOneTrue A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold eqOneTrue
  split_ifs
  exacts [hA .., hA .., ⟨(ExistsSignTypeEq.indic _).f670928, (nrm_indic_le_one _).trans (one_le_pow₀ one_le_two)⟩]

lemma nrm_sum_le_pow_card_add {B : Type} [Fintype B] {f : (B → F) → GroupRing} {n : ℕ} (h : ∀ b, nrm D (f b) ≤ 2 ^ n) :
    nrm D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (nrm_sum_mem_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma nrm_prod_le_pow_card_mul {B : Type} [Fintype B] {f : B → GroupRing} {n : ℕ} (h : ∀ b, nrm D (f b) ≤ 2 ^ n) :
    nrm D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (nrm_prod_mem_le _ _).trans ((prod_le_prod₀ (fun _ _ => zero_le_nrm _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma nrm_indic_mul_le {p : Prop} {a : GroupRing} : nrm D (indic p * a) ≤ nrm D a :=
  nrm_mul_le_nrm.trans (mul_le_of_le_one_left (zero_le_nrm _ _) (nrm_indic_le_one _))

lemma supportedBetween_add_one_and2 (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    SupportedBetween i (i + 1) (fn140 e₁ e₂ e₃ A e x) ∧ nrm D (fn140 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (boolFinBool R k w L) + 4 * s) := by
  refine ⟨.aux16 fun _ _ => .aux16 fun _ _ => .aux16 fun _ _ => (ExistsSignTypeEq.indic _).f670928.mul
    (.aux5 fun _ _ => (supportedBetween_add_one_eqOne A hA ..).1), ?_⟩
  refine (nrm_sum_le_pow_card_add fun _ => nrm_sum_le_pow_card_add fun _ => nrm_sum_le_pow_card_add fun _ =>
    nrm_indic_mul_le.trans (nrm_prod_le_pow_card_mul fun _ => (supportedBetween_add_one_eqOne A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end CoreLib.Counting.HeightTransfer
