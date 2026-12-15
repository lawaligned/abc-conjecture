module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff
public import Arithmetic.CoreLib.Counting.NrmMulLeNrm
import Arithmetic.CoreLib.Counting.EqGtIndicSum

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma finImpSignType.nrm_le2 (f : finImpSignType) (hV : V.IsValid D lo hi) (v) : nrm D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (ExistsSignTypeEq.coe _).nrm_le2.trans one_le_two
  · simp only [finImpSignType.ev, Sum.elim_inr]
    split_ifs
    exacts [nrm_mono_le ((hV _).2.2 _), by simp]
lemma finImpSignType.f670928 (f : finImpSignType) (hV : V.IsValid D lo hi) (v) : SupportedBetween lo hi (f.ev v) := by
  rcases f with f | c
  · exact (ExistsSignTypeEq.coe _).f670928
  · simp only [finImpSignType.ev, Sum.elim_inr]
    split_ifs
    exacts [supportedBetween_mono _ (hV _).1 (hV _).2.1, ExistsSignTypeEq.one_one.f670928]

lemma fn163.nrm_le2 {Φ : (ι → F) → GroupRing} (h : fn163 s Φ) (hV : V.IsValid D lo hi) (x) : nrm D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, nrm D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := nrm_prod_mem_le ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => zero_le_nrm ..) fun c _ => (rel c).nrm_le2 hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := nrm_sum_mem_le ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma fn163.f670928 {Φ : (ι → F) → GroupRing} (h : fn163 s Φ) (hV : V.IsValid D lo hi) (x) : SupportedBetween lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact SupportedBetween.aux16 fun a _ => SupportedBetween.aux5 fun c _ => (rel c).f670928 hV _
omit V in
lemma Val.isValid3 : Val.fn283.IsValid D lo hi := fun t => t.elim

lemma mul_card_add_one_eq_gt_indic [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, Unary (a · j)) (ho : ∀ i, Unary (o · i)) :
    fn163 (1000 * (card J + w + 1)) fun x => indic (encode (o x) = wt (a x)) :=
  aux523 (Pred13.count2 ha ho) (by omega)
lemma mul_card_mul_add_one_add_one [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, Unary (a · j i)) (ho : ∀ i, Unary (o · i)) :
    fn163 (1000 * (card J * (v + 1) + w + 1)) fun x => indic (encode (o x) = ∑ j, encode (a x j)) :=
  aux523 (Pred13.mul_card_mul_add_one_add_eq ha ho) (by omega)
lemma eq_gt_indic_sum_of_field_pow {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, Unary (a · j)) (σ : ℕ)
    (tendstoAtTop : card J ≤ 2 ^ T) : field30 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BoolCube T → ι → F =>
      indic (∑ g, wt (a (x g)) ≤ σ) := fn186.mono (Pred13.field64 ha σ tendstoAtTop) (by omega)
lemma mul_add_one_eq5 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, Unary (a · i))
    (ho : ∀ i, Unary (o · i)) : fn163 (1000 * (n + w + 1)) fun x => indic (∀ j, o x j = indic (j.1 < encode (a x))) :=
  aux523 (Pred13.mul_add_one_eq_gt_indic_eq ha ho) (by omega)

namespace ExistsFintypeBoolCube
variable {Φ Ψ : I → (BoolCube T → ι → F) → GroupRing}
lemma ofData {Θ : (BoolCube T → ι → F) → GroupRing} (h : field30 s Θ) : ExistsFintypeBoolCube s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, fn186.comp (f := fun x i => x (.inr i)) h fun _ => .aux45 _, fun _ _ => rfl⟩
lemma loc2 {f : (ι → F) → GroupRing} (h : fn163 s f) : ExistsFintypeBoolCube s 0 fun (_ : I) (x : BoolCube T → ι → F) => ∏ g, f (x g) := ofData (fn186.loc h)
lemma mono (h : ExistsFintypeBoolCube s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : ExistsFintypeBoolCube s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, fn186.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma eq37 {I' : Type} (h : ExistsFintypeBoolCube s α Φ) (r : I' → I) : ExistsFintypeBoolCube s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : ExistsFintypeBoolCube s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, Unary (f · i)) :
    ExistsFintypeBoolCube s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, fn186.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.aux45 _, (hf i).eq_gt_eq_gt2 _]), fun _ _ => by exact r _ _⟩
lemma eq_gt_eq_gt2 (h : ExistsFintypeBoolCube s α Φ) (r : ι → κ) : ExistsFintypeBoolCube s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .aux45 _
lemma mul (h : ExistsFintypeBoolCube s α Φ) (h' : ExistsFintypeBoolCube s' α' Ψ) : ExistsFintypeBoolCube (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, fn186.mul
    (fn186.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .aux45 _))
    (fn186.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .aux45 _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma aux5 {J : Type} [Fintype J] {Φ : J → I → (BoolCube T → ι → F) → GroupRing} (h : ∀ j, ExistsFintypeBoolCube s α (Φ j)) :
    ExistsFintypeBoolCube (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, ExistsFintypeBoolCube (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (loc2 (s := 0) eq_gt_one2).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma aux16 [Fintype κ] {Φ : I → (BoolCube T → ι ⊕ κ → F) → GroupRing} (h : ExistsFintypeBoolCube s α Φ) :
    ExistsFintypeBoolCube (card κ + s) α fun i x => ∑ b : BoolCube T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, fn186.sum (fn186.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .aux45 _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma existsFintype_add_card_eq [Fintype κ] {Φ : I → (BoolCube T → ι ⊕ κ → F) → GroupRing} (h : ExistsFintypeBoolCube s α Φ) (c : I → BoolCube T → κ → F) :
    ExistsFintypeBoolCube s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    fn186.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .aux45 _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @ExistsFintypeBoolCube V _ _ _ s α Φ) : @ExistsFintypeBoolCube V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @field30.lift' V _ _ _ V V' h Θ q, r⟩
lemma eqEq8 [Fintype κ] (powLe : 10 ^ 8 ≤ T) {f : I → (BoolCube T × κ → F) → GroupRing} (h : ∀ i, DefStructImp (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    ExistsFintypeBoolCube (x * T ^ 4) (x * T ^ 2) fun i (y : BoolCube T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := fintypeAdd4 κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, fn186.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) powLe]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) powLe]
lemma aux43 [Fintype κ] (powLe : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (BoolCube T → ι ⊕ κ → F) → GroupRing} (H : ExistsFintypeBoolCube s α Φ)
    (r : μ → ι) (G : I → (BoolCube T × μ → F) → BoolCube T × κ → F) (h : ∀ i, Struct69 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : ExistsFintypeBoolCube (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((eqEq8 powLe (fun i => @eq_gt_eq_gt11 Val.fn283 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).eq_gt_eq_gt2
    (Sum.map r id)).mul H).aux16.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (indic_eq_indic (by simp [funext_iff]))).trans
      (sum_indic_eq_mul_eq2 (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end ExistsFintypeBoolCube

end
end CoreLib.Counting
