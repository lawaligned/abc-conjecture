module

public import Arithmetic.CoreLib.Counting.Grid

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

namespace NSAnd2

lemma aux521 (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : GroupRing) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma mono_zero_eq_groupRing (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : GroupRing) := by
  rw [aux521, mono, Finsupp.single_zero]; exact mul_one _
lemma mono_zero_eq_zero (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma mono_zero_eq_indic (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = indic p * mono i a := by
  by_cases h : p <;> simp [h, mono_zero_eq_zero]

def ImpImp3 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, Unary (g · k)) → fn163 1 fun x => mono i (ψ (g x))

structure FinFintypeImp where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] FinFintypeImp.fin

lemma of_exists9 {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → FinFintypeImp) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.Struct57 i φ → ∀ m, ImpImp3 V i (T m).ψ := by
  obtain ⟨selMat⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (selMat m) = m := ⟨_, Function.leftInverse_invFun selMat.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine aux524 (fn163.eq10 hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (selMat m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact Unary.unary_eq_gt (fun _ => hg _) fun _ => Unary.const _
    · exact Unary.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (selMat m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def fn106 {eqGtOneSubWindowInd E : Type} (f : (eqGtOneSubWindowInd → F) → E → F) (y : eqGtOneSubWindowInd ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma eq_zero118 {eqGtOneSubWindowInd E : Type} (f : (eqGtOneSubWindowInd → F) → E → F) (y : eqGtOneSubWindowInd ⊕ E → F) : (fn106 f y).2 = 0 := by
  unfold fn106; split_ifs <;> rfl
lemma mono_elim_eq_indic {eqGtOneSubWindowInd E : Type} (i : ℕ) (f : (eqGtOneSubWindowInd → F) → E → F) (c : eqGtOneSubWindowInd → F) (a : E → F) :
    mono i (fn106 f (Sum.elim c a)) = indic (a = f c) :=
  (mono_zero_eq_indic ..).trans (by rw [mono_zero_eq_groupRing]; exact mul_one _)

variable [V : Val] {ι eqGtOneSubWindowInd E α1 J : Type} {s i : ℕ}

lemma card_add_card_add [Nonempty ι] [Fintype α1] [Fintype E] {f : (eqGtOneSubWindowInd → F) → E → F} (hf : ImpImp3 V i (fn106 f))
    {cd : (ι → F) → α1 → eqGtOneSubWindowInd → F} (hc : ∀ b k, Unary (cd · b k)) {Φ : (ι ⊕ α1 × E → F) → GroupRing} (h : fn163 s Φ) :
    fn163 (card (α1 × E) + (card α1 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := card_mul_eq_gt_prod fun b : α1 => hf (ι ⊕ α1 × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).eq_gt_eq_gt2 Sum.inl, Unary.aux45 _])
  refine aux524 (aux523 (elim_of_card_add (h1.mul h)) (by simp)) fun x => ?_
  simp only [mono_elim_eq_indic, Sum.elim_inl, Sum.elim_inr, prod_indic_eq_indic]
  rw [← sum_indic_eq_mul_eq2 (fun p : α1 × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma mul_card_add_one [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, Unary (a · j)) (Q : ℕ → Prop) :
    fn163 (4000 * (card J + 1)) fun x => indic (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (mul_card_add_one_eq_gt_indic (w := l + 1) (fun j => (ha j).eq_gt_eq_gt2 Sum.inl) fun k => Unary.aux45 (.inr k))
    (mul_pow_card_eq (fun k => Unary.aux45 (.inr k)) fun o => indic (Q (encode o)))) (fun x => invFunEncodeLemma_prj (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨eq_invFun h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : encode (invFunEncodeLemma_prj (l + 1) (wt (a x))) = wt (a x) := encode_invFun_eq_prj ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma pow_mul_card_add_mul_add_pow [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, Unary (act · j)) (fn94 : ∀ j, Unary (val · j))
    (ho : ∀ j, Unary (out · j)) : fn163 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      indic (∀ o, out x o = fn48 (act x · = 1) (val x) (ε o)) := by
  refine aux524 (aux523 (fintypeAct2 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => fn94 j) fun j _ => ho _) ?_) fun x => indic_eq_indic ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, eq588, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma eq_one_eq_zero [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : fn48 (a · = 1) v n = 0 :=
  @eq_zero117 Val.fn283 _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma eq_of_eq_one [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, fn48 (a · = 1) v (ε o) = fn48 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@eq592 Val.fn283 _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨fn262 (a · = 1) j, (@lt_abs Val.fn283 _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @eq594 Val.fn283 _ _ _ _ (a · = 1) _ _ hj] using this

end NSAnd2
end
end CoreLib.Counting
