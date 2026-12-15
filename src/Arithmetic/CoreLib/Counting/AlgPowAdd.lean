module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff
public import Arithmetic.CoreLib.Counting.FintypeImpGroupRing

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
attribute [local instance] Val.fn283
structure ImpFintypeBase (l : ℕ) where
  fn298 : Type
  fn294 : fn298 → Type
  [oneLe7 : Fintype fn298] [addLePow : ∀ k, Fintype (fn294 k)]
  base : ∀ k, (fn294 k → Term l) → GroupRing
attribute [instance] ImpFintypeBase.oneLe7 ImpFintypeBase.addLePow
def ImpFintypeBase.Pred7 {l} (𝓜 : ImpFintypeBase l) (Λ : Type) (f : (Λ → Term l) → GroupRing) : Prop :=
  ∃ (k : 𝓜.fn298) (arg : 𝓜.fn294 k → Option Λ) (sh : 𝓜.fn294 k → BoolCube l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def ExistsFintypeImpDecImp {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ Struct69 S μ
def IsSaturated {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace NSAux
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def Alg (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ Struct69 S μ
lemma Alg.mono (h : Alg M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : Alg M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, aux523 c h2⟩
lemma Alg.map (h : Alg M S ν) (g : N → α) : Alg M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma Alg.comp (h : Alg M S ν) (r : R → R') : Alg M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, eq_gt_eq_gt11 c (Sum.map r id)⟩
lemma Alg.const (n : N) : Alg 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    aux524 eq_gt_one2 fun _ => by simp [funext_iff]⟩
lemma Alg.piProd [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, Alg M S (ν i)) :
    Alg (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, aux524 (card_mul_eq_gt fun i => eq_gt_eq_gt11 (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma Alg.paired {ν' : (R → F) → α} (h : Alg M S ν) (h' : Alg M' S' ν') :
    Alg (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    aux524 (add_eq_gt_indic (eq_gt_eq_gt11 c (Sum.map id .inl)) (eq_gt_eq_gt11 c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma Alg.aux16 [Fintype ι] (h : Alg M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    Alg (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => invFunEncodeLemma_prj _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), encode, by simp,
    fun ω => (encode_invFun_eq_prj (hw _ _)).symm, ?_⟩
  have k := Struct69.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (eq_gt_eq_gt11 c (Sum.map Sum.inl id))
    (card_mul_add_eq (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => encode (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (card_mul_eq_gt fun j => mul_pow_card_eq (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [Unary.const _, Unary.aux45 _]
          · exact Unary.aux45 _)
        fun u => indic (encode (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (mul_card_add_one_mul_add_one (fun _ _ => Unary.aux45 _) fun _ => Unary.aux45 _))
  refine aux524 (aux523 k ?_) fun x => indic_eq_indic ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ encode_invFun_eq_prj (hw _ _), eq_invFun⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : Struct51 (Fin z) z}
lemma le286 (h : c ≤ c') : Γ.fn65 c ≤ Γ.fn65 c' := le285 h
lemma mul_le_add8 (n) : n * Γ.fn65 c ≤ Γ.fn65 (n + c) := mul_le_add7 n
lemma add_le_add17 {a b} (h : a ≤ Γ.fn65 c) (h' : b ≤ Γ.fn65 c') : a + b ≤ Γ.fn65 (2 + (c + c')) := add_le_add15 h h'
lemma pow_le11 : z ^ c ≤ Γ.fn65 c := pow_le10
def AlgPowAdd (Γ : Struct51 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := Alg (z ^ (c + 2)) (Γ.fn65 c) ν
def AlgLemmaMono (Γ : Struct51 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := Alg (Γ.fn65 c) (Γ.fn65 c) ν
lemma AlgPowAdd.mono (h : AlgPowAdd Γ c ν) (hc : c ≤ c') : AlgPowAdd Γ c' ν := Alg.mono h (pow_le_pow11 (by omega)) (le286 hc)
lemma AlgLemmaMono.mono (h : AlgLemmaMono Γ c ν) (hc : c ≤ c') : AlgLemmaMono Γ c' ν := Alg.mono h (le286 hc) (le286 hc)
lemma AlgPowAdd.algLemma_add (h : AlgPowAdd Γ c ν) : AlgLemmaMono Γ (c + 2) ν := Alg.mono h pow_le11 (le286 (by omega))
lemma AlgLemmaMono.up (h : AlgLemmaMono Γ c ν) : AlgLemmaMono (Γ.up c) 0 ν :=
  Alg.mono h (by simp [Struct51.up, Struct51.fn65]) (by simp [Struct51.up, Struct51.fn65])
lemma AlgPowAdd.map (h : AlgPowAdd Γ c ν) (g : N → α) : AlgPowAdd Γ c fun ω => g (ν ω) := Alg.map h g
lemma AlgPowAdd.congr (h : AlgPowAdd Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : AlgPowAdd Γ c ν' := by rwa [funext e]
lemma AlgPowAdd.comp (h : AlgPowAdd Γ c ν) (r : R → R') : AlgPowAdd Γ c fun ω => ν fun i => ω (r i) := Alg.comp h r
lemma AlgPowAdd.const (n : N) : AlgPowAdd Γ c fun _ : R → F => n := (Alg.const n).mono (pow_le_pow11 (c := 0) zero_le) zero_le
lemma AlgPowAdd.piProd [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, AlgPowAdd Γ c (ν i)) :
    AlgPowAdd Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (Alg.piProd h).mono (by rw [← pow_mul]; exact pow_le_pow11 (by nlinarith)) ((mul_le_add8 _).trans (le286 (by nlinarith)))
lemma AlgPowAdd.paired {ν' : (R → F) → α} (h : AlgPowAdd Γ c ν) (h' : AlgPowAdd Γ c' ν') :
    AlgPowAdd Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (Alg.paired h h').mono ((mul_le_pow_add5 le_rfl le_rfl).trans (pow_le_pow11 (by omega))) (add_le_add17 le_rfl le_rfl)
lemma AlgPowAdd.sum' [Fintype ι] (h : AlgPowAdd Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : Struct50 z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    Alg (2 * m) (Γ.fn65 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (Alg.aux16 h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((add_le_add17 le_rfl ((mul_le_pow_add5 (mul_le_pow_add5 (mul_le_pow_add5 (le_pow26 400)
    (add_le_pow_add3 hι (pow_le_pow11 (c := 0) le_rfl))) le_rfl) (k.trans (mul_le_pow_add5 (le_pow26 2) hm))).trans pow_le11)).trans (le286 (by omega)))
lemma AlgPowAdd.abs3 [Fintype ι] (h : AlgPowAdd Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : Struct50 z c' ι) :
    AlgPowAdd Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (pow_le_pow11 (c := 0) zero_le)).mono
    ((mul_le_pow_add5 (le_pow26 2) le_rfl).trans (pow_le_pow11 (by omega))) le_rfl
lemma AlgPowAdd.fn70 (r : R) : AlgPowAdd Γ 412 fun ω => ω r :=
  (((AlgPowAdd.const (c := 0) ()).abs3 (fun _ : Unit => r) (fun _ _ t => t = 1) (Struct50.fn274 _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma AlgPowAdd.up {n : (R → F) → ℕ} (h : AlgPowAdd Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    AlgPowAdd (Γ.up c') 0 n := by
  have := hz.out
  refine AlgPowAdd.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (Struct50.fn274 _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((le286 hc).trans (by simp [Struct51.up, Struct51.fn65]))) (by simp [hn])
lemma AlgLemmaMono.aux220 {p : (R → F) → Prop} (h : AlgLemmaMono Γ c ν) (hp : AlgPowAdd Γ c' p) (g : N → α) (d : α) :
    AlgLemmaMono Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (Struct50.fn274 _) (m := 1)
    (pow_le_pow11 (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).paired h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((mul_le_add8 2).trans (le286 (by omega : _ ≤ c + 2 * c' + 414)))
    ((add_le_add17 le_rfl le_rfl).trans (le286 (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [AlgLemmaMono] using this

end NSAux
end
end CoreLib.Counting
