module
public import Support.NSAux.FinFintypeImpAttributeFin

@[expose] public section

namespace NSExistsFinsetLe
open Finset NSAux31
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) fintypeInst {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def ExistsFinsetLe (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma ExistsFinsetLe.mono {φ : (Λ → W) → α} (h : ExistsFinsetLe A φ) (hA : A ≤ A') : ExistsFinsetLe A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma ExistsFinsetLe.ofData [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    ExistsFinsetLe A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma ExistsFinsetLe.one_one (i : Λ) (ψ : W → α) : ExistsFinsetLe 1 fun x => ψ (x i) :=
  ExistsFinsetLe.ofData (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma ExistsFinsetLe.one_one2 {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : ExistsFinsetLe A φ) (h' : ExistsFinsetLe A' ψ)
    (g : α → β → γ) : ExistsFinsetLe (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, x2, x3⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      x3 x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma ExistsFinsetLe.const (a : α) : ExistsFinsetLe A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma ExistsFinsetLe.aux45 (i : Λ) : ExistsFinsetLe 1 fun x : Λ → W => x i := ExistsFinsetLe.one_one i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma pow_le_pow11 (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma add_le_pow_add3 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := pow_le_pow11 (z := z) (c.le_add_right c'); have := pow_le_pow11 (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma mul_le_pow_add5 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma le_pow26 (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def Struct50 (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma Struct50.fn274 (ι : Type) [Fintype ι] : Struct50 z (Fintype.card ι) ι := le_pow26 _
lemma Struct50.fin : Struct50 z 1 (Fin z) := by simp [Struct50]
lemma Struct50.aux5 [Fintype ι] [Fintype α] (h : Struct50 z c ι) (h' : Struct50 z c' α) : Struct50 z (c + c') (ι × α) := by
  simpa [Struct50] using mul_le_pow_add5 h h'
lemma Struct50.aux16 [Fintype ι] [Fintype α] (h : Struct50 z c ι) (h' : Struct50 z c' α) :
    Struct50 z (c + c' + 1) (ι ⊕ α) := by simpa [Struct50] using add_le_pow_add3 h h'
lemma Struct50.mono [Fintype ι] (h : Struct50 z c ι) (h' : c ≤ c') : Struct50 z c' ι := le_trans h (pow_le_pow11 h')

end
end NSExistsFinsetLe
