module

public import Arithmetic.CoreLib.Counting.ExistsSignTypeEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  field61 : Type
  [fin : Fintype field61]
  var : field61 → ℕ
  φ : field61 → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.fn283 : Val := ⟨0, Empty, nofun, nofun⟩
def Val.IsValid (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.field61, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.Struct57 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.field61) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.field61, V'.Struct57 (V.var t) (V.φ t)

section
variable [V : Val]
abbrev fn294 := Fin 3 ⊕ Fin V.a
abbrev finImpSignType := ((Fin 3 → F) → SignType) ⊕ V.field61 × (F → F) × (Fin V.a → F → F)
def finImpSignType.ev (f : finImpSignType) (v : fn294 → F) : GroupRing :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def fn163 {ι : Type} (s : ℕ) (Φ : (ι → F) → GroupRing) : Prop :=
  ∃ (A α1 : Type) (_ : Fintype A) (_ : Fintype α1) (arg : α1 → fn294 → ι ⊕ A) (rel : α1 → finImpSignType),
    card A ≤ s ∧ card α1 ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def field30 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (BoolCube T → ι → F) → GroupRing) : Prop :=
  ∃ (A α1 : Type) (_ : Fintype A) (_ : Fintype α1) (arg : α1 → fn294 → BoolCube T × (ι ⊕ A)) (rel : α1 → finImpSignType),
    card A ≤ s ∧ card α1 ≤ s ∧ ∀ x, Θ x = ∑ u : BoolCube T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def ExistsFintypeBoolCube {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (BoolCube T → ι → F) → GroupRing) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (BoolCube T → D ⊕ ι → F) → GroupRing) (d : I → BoolCube T → D → F), card D ≤ α ∧ field30 s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev ExistsFintypeUnitEq {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (BoolCube T → ι → F) → GroupRing) : Prop := ExistsFintypeBoolCube s α fun _ : Unit => Φ

abbrev Term (l : ℕ) := BoolCube l → F
def BoolCubeImpEqGtEq {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → Term l) → GroupRing) : Prop :=
  fn163 s fun x : ι × BoolCube l → F => f fun i p => x (i, p)
end

abbrev DefStructImp {ι : Type} (s : ℕ) (Φ : (ι → F) → GroupRing) : Prop := @fn163 Val.fn283 ι s Φ
def Struct69 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  DefStructImp s fun x : ι ⊕ κ → F => indic ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end CoreLib.Counting
