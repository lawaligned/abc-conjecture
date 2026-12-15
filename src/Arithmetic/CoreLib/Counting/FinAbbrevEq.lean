module

public import Arithmetic.CoreLib.Counting.ElimOneEq
public import Arithmetic.CoreLib.Counting.F670928AddEq
public import Arithmetic.CoreLib.Counting.EqGtIndicInrOfExistsFintypeMul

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

structure Struct67 where
  (T' l T H π b field70 field99 field65 k₀ : ℕ)
  ε : BoolCube T' × BoolCube (l + 1) ≃+ BoolCube T
  (fn293 field48 fn290 : Type)
  [oneLe7 : Fintype fn293] [addLePow : Fintype field48] [oneLeField2 : Fintype fn290]
  ψ : (BoolCube T × Fin (H + 1) × Fin π → Fin b → F) → BoolCube T × Fin (H + 1) × Fin π →
    BoolCube T × (Fin (H + 1) × Fin π ⊕ Fin field70)
  cn : Fin (H + 1) × Fin π ⊕ Fin field99 × Bool ⊕ Fin field65 ↪ BoolCube T
attribute [instance] Struct67.oneLe7 Struct67.addLePow Struct67.oneLeField2

namespace Struct67
variable (𝓛 : Struct67)
abbrev finAddOneFinAbbrev := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev bool := BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65)
abbrev boolCubeFinAdd := BoolCube 𝓛.T × Fin (𝓛.H + 1) × 𝓛.fn293
abbrev finAbbrevEq := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev finAbbrevEqFinBool := Fin 𝓛.field70 ⊕ Fin 𝓛.field99 ⊕ Fin 𝓛.field65
abbrev abbrev2 := 𝓛.fn293 × 𝓛.fn290 ⊕ Fin 𝓛.π ⊕ Fin 𝓛.field70 ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65
abbrev boolFinAbbrevAbbrev := 𝓛.fn293 × 𝓛.field48 ⊕ 𝓛.abbrev2 × (Bool ⊕ 𝓛.finAbbrevEq)
abbrev Pred36 := 𝓛.boolFinAbbrevAbbrev ⊕ 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × BoolCube 𝓛.l
abbrev finBoolCubeAbbrev := Fin 𝓛.H × Fin 𝓛.π × BoolCube 𝓛.l
abbrev boolCubeImpFinAdd := BoolCube 𝓛.T → 𝓛.finAddOneFinAbbrev × BoolCube 𝓛.l → F
abbrev boolCubeImpFin := BoolCube 𝓛.T → Fin 𝓛.π × BoolCube 𝓛.l → F
abbrev boolCubeImpFinBoolCubeAdd := BoolCube 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1) → F
abbrev fn3 := BoolCube (𝓛.l + 1) × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65)
abbrev boolCubeAddOneDefEqGt := 𝓛.field48 ⊕ 𝓛.fn290 × BoolCube (𝓛.l + 1)

def eqGtOneEqGt (c : Fin (𝓛.H + 1)) : 𝓛.boolCubeImpFinAdd ≃ 𝓛.boolCubeImpFin × (BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def eqEq10 (n : 𝓛.bool) : 𝓛.finAbbrevEq → F := Sum.elim n.1 (𝓛.cn n.2)
def symmOneSymmOneDef (x : BoolCube 𝓛.T → 𝓛.fn3 → F) (o : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65)) : Term (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def fn230 (s : F) (x : BoolCube 𝓛.T → 𝓛.fn3 → F) : 𝓛.boolCubeImpFinAdd := fun g p => 𝓛.symmOneSymmOneDef x (g, .inl p.1) (Fin.cons s p.2)
def FinAddOneAbsEncode : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | encode (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, encode (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → encode (k o) = p.1
def FintypeExistsBoolCube (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (BoolCube 𝓛.T → 𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ (𝓛.finAddOneFinAbbrev ⊕ 𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) × Kv → F) → GroupRing,
    @field30 Val.fn283 _ _ (c * card 𝓛.finAddOneFinAbbrev * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev | encode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev, encode (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = indic (∀ g p v, x g (.inr (.inr p, v)) = one3 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def elimEqGt5 (x : 𝓛.Pred36 → F) (sl : (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F) (i : 𝓛.abbrev2) (j : BoolCube (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def fn237 (Φ : (BoolCube 𝓛.T → 𝓛.fn293 × 𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) (x : BoolCube 𝓛.T → 𝓛.Pred36 → F) : GroupRing :=
  ∑ sl : BoolCube 𝓛.T → (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F,
    indic (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (eqGtEqBoolCube (fun g (p : 𝓛.abbrev2 × ((Bool ⊕ 𝓛.finAbbrevEq) ⊕ BoolCube (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.elimEqGt5 (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end Struct67

def prodEqGtStructureImpSrc {T : ℕ} {J boolCubeAddOneDefEqGt : Type} [Fintype J] (E : (boolCubeAddOneDefEqGt → F) → GroupRing) (x : BoolCube T → J × boolCubeAddOneDefEqGt → F) : GroupRing :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure ImpSrcImp (𝓛 : Struct67) where
  boolCubeImpField : 𝓛.boolCubeFinAdd → 𝓛.field48 → F
  src : 𝓛.boolCubeFinAdd → 𝓛.fn290 → Option 𝓛.bool

namespace ImpSrcImp
variable {𝓛 : Struct67} (p : ImpSrcImp 𝓛)
def existsSrcOne (n : 𝓛.bool) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.boolCubeFinAdd × 𝓛.fn290, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def fn68 (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) : Fin 𝓛.b → F := invFunEncodeLemma_prj 𝓛.b ((p.existsSrcOne (o.1, .inl o.2)).elim 0 Fin.val)
def IsValid : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.existsSrcOne (g, .inl q) ≠ none) ∧ (∀ g a, p.existsSrcOne (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.existsSrcOne (g, .inr (.inl (r, false))) = none ↔ p.existsSrcOne (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev | p.existsSrcOne (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) (w : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) → Term (𝓛.l + 1)) : GroupRing :=
  ∑ y : BoolCube 𝓛.T × Fin 𝓛.field99 → Term (𝓛.l + 1),
    indic (∀ t, p.existsSrcOne (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.boolCubeImpField j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def elimEqGt14 (c : Fin (𝓛.H + 1)) (g : BoolCube 𝓛.T) : 𝓛.abbrev2 → Option 𝓛.bool :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.fn68 o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.fn68 o = (g, .inr r) ∧ p.existsSrcOne (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.existsSrcOne (g, .inr u) = some c then some (g, .inr u) else none))
def eqGt22 (c : Fin (𝓛.H + 1)) (g : BoolCube 𝓛.T) : 𝓛.boolFinAbbrevAbbrev → F :=
  Sum.elim (fun k => p.boolCubeImpField (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => indic (p.elimEqGt14 c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.elimEqGt14 c g k.1).elim 0 𝓛.eqEq10)
def indicEqOne (s : F) (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (x sg : 𝓛.boolCubeImpFinAdd) : GroupRing :=
  indic (∀ g j, (∀ q, sg g (q, j) = one3 (fun _ => 1) (𝓛.ψ p.fn68) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = one3 (fun _ => 1) (𝓛.ψ p.fn68) (fun o => x o.1 (o.2, j)) (g, .inr r))
def indicInrInl (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (w : BoolCube 𝓛.T × Fin 𝓛.field65 → Term (𝓛.l + 1)) : GroupRing :=
  indic (∀ g j, (∀ r, p.existsSrcOne (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def fn197 (c : Fin (𝓛.H + 1)) (z : 𝓛.boolCubeImpFinBoolCubeAdd × 𝓛.boolCubeImpFin × 𝓛.boolCubeImpFin) (g : BoolCube 𝓛.T) : 𝓛.Pred36 → F :=
  Sum.elim (p.eqGt22 c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def eqGt24 (g : BoolCube 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.fn293) × (𝓛.field48 ⊕ 𝓛.fn290 × Option 𝓛.finAbbrevEq) ⊕
    (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.boolCubeImpField (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.eqEq10 n))
    fun k => (p.existsSrcOne (g, k.1)).elim 0 fun c => k.2.elim 1 (invFunEncodeLemma_prj 𝓛.b c)
end ImpSrcImp

structure GoodBoolCubeImp (𝓛 : Struct67) (x : ℕ) where
  good : (BoolCube 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  impImp : (BoolCube 𝓛.T → Fin 𝓛.k₀ → F) → ImpSrcImp 𝓛
  ok : ∀ κ, good κ → (impImp κ).IsValid
  fn : Struct69 (x * 2 ^ 𝓛.T) fun (κ : BoolCube 𝓛.T × Fin 𝓛.k₀ → F) (y : BoolCube 𝓛.T × Option _) =>
    indic (good fun g k => κ (g, k)) * y.2.elim 1 ((impImp fun g k => κ (g, k)).eqGt24 y.1)

def GoodBoolCubeImp.linForm {𝓛 : Struct67} {x : ℕ} (P : GoodBoolCubeImp 𝓛 x) (w : BoolCube 𝓛.T × Fin 𝓛.field65 → Term (𝓛.l + 1))
    (finBoolFin : Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 → F) → (BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F) → (BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F) → GroupRing)
    (xl b1 : 𝓛.boolCubeImpFinAdd) : GroupRing :=
  fn215 𝓛.eqGtOneEqGt (fun (γ : 𝓛.boolCubeImpFinBoolCubeAdd) x s => indic (P.good fun g k => γ g (.inl k)) *
      ((P.impImp fun g k => γ g (.inl k)).indicInrInl γ w * (P.impImp fun g k => γ g (.inl k)).indicEqOne 0 γ x s))
    (fun γ x s => (P.impImp fun g k => γ g (.inl k)).indicEqOne 1 γ x s)
    (fun c z => finBoolFin c ((P.impImp fun g k => z.1 g (.inl k)).fn197 c z)) xl b1

end
end CoreLib.Counting
