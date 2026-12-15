module

public import Arithmetic.CoreLib.Networks.OneOneEqExpSubAddPowMul
public import Arithmetic.CoreLib.ISupAlongEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

def aux48 (x : VarPath BitIdx) (y : ℝ) : VarPath BitIdx := if y ≤ 0 then VarPath.trivObj else x.rescaleBy y

def field45 (I : Finset BitIdx) (x : VarPath BitIdx) : Prop := x.PosPath ∧ x.Tame I

def field41 (I : Finset BitIdx) (x : VarPath BitIdx) : ℝ := √(VarPath.innerOn I x x)

structure MoveFintypeImp (r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) : Prop where
  struct : r.Struct55
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (Sample BitIdx)), (∀ k, (b k).c.PosPath) → (∀ i, (a i).c.PosPath) → IsRenaming g →
    r.N (Tag.map (VarPath.move g) ∘ b) (Tag.map (VarPath.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset BitIdx) (x : Bool → VarPath BitIdx), (∀ j, (x j).PosPath) → VarPath.TameAndTame I (x false) (x true) →
    field4 r (fun j => aux48 (x j)) (fun j => aux48 (x j)) fun j j' => VarPath.innerOn I (x j) (x j')
  add : ∀ (I I' : Finset BitIdx) (x x' : VarPath BitIdx), field45 I x → field45 I' x' → Disjoint I I' →
    field4 r (fun j => aux48 (![x, x', x.add x'] j)) (fun j => aux48 (![x, x', x.add x'] j))
      !![VarPath.innerOn I x x, 0, VarPath.innerOn I x x;
        0, VarPath.innerOn I' x' x', VarPath.innerOn I' x' x';
        VarPath.innerOn I x x, VarPath.innerOn I' x' x', VarPath.innerOn I x x + VarPath.innerOn I' x' x']

structure VarPathBitIdxImp (r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) (I : Finset BitIdx) : Type 1 where
  C : Type
  R : Type
  r : FintypeImpTagNamespace C R
  pc : VarPath BitIdx → C
  pr : VarPath BitIdx → R
  field146 : VarPath BitIdx → ℝ → C
  sτ : VarPath BitIdx → ℝ → R
  struct : r.Struct55
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx))
    (m : Matrix κ ι ℚ), (∀ k, field45 I (b k).c) → (∀ i, field45 I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, field45 I x → 0 < field41 I x →
    Struct32 r (pc VarPath.trivObj) (fun y => pr (aux48 x y)) (field41 I x) b (field146 x b)
  target : ∀ x b, field45 I x → 0 < field41 I x →
    Struct37 r (pr VarPath.trivObj) (fun y => pc (aux48 x y)) (field41 I x) b (sτ x b)
  aux52 : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c : ℝ), 0 ≤ c →
    (∀ i, a i = pc VarPath.trivObj ∨ ∃ x b, field45 I x ∧ 0 < field41 I x ∧ a i = field146 x b) →
    (r.N (fun _ : ρ => ⟨pr VarPath.trivObj, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc VarPath.trivObj, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr VarPath.trivObj, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ
  field59 : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c : ℝ), 0 ≤ c →
    (∀ k, b k = pr VarPath.trivObj ∨ ∃ x β, field45 I x ∧ 0 < field41 I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr VarPath.trivObj, 0⟩) (fun _ : ρ => ⟨pc VarPath.trivObj, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc VarPath.trivObj, 0⟩) v + Fintype.card ρ

structure MulFintypeImp (r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) (I I' : Finset BitIdx) : Type 1 where
  A : VarPathBitIdxImp r₀ I
  B : VarPathBitIdxImp r₀ I'
  r : FintypeImpTagNamespace (A.C × B.C) (A.R × B.R)
  struct : r.Struct55
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx × VarPath BitIdx))
    (a : ι → Tag (VarPath BitIdx × VarPath BitIdx)) (m : Matrix κ ι ℚ), (∀ k, field45 I (b k).c.1 ∧ field45 I' (b k).c.2) →
    (∀ i, field45 I (a i).c.1 ∧ field45 I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  field169 : ∀ x b u', field45 I x → 0 < field41 I x → r.FintypeImpTag3 (A.field146 x b, u') (A.pc VarPath.trivObj, u')
  field170 : ∀ x b u, field45 I' x → 0 < field41 I' x → r.FintypeImpTag3 (u, B.field146 x b) (u, B.pc VarPath.trivObj)
  fintypeImp6 : ∀ x b τ', field45 I x → 0 < field41 I x → r.FintypeImpTag4 (A.sτ x b, τ') (A.pr VarPath.trivObj, τ')
  fintypeImp7 : ∀ x b τ, field45 I' x → 0 < field41 I' x → r.FintypeImpTag4 (τ, B.sτ x b) (τ, B.pr VarPath.trivObj)

abbrev zeroTrivObjZero {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (ρ : ZeroImpSubUnitImp r) (x : VarPath BitIdx) (c b : ℝ) : ρ.Sub Unit :=
  ρ.zero3 ⟨VarPath.trivObj, 0⟩ (aux48 x) c b

structure ZeroTrivObjZero {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (ρ : ZeroImpSubUnitImp r) where
  W : Zero3 ρ.M (ρ.U ⟨VarPath.trivObj, 0⟩ ⊔ ρ.K ⟨VarPath.trivObj, 0⟩) (ρ.K ⟨VarPath.trivObj, 0⟩)
  F : VarPath BitIdx → W.N.F
  step : ∀ x, x.PosPath → ∀ b, (F x).step b = W.read Unit (zeroTrivObjZero ρ x 0 b)

def eqGtTrivObj (r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ) (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨VarPath.trivObj, 0⟩) (fun i => ⟨aux48 (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end CoreLib.Networks
