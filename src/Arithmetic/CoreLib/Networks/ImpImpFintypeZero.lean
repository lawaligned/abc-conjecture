module

public import Arithmetic.CoreLib.Networks.AbsInlEqGtAbsInl

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks

instance : fn242.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in fn242, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def structureImpImpFlat : Ultrafilter (ℕ × ℕ) := Ultrafilter.of fn242

structure ImpImpFintypeZero (F : Flat) (I : Finset BitIdx) (E : Finset ℝ) where
  Φ : ℕ × ℕ → ImpFintypeImp (BoolAbbrevFinset E)
  zeroLtOne : ∀ p, 0 < p.1 → (Φ p).G = Flat.halfPerimeter (absInlFalse6 E p.2 p.1)
  eqGtAbsInlOne : ∀ p S, (Φ p).g S = F.g fun v : S => absInlFalse6 E p.2 p.1 v
  le : ∀ p {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (defSumLogStruct T (absInlFalse6 E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ), s.AndAnd (Local2 I E) →
    ∃ K : ℝ, ∀ᶠ p in fn242, |cardMulSSup (Φ p) s I p.2 p.1| ≤ K

open Classical in
def ImpImpFintypeZero.q {F : Flat} {I : Finset BitIdx} {E : Finset ℝ} (Φ : ImpImpFintypeZero F I E) : ImpImpImpStructure BitIdx := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (structureImpImpFlat : Filter (ℕ × ℕ)) fun p => cardMulSSup (Φ.Φ p) s I p.2 p.1
  else 0

theorem ImpImpFintypeZero.tendsto_eq_gt_cardMul {F : Flat} {I : Finset BitIdx} {E : Finset ℝ} (Φ : ImpImpFintypeZero F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) :
    Tendsto (fun p => cardMulSSup (Φ.Φ p) s I p.2 p.1) structureImpImpFlat (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (structureImpImpFlat : Filter (ℕ × ℕ)), cardMulSSup (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (structureImpImpFlat.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [ImpImpFintypeZero.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section field133
variable (I : Finset BitIdx) (E : Finset ℝ) (f : ImpImpImpStructure BitIdx)

def FintypeDecidableEqFintype11 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.AndAnd (Local2 I E) → s'.AndAnd (Local2 I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def FintypeDecidableEqFintype12 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 BitIdx ρ' κ'), s.AndAnd (Local2 I E) →
  s'.AndAnd (Local2 I E) → (s.fn246 u s').AndAnd (Local2 I E) → f (s.aux16 s') ≤ f (s.fn246 u s')

def FintypeDecidableEqFintypeDecidableEqImpImp (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : ImpImp4 BitIdx ρ κ) (i : κ), s.AndAnd (Local2 I E) → (s.eqEqEq2 i ℓ 1).AndAnd (Local2 I E) → f (s.eqEqEq2 i ℓ 1) = f s

def FintypeDecidableEqFintype17 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (g : Equiv.Perm (Sample BitIdx)), s.AndAnd (Local2 I E) →
  s'.AndAnd (Local2 I E) → Renaming g I → f ((s.eqGtDefDefRescaleImpImp (VarPath.move g)).aux16 s') = f (s.aux16 s')

def FintypeDecidableEqFintype16 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (I₁ I₂ : Finset BitIdx) (x' : VarPath BitIdx),
  s.AndAnd (Local2 I E) → s'.AndAnd (Local2 I E) → s.Supported I₁ → Local2 I E x' → x'.Tame I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.eqGtDefDefRescaleImpImp fun x => x.add x').aux16 s') = f (s.aux16 s')

def FintypeDecidableEqFintype14 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (c : ℝ), s.AndAnd (Local2 I E) → s'.AndAnd (Local2 I E) →
  f ((s.defRescaleByImpImp fun i => s.β i + c).aux16 s') = f (s.aux16 s') + Fintype.card ρ * c

def FintypeDecidableEqFintype19 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ'), s.AndAnd (Local2 I E) → s'.AndAnd (Local2 I E) →
  f (s.aux16 s') ≤ f s + f s'

def FintypeDecidableEqFintype13 : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ),
  s.AndAnd (Local2 I E) → f (s.aux16 s) = 2 * f s

def FintypeDecidableEqFintype18 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ'), s.AndAnd (Local2 I E) → s'.AndAnd (Local2 I E) →
  f (s.aux16 s') = f s + f s'

def FintypeDecidableEqImpVarPathBitIdx : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → VarPath BitIdx) (β : ρ → ℝ),
  (∀ j, Local2 I E (x j)) → f (ImpImp4.fn264 x β) = ∑ j, β j

def FintypeDecidableEqFintype21 (J : ImpImpImpStructure BitIdx) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ),
  s.AndAnd (Local2 I E) → f s ≤ J s

def FintypeDecidableEqFintype15 (J : ImpImpImpStructure BitIdx) (P : Finset ℕ) (Δ : ℕ → ImpImpImpStructure BitIdx) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ), s.AndAnd (Local2 I E) →
    ∀ ε > 0, ∃ sh w, AddSumMul J s sh ∧ NonnegZeroLe2 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ sumMulLog s.v w + ε

structure MonoPrimeMove (J : ImpImpImpStructure BitIdx) (ℓ : ℕ) : Prop where
  mono : FintypeDecidableEqFintype11 I E f
  fn103 : FintypeDecidableEqFintype12 I E f
  prime : FintypeDecidableEqFintypeDecidableEqImpImp I E f ℓ
  move : FintypeDecidableEqFintype17 I E f
  context : FintypeDecidableEqFintype16 I E f
  raise : FintypeDecidableEqFintype14 I E f
  le : FintypeDecidableEqFintype21 I E f J
end field133

end CoreLib.Networks
