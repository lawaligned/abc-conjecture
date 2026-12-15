import Arithmetic.ExplicitBounds.NSMulDefLe.CardUnitFinLeMulPow
import Arithmetic.ExplicitBounds.NSMulDefLe.AbsInlMulLogLe
import Arithmetic.ExplicitBounds.NSMulDefLe.AbsInlLtZeroEqEval
import Arithmetic.ExplicitBounds.NSMulDefLe.EqFbarMemWtLE
import Arithmetic.ExplicitBounds.NSMulDefLe.FbarIntPtFbarEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib Arithmetic2 Arithmetic2.E CoreLib.JetTheory.Jet MvPolynomial

private theorem monotone_null {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Alg K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem powMul_pow {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, PowMulModEq q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem memNull3 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {n2 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (tendstoAtTop : 0 < J) (hC : ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (h6 : ∀ z', PowMulModEq q ((p : ℤ) ^ n) (absInlEq9 n k q J z u)
        (absInlEqGtDivMul n k q J τ z u) z' →
      ConstantTuple.MemNullFbar n s (mulPowDef k) p z' (absInlEqGtSumMem n k τ ρ u)
        (fun j f => X (ltZeroInrInl s j f)) g (absInlEq19 n k τ u) (addOneDiv k γ)) :
    ConstantTuple.MemNullFbar n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := powMul_pow (n := n) Fact.out hpq (absInlEq9 n k q J z u)
    (absInlEqGtDivMul n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (ModP.Fbar p) n k (aevalGenPtEq p n ρ) τ γ
      (inclOfMapCastRingHom p n u g) j, ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, x2⟩ := eq_fbar_mem_wtLE hn hι hκ hφ hnk hs tendstoAtTop hC p
      (by omega) hb
    exact fbar_intPt_fbar_eq k hn J z u τ hpq _ hle hz'
      (h6 z' hz' _ (monotone_null (by omega : j + 1 ≤ s) x2))

end ExplicitBounds2.NSMulDefLe
