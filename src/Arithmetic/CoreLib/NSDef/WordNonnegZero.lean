module

public import Arithmetic.CoreLib.NSFinMulTheorem.CastMatSubSumEqSubSum
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSDef3
open GlobalSystem LatticeSystem.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem spread_piProd_eq_gt (S T : M.Sub ι) :
    ModularVal.spread (LatticeSystem.Sub.piProd fun _ : J => S : M.Sub (ι × J)) (LatticeSystem.Sub.piProd fun _ : J => T) =
      Fintype.card J * ModularVal.spread S T := by
  simp only [ModularVal.spread, FinSystem.eq_dimOf, ← piProd_eq_gt_eq, ← piProd_eq_gt_eq_piProd, FinSystem.dimOf_piProd_sub_eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem spread_top_sub_oplus (S T : M.Sub κ) :
    ModularVal.spread ((⊤ : M.Sub ι).oplus S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).oplus T) = ModularVal.spread S T := by
  simp only [ModularVal.spread, FinSystem.eq_dimOf, ← oplus_eq_oplus, oplus_eq_oplus2, FinSystem.dimOf_oplus_sub_eq, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def fn97 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * mulLogMul (m + n)

variable {A : GlobalSystem} (d : DegreeFn A) {I : Nat.Primes → Type}

structure WordNonnegZero (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.Struct70 S
  nonneg : ∀ P, 0 ≤ ε P
  field64 : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  imp2 : ∀ P i, ModularVal.spread (A.red P S) (X P i) ≤ 2 * ε P

theorem deg_add_sum_mem {S : A.M.Sub ι} (hS : A.Struct70 S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : AbsLeDef (castMat ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.relInclOfMapCastMatInclOf P t S * Real.log P - fn97 (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (aux23 t S) + d.deg (botEq t S) := by
  have fn269 := d.degAdd_sub_degAdd_botEq (Struct24.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.prodOne_le_dimOf_eq hS (zero_lt_one.trans_le hN) ht
  have rank : FinSystem.dimOf (aux23 t S) ≤ Fintype.card κ :=
    (FinSystem.dimOf_le_dimOf2 le_top).trans_eq (by rw [FinSystem.dimOf_top_sub_eq, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.degAdd_triv_eq_deg, mul_comm (Real.log _) (A.relInclOfMapCastMatInclOf _ _ _)] at fn269
  rw [d.prodOne_castMat_eq hS] at law
  rw [fn97]
  linarith

namespace WordNonnegZero
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : WordNonnegZero d S X ε β) (le : β ≤ β') : WordNonnegZero d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.field64 s).trans le, h.imp2⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : WordNonnegZero d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    WordNonnegZero d S X' ε β :=
  ⟨h.word, h.nonneg, h.field64, fun P i => eq P i ▸ h.imp2 P i⟩

theorem sub_deg_le (h : WordNonnegZero d S X ε β) : -d.deg S ≤ β := by simpa using h.field64 ∅

theorem sum_le7 (h : WordNonnegZero d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.field64 s, d.nonpos S h.word]

theorem aux10 (h : WordNonnegZero d S X ε β) (J : Type) [Fintype J] :
    WordNonnegZero d (LatticeSystem.Sub.piProd fun _ : J => S : A.M.Sub (ι × J)) (fun P i => LatticeSystem.Sub.piProd fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := struct_piProd_sub fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  field64 s := by
    simp only [d.deg_piProd_sub_eq_sum_deg fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.field64 s) (Nat.cast_nonneg _)
  imp2 P i := by
    rw [red_piProd_sub_eq, spread_piProd_eq_gt, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.imp2 P i) (Nat.cast_nonneg _)

theorem wordNonneg_aux_top_sub (h : WordNonnegZero d S X ε β) (κ : Type) [Fintype κ] :
    WordNonnegZero d (aux51 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).oplus (X P i)) ε β where
  word := struct_aux2 struct_top_sub h.word
  nonneg := h.nonneg
  field64 s := by
    rw [d.oplus _ _ struct_top_sub h.word, d.deg_top_sub_eq_zero, zero_add]
    exact h.field64 s
  imp2 P i := by
    rw [aux51, A.sub7, red_top_sub_eq, spread_top_sub_oplus]
    exact h.imp2 P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem aux23 (h : WordNonnegZero d S X ε β) (hN : 1 ≤ N) (ht : AbsLeDef (castMat ℚ t) N) :
    WordNonnegZero d (aux23 t S) (fun P i => (X P i).map (castMat _ t)) (fun P => ε P + A.relInclOfMapCastMatInclOf P t S)
      (β + fn97 (Fintype.card ι) (Fintype.card κ) N) where
  word := struct_map_sub _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  field64 s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.field64 s, deg_add_sum_mem d h.word t hN ht s, d.nonpos _ (struct_botEq t h.word)]
  imp2 P i := by
    linarith [spread_red_aux_map P t S (X P i) (relIncl_ne P (d.summable t S h.word)), h.imp2 P i,
      ModularVal.zero_le_spread2 (A.red P (botEq t S)) (X P i ⊓ pullback (castMat _ t) ⊥)]

theorem botEq (h : WordNonnegZero d S X ε β) (hN : 1 ≤ N) (ht : AbsLeDef (castMat ℚ t) N) :
    WordNonnegZero d (botEq t S) (fun P i => X P i ⊓ pullback (castMat _ t) ⊥) (fun P => ε P + A.relInclOfMapCastMatInclOf P t S)
      (β + fn97 (Fintype.card ι) (Fintype.card κ) N) where
  word := struct_botEq t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  field64 s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.field64 s, deg_add_sum_mem d h.word t hN ht s, d.nonpos _ (struct_map_sub (castMat ℚ t) h.word)]
  imp2 P i := by
    linarith [spread_red_aux_map P t S (X P i) (relIncl_ne P (d.summable t S h.word)), h.imp2 P i,
      ModularVal.zero_le_spread2 (A.red P (GlobalSystem.aux23 t S)) ((X P i).map (castMat _ t) : (A.res P).M.Sub κ)]

theorem pullback (t : Matrix ι κ ℤ) (h : WordNonnegZero d S X ε β) (hN : 1 ≤ N) (ht : AbsLeDef (castMat ℚ t) N) :
    ∃ ε', WordNonnegZero d (S.pullback (castMat ℚ t) : A.M.Sub κ) (fun P i => (X P i).pullback (castMat _ t)) ε'
      (β + fn97 (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        fn97 (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : AbsLeDef (castMat ℚ (NSFinMulTheorem.sub_sumLog t)) N := by
    rintro k (i | j)
    · simpa [NSFinMulTheorem.sub_sumLog] using ht k i
    · by_cases h : k = j
      · simpa [NSFinMulTheorem.sub_sumLog, h] using hN
      · simpa [NSFinMulTheorem.sub_sumLog, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      castMat R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : AbsLeDef (castMat ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have h6 := ((h.wordNonneg_aux_top_sub κ).botEq (NSFinMulTheorem.sub_sumLog t) hN gate).aux23 _ le_rfl proj
  simp only [GlobalSystem.aux23, NSFinMulTheorem.botEq_subSum_aux_top, cast, NSFinMulTheorem.castMat_subSum_eq_subSum, NSFinMulTheorem.map_eq9, Fintype.card_sum] at h6
  exact ⟨_, h6⟩

end WordNonnegZero
end NSDef3
end CoreLib
