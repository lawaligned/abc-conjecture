import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d → ℝ)

private theorem inclOf_eq_gt_add_one_mem_wtLE3 (x : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) :
    inclOf p (addOneSection d r m) K (X x) ∈ wtLE p (addOneSection d r m) K ω (ω x) := by
  rw [inclOf, aeval_X, NSEq13.genPt_dep_coeff_eq (dep := addOneSection d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, wtLE, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change wdeg p ω (Finsupp.single _ _) ≤ ω x
  rw [wdeg, Finsupp.weight_single, nsmul_eq_mul]
  simp only [varWt, NSEq13.theoremVarTDep, addOneSection, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem inclOf_addOne_aevalSub_mem {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i) ≤ M) (hc : ω
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ≤ M) :
    inclOf p (addOneSection d r m) K (aevalSubDef K d r h i) ∈
      wtLE p (addOneSection d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := mem_wtLE_dep3 (inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := K) (m := m) ω x) hx
  rw [aevalSubDef, ← AlgHom.comp_apply]
  refine mem_wtLE_dep_mul _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem inclOf_addOne_powMul_mem_wtLE_addOne_mul (κ δ : ℕ) (i : Fin d) :
    inclOf p (addOneSection d r m) K (powMulPowRenamingGroupMul K d r κ δ i) ∈
      wtLE p (addOneSection d r m) K ω (δ * ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) + renamingGroupAddOne d κ i *
        (ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i'))) :=
            by
  have hX (x) := inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := K) (m := m) ω x
  simp only [powMulPowRenamingGroupMul, map_mul, map_pow, map_prod]
  convert mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hX _) δ) (pow_mem_wtLE_dep (hX _) _))
    (pow_mem_wtLE_dep (prod_mem_wtLE_dep_sum_mem _ _ _
        fun i' _ => hX (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i')) (renamingGroupAddOne d κ i)) using 2
  ring

private theorem inclOf_addOne_prodFin_mem {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (h6 : j ≤ d) (ha : ∀ i, ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i) ≤ M)
    (hc : ∀ i, ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ≤ M)
    (hE : ∀ i, ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c,
        i') ≤ E) :
    inclOf p (addOneSection d r m) K (prodFin K d r h κ δ j) ∈
      wtLE p (addOneSection d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (Arithmetic2.NSFactPrimeField.RenamingGroup d κ (k + 1) : ℝ)) := by
  rw [prodFin, map_mul, map_prod, map_prod]
  refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add
    (prod_mem_wtLE_dep_sum_mem _ _ (fun _ => δ * M) fun i _ => inclOf_addOne_aevalSub_mem ω hh i (ha i) (hc i))
    (prod_mem_wtLE_dep_sum_mem _ _ (fun i => δ * M + renamingGroupAddOne d κ i * E) fun i _ =>
      mem_wtLE_dep3 (inclOf_addOne_powMul_mem_wtLE_addOne_mul ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (renamingGroupAddOne d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (Arithmetic2.NSFactPrimeField.RenamingGroup d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (Arithmetic2.NSFactPrimeField.RenamingGroup d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h8 : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * h8

end Weights

private theorem prod_mem_erase_pow {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem inclOf_addOne_prodFin_fbar (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (Fbar p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (h6 : j ≤ d) :
    inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ j) ∈
            wtLE p (addOneSection d r m) _ 1 (Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ : ℝ) ∧
      inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ j) ∈
        wtLE p (addOneSection d r m) _ (fun x => τ x.1) (Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h8 (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine mem_wtLE_dep3 (inclOf_addOne_prodFin_mem (M := 1) (E := d) 1 hh κ (j + 1) h6
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [h8]) ?_
    have h1 := mul_sum_mem_range_renamingGroup_add_one hd κ (j + 1)
    have h2 := renamingGroup_le_renamingGroup2 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := mul_add_one_le_renamingGroup_add_one hd κ d
    have h4 : 2 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) ≤ 100 * d * r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), Arithmetic2.NSFactPrimeField.RenamingGroup d κ (k + 1) ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a) (max (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b) (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c)) := (hτ
      _).trans (le_max_left _ _)
    refine mem_wtLE_dep3 (inclOf_addOne_prodFin_mem (M := max (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a) (max (τ
        Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b) (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c)))
      (E := (d - 1) * τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m) (fun x => τ x.1) hh
      κ (j + 1) h6 (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [h8]; linarith) ?_
    rw [Arithmetic2.NSFactPrimeField.fn231]
    gcongr

theorem prodFin_eq_prod_pow (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    prodFin K d r h κ δ d =
      ∏ i, X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ addSumMem d κ δ i * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) ^
          renamingGroupSectionDef d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [prodFin, h0, h1, Finset.prod_empty, one_mul, powMulPowRenamingGroupMul, addSumMem,
    renamingGroupSectionDef, Finset.prod_mul_distrib, pow_add, prod_mem_erase_pow]
  ring

end ExplicitBounds2.NSAevalEqAeval
