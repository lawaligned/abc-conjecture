import Arithmetic.ExplicitBounds.NSAevalEqAeval.EqGtMemWtLEAddOne
import Arithmetic.ExplicitBounds.NSAevalEqAeval.TotalDegreeLeMulAndTotalDegreeLeAdd
import Arithmetic.ExplicitBounds.NSAevalEqAeval.LtRenamingGroupAddOne

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def leProdFin (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
  if j ≤ (i : ℕ) then aevalSubDef K d r h i else powMulPowRenamingGroupMul K d r κ δ i

private theorem prodFin_eq_prod_leProd (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    prodFin K d r h κ δ j = ∏ i, leProdFin (r := r) h κ δ j i := by
  simp only [prodFin, leProdFin, Finset.prod_ite, not_le]

private theorem prodFin_eq_aevalSub_mul (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    prodFin K d r h κ δ j = aevalSubDef K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, leProdFin (r := r) h κ δ j i ∧
      prodFin K d r h κ δ (j + 1) = powMulPowRenamingGroupMul K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, leProdFin (r := r) h κ δ j i := by
  simp only [prodFin_eq_prod_leProd]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [leProdFin], ?_⟩
  congr 1
  · simp [leProdFin]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h6 : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [leProdFin]
  split_ifs <;> first | rfl | omega

private theorem prod_mem_mvPolynomial_totalDegree_le (s : Finset (Fin d)) (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem aevalSub_totalDegree_le (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (aevalSubDef K d r h i).totalDegree ≤ δ := by
  have H : (aevalSubDef K d r h i).IsHomogeneous (1 * δ) := by
    rw [aevalSubDef, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem powMul_totalDegree_le_add (κ δ : ℕ) (i : Fin d) :
    (powMulPowRenamingGroupMul K d r κ δ i).totalDegree ≤
      δ + renamingGroupAddOne d κ i + renamingGroupAddOne d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (prod_mem_mvPolynomial_totalDegree_le _ _)

end Factors

private theorem inclOf_mem_wtLE_one {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : inclOf p dep K f ∈ wtLE p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    mem_wtLE_dep3 (inclOf_dep_mem_wtLE h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem renamingGroup_le_renamingGroup {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : Arithmetic2.NSFactPrimeField.RenamingGroup d κ i ≤
    Arithmetic2.NSFactPrimeField.RenamingGroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem mul_add_one_mul_renamingGroup_add_renamingGroup {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * Arithmetic2.NSFactPrimeField.RenamingGroup d κ j) + Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) * d + 3 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j +
        1) + κ ≤
      Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ / 2 := by
  have hG : Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) = 8 * d * Arithmetic2.NSFactPrimeField.RenamingGroup d κ j := by unfold Arithmetic2.NSFactPrimeField.RenamingGroup; ring
  have hκ : κ + 1 ≤ Arithmetic2.NSFactPrimeField.RenamingGroup d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have h6 : 8 * d * (κ + 1) ≤ Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have x2 := Nat.mul_le_mul_left (50 * d) (renamingGroup_le_renamingGroup hd κ (show j + 1 ≤ d + 1 by omega))
  have h8 : 50 * d * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), Arithmetic2.NSFactPrimeField.mulPowMulAddOne]
    calc 50 * d * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) * 2 = 100 * d * 1 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1) + Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * Arithmetic2.NSFactPrimeField.RenamingGroup d κ j ≤ Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) ≤ d * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem inclOf_addOne_prodFin_fbar_add_one_mem (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (Fbar p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ (j + 1)) ∈
      (Submodule.span (Fbar p)
          {(∏ i, inclOf p (addOneSection d r m) _ (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i))) ^ Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j +
              1)} ⊔
              relSpanAddOneAevalEqDef p (Fbar p) d r m k ⊔
        Submodule.span (Fbar p)
          {inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ j)}) *
      wtLE p (addOneSection d r m) _ 1 ((Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := mul_add_one_mul_renamingGroup_add_renamingGroup hd hr s l m κ hj
  obtain ⟨h6, h8⟩ := prodFin_eq_aevalSub_mul (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    totalDegree_le_mul_and_totalDegree_le_add (Fbar p) d r h δ (Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, leProdFin (K := Fbar p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r ×
      Fin d) (Fbar p))) ^ G
  have h9 :
      (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i₀) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) (Fbar p)) ^ G * C = (∏ i, X
          (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i)) (Finset.mem_univ i₀)]
  have key : prodFin (Fbar p) d r h κ δ (j + 1) =
      prodFin (Fbar p) d r h κ δ j * (C * Q₁) + (∏ i, X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i)) ^ G * (R * Q₂) +
        renameEqGtMapCastRingHom (Fbar p) d r 4 i₀ * (R * C * Q₃) + renameEqGtMapCastRingHom (Fbar p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : powMulPowRenamingGroupMul (Fbar p) d r κ δ i₀ = X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i₀) ^ δ * X
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i₀) ^ G * C := rfl
    rw [h8, h6, hm, hE, ← h9]
    ring
  have h10 : 1 ≤ k := by have := (pow_lt_mulPow_and s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : inclOf p (addOneSection d r m) _ (renameEqGtMapCastRingHom (Fbar p) d r t i₀) ∈
      relSpanAddOneAevalEqDef p (Fbar p) d r m k := by
    have := relSpan_fbar_map_eqGt p d r m k i₀
      (Submodule.mem_map_of_mem (inclOf_addOne_fbar_map p r m k t h10))
    rwa [AlgHom.toLinearMap_apply, eqGt_inclOf_addOne_eq] at this
  have x2 (i : Fin d) :
      (leProdFin (K := Fbar p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * Arithmetic2.NSFactPrimeField.RenamingGroup d κ j :=
          by
    unfold leProdFin
    split_ifs with hji
    · exact (aevalSub_totalDegree_le h hh i).trans (by omega)
    · refine (powMul_totalDegree_le_add κ δ i).trans ?_
      have := renamingGroup_le_renamingGroup hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold renamingGroupAddOne
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * Arithmetic2.NSFactPrimeField.RenamingGroup d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ x2 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (prod_mem_mvPolynomial_totalDegree_le _ _))
  have hD (y : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) (Fbar p)) (hy : y.totalDegree ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d
      r s l m κ / 2) :
      inclOf p (addOneSection d r m) _ y ∈
        wtLE p (addOneSection d r m) _ 1 ((Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ / 2 : ℕ) : ℝ) :=
    inclOf_mem_wtLE_one (fun _ ↦ Nat.succ_pos m) y hy
  have x3 := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end ExplicitBounds2.NSAevalEqAeval
