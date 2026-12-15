import Arithmetic.ExplicitBounds.NSAevalEqAeval.InclOfAddOneAevalSubFinImpMvPolynomial
import Arithmetic.ExplicitBounds.NSAevalEqAeval.LtRenamingGroupAddOne

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)

section Helpers

variable {p : ℕ}

private theorem mem_null_add_one [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Alg K fun _ : ι => n}
    {j : ℕ} {x : Alg K fun _ : ι => n} (h1 : x ∈ wtLE p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ wtLE p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic2.relSpan p K n k rr ⊔
      Arithmetic2.null p K n k rr τ γ U j) * wtLE p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem mem_mul2 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem eqGt_mem_mul_wtLE [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (Fbar p) (Alg (Fbar p) (addOneAbbrev r m))}
    {M' : Submodule (Fbar p) (Alg (Fbar p) (addOneSection d r m))}
    (hM : M.map (eqGtGenPt p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : Alg (Fbar p) (addOneAbbrev r m)}
    (hx : x ∈ M * wtLE p (addOneAbbrev r m) _ 1 a) :
    eqGtGenPt p _ d r m i x ∈ M' * wtLE p (addOneSection d r m) _ 1 a := by
  have hN : (wtLE p (addOneAbbrev r m) (Fbar p) 1 a).map (eqGtGenPt p _ d r m i).toLinearMap ≤
      wtLE p (addOneSection d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => eqGt_mem_wtLE_addOne p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (eqGtGenPt p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact mem_mul2 hM hN hx'

private theorem eqGt_mem_span_eqGt [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (Alg (Fbar p) (addOneAbbrev r m))) (a b : ℝ) {x : Alg (Fbar p) (addOneAbbrev r m)}
    (hx : x ∈ Submodule.span _ S * wtLE p (addOneAbbrev r m) _ 1 a ⊔
      relSpanAddOne p (Fbar p) r m k * wtLE p (addOneAbbrev r m) _ 1 b) :
    eqGtGenPt p _ d r m i x ∈
      Submodule.span _ ((eqGtGenPt p _ d r m i).toLinearMap '' S) *
          wtLE p (addOneSection d r m) _ 1 a ⊔
        relSpanAddOneAevalEqDef p (Fbar p) d r m k * wtLE p (addOneSection d r m) _ 1 b := by
  obtain ⟨u, hu, v, fn94, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (eqGt_mem_mul_wtLE i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (eqGt_mem_mul_wtLE i (relSpan_fbar_map_eqGt p d r m k i) fn94))

private theorem span_fbar_inclOf_pow [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (Fbar p) {inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 ^ G} ⊔
        relSpanAddOne p (Fbar p) r m k).map (eqGtGenPt p _ d r m i).toLinearMap ≤
      Submodule.span (Fbar p) {inclOf p (addOneSection d r m) _ (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235, i)) ^ G} ⊔
        relSpanAddOneAevalEqDef p (Fbar p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (relSpan_fbar_map_eqGt p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, inclOfSectionVariable, eqGt_inclOf_addOne_eq, rename_X]

private theorem prod_mem_nullEq_fbar [Fact p.Prime] {d r s l m κ k : ℕ} (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ)
    (hk : d * (mulPowMulMulAddMul r s l m + Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → Alg (Fbar p) (addOneSection d r m))
    (hg : ∀ i, g i ∈ wtLE p (addOneSection d r m) _ 1 (mulPowMulMulAddMul r s l m) ∧
      g i ∈ wtLE p (addOneSection d r m) _ (fun x => τ x.1) (mulMulAddMulAddMul r s l m τ) ∧
      g i ∈ (Submodule.span _
          {inclOf p (addOneSection d r m) (Fbar p) (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235, i)) ^ (Arithmetic2.NSFactPrimeField.mulAddOne4
              m * (l - (2 * s + 1)))} ⊔
        relSpanAddOneAevalEqDef p _ d r m k) *
          wtLE p (addOneSection d r m) _ 1 (mulPowMulMulAddMul r s l m)) :
    ∏ i, g i ∈ Arithmetic2.NSFactPrimeField.nullEqFin p (Fbar p) d r m k τ (Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ) (Arithmetic2.NSFactPrimeField.absZeroEq26 d s l m κ)
        1 := by
  classical
  set G := Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ mulPowMulMulAddMul r s l m := Nat.cast_nonneg _
  have h8 : (d : ℝ) * (mulPowMulMulAddMul r s l m + G) ≤ k := by exact_mod_cast hk
  have h6 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (Fbar p)
      {inclOf p (addOneSection d r m) (Fbar p) (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235, i)) ^ G} ≤
        wtLE p (addOneSection d r m) _ 1 G := fun i => by
    have hX : inclOf p (addOneSection d r m) (Fbar p) (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235, i)) ∈
        wtLE p (addOneSection d r m) _ 1 1 := by
      simpa using inclOf_dep_mem_wtLE (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (Fbar p) (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using pow_mem_wtLE_dep hX G)
  have hy : ∀ i, g i ∈ Submodule.span (Fbar p)
      {inclOf p (addOneSection d r m) (Fbar p) (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235, i)) ^ G} *
        wtLE p (addOneSection d r m) _ 1 (mulPowMulMulAddMul r s l m) ⊔
      relSpanAddOneAevalEqDef p _ d r m k *
        wtLE p (addOneSection d r m) _ 1 (mulPowMulMulAddMul r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (prod_mem_le_wtLE (relSpanAddOneAevalEqDef p _ d r m k) _ g
    (β := G + mulPowMulMulAddMul r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine mem_null_add_one (rr := aevalEqGtGenPtRel p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine mem_wtLE_dep3 (prod_mem_wtLE_dep_sum_mem _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg h6 hG]
  · refine mem_wtLE_dep3 (prod_mem_wtLE_dep_sum_mem _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Arithmetic2.NSFactPrimeField.fn231,
      mulMulAddMulAddMul]
    push_cast; ring
  · obtain ⟨u, hu, v, fn94, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul2 ?_ (wtLE2 (by nlinarith [mul_nonneg h6 hG])) hu)
      (mem_mul2 (le_sup_right.trans le_sup_left) (wtLE2 (by linarith)) fn94)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem inclOf_addOne_prodFin_fbar_zero_mem_nullEq (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (Fbar p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (h8 : inclOf p _ (Fbar p) h ∈ spanAbsExistsMemExists p (Fbar p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ 0) ∈
      (Arithmetic2.NSFactPrimeField.nullEqFin p (Fbar p) d r m k τ (Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ) (Arithmetic2.NSFactPrimeField.absZeroEq26 d s l m κ) 1 ⊔
          relSpanAddOneAevalEqDef p (Fbar p) d r m k) *
        wtLE p (addOneSection d r m) _ 1 ((Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨x2, -, x3⟩ := pow_lt_mulPow_and s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := inclOf p (addOneAbbrev r m) _
    (aeval (![X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a] : Fin 2 → MvPolynomial
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Fbar p)) h)
  have x4 := inclOf_addOne_aeval_sub_fin_imp_mvPolynomial p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    h8
  have h9 : inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ 0) =
      ∏ i, eqGtGenPt p _ d r m i y := by
    simp [prodFin, y, eqGt_inclOf_addOne_eq, aevalSub_eq_rename_eq]
  rw [h9]
  have hg0 : (0 : ℝ) ≤ mulAddMulSub r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ mulPowMulMulAddMul r s l m := Nat.cast_nonneg _
  have h10 : (0 : ℝ) ≤ r * δ := by positivity
  have h6 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (Fbar p) ((eqGtGenPt p _ d r m i).toLinearMap '' absMemSpan p r s l m k τ) ≤
        wtLE p (addOneSection d r m) _ 1 (mulPowMulMulAddMul r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact eqGt_mem_wtLE_addOne p d r m i 1 _ Q hQ.2.1)
  have hP := (prod_mem_le_wtLE (relSpanAddOneAevalEqDef p _ d r m k)
    (fun i => Submodule.span _ ((eqGtGenPt p _ d r m i).toLinearMap '' absMemSpan p r s l m k τ))
    (fun i => eqGtGenPt p _ d r m i y)
    (β := mulPowMulMulAddMul r s l m + (2 * mulAddMulSub r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => eqGt_mem_span_eqGt d r m k i _ _ _ x4)
    (fun i => eqGt_mem_wtLE_addOne p d r m i 1 _ _ (inclOf_addOne_aeval_sub p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (mul_mulPow_add_mul d r s l m κ δ hd hr hδ)
  push_cast at hb
  have field19 : ∏ i, Submodule.span (Fbar p)
      ((eqGtGenPt p _ d r m i).toLinearMap '' absMemSpan p r s l m k τ) ≤
        Arithmetic2.NSFactPrimeField.nullEqFin p (Fbar p) d r m k τ (Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ) (Arithmetic2.NSFactPrimeField.absZeroEq26 d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine prod_mem_nullEq_fbar τ ((mul_mulPow_add_mulAdd d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h11⟩ := hg (Finset.mem_univ i)
    rw [← h11]
    exact ⟨eqGt_mem_wtLE_addOne p d r m i 1 _ Q hQ.2.1, eqGt_mem_wtLE_addOne p d r m i τ _ Q hQ.2.2,
      eqGt_mem_mul_wtLE i (span_fbar_inclOf_pow d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, fn94, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_mul2 (field19.trans le_sup_left) (wtLE2 ?_) hu)
    (mem_mul2 le_sup_right (wtLE2 ?_) fn94)
  · nlinarith [mul_nonneg h6 hK0]
  · nlinarith

end ExplicitBounds2.NSAevalEqAeval
