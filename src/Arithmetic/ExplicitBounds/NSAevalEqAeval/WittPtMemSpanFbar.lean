import Arithmetic.ExplicitBounds.NSAevalEqAeval.EqGtMemWtLEAddOne
import Arithmetic.ExplicitBounds.NSAevalEqAeval.WittPtMemWtLEAddOne
import Arithmetic.ExplicitBounds.NSAevalEqAeval.EqGtFbarMemWtLEAddOneOneAdd
import Arithmetic.ExplicitBounds.NSAevalEqAeval.OneEqGenPtAddOne

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)
open CoreLib.JetTheory.NSCoprime (ex)

private theorem monomial_one_alg_mem {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : Mon dep} {γ : ℝ} (h : wdeg p ω a ≤ γ) :
    (monomial a (1 : K) : Alg K dep) ∈ wtLE p dep K ω γ :=
  mem_wtLE_dep_iff.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem wdeg_eq_wdeg2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : Mon dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : wdeg p ω a = wdeg p ω' a := by
  simp only [wdeg, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v fn94 => by rw [h v fn94]

private def oneEqOneZeroOne {r m : ℕ} (w : VarT (addOneAbbrev r m)) :
    VarT (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow then 1 else 0, w.1.2), w.2⟩

private theorem wdeg_one_mapDomain_oneEq (p : ℕ) {r m : ℕ} (A : Mon (addOneAbbrev r m)) :
    wdeg p 1 (A.mapDomain oneEqOneZeroOne) = wdeg p 1 A := by
  simp only [wdeg, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def sumFinSum (p r m : ℕ) : Mon (addOneAbbrev r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (zeroSucc_posDefOneLeMon (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j)) ((ex r j - 1) * p ^ m)

private theorem inclOf_addOne_fbar_map_castRingHom_mul_eq (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    inclOf p (addOneAbbrev r m) (Fbar p) (map (Int.castRingHom _) (Arithmetic2.NSFactPrimeField.mul2 r)) =
      monomial (sumFinSum p r m) 1 := by
  simp only [sumFinSum, monomial_sum_one, ← X_pow_eq_monomial, Arithmetic2.NSFactPrimeField.mul2, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [inclOf, aeval_X, genPt, WittVector.coeff_mk, addOneAbbrev, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem smul_sumFin_le (p r m G : ℕ) {R : Mon (addOneAbbrev r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (zeroSucc_posDefOneLeMon (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j))) :
    G • sumFinSum p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, sumFinSum, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, zeroSucc_posDefOneLeMon (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', zeroSucc_posDefOneLeMon (m := m) (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v' j') = zeroSucc_posDefOneLeMon
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [zeroSucc_posDefOneLeMon] using congrArg (fun w : VarT (addOneAbbrev r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' fn94 => by simp [fn94],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem eqGt_fbar_monomial_one (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : Mon (addOneAbbrev r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))) :
    eqGtEqGenPtSub p (Fbar p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (eqGtEqGenPtSub p (Fbar p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (eqGt_fbar_eq p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem fbar_fin_eq_gt_add_one_relPt (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : Mon (addOneAbbrev r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))) :
    ev (Fbar p) (fun _ : Fin 7 => m + 1) (relPt p (Fbar p) r m)
      (monomial (A.mapDomain oneEqOneZeroOne) 1) = eqGtEqGenPtSub p (Fbar p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (eqGtEqGenPtSub p (Fbar p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (eqGt_fbar_inlAbbrev_eq_relPt_zero_coeff p r m j hj).symm
  · exact congrArg (· ^ A _) (eqGt_fbar_inlAbbrev_eq p r m j hj).symm

private theorem eqGt_fbar_monomial_one_mem_span_fbar (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : mulPowMulMulAddMul r s l m ≤ k) (a : Mon (addOneAbbrev r m))
    (h₁ : wdeg p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ))
    (h₂ : wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) a ≤ ((2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m *
        (l + s) : ℕ) : ℝ))
    (ha : OneLeWdeg p r s l m a) :
    eqGtEqGenPtSub p (Fbar p) r m (monomial a 1) ∈
      (Submodule.span (Fbar p) {inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 ^ (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l
          - (2 * s + 1)))} ⊔
        relSpanAddOne p (Fbar p) r m k) *
          wtLE p (addOneAbbrev r m) _ 1 (mulPowMulMulAddMul r s l m) := by
  classical
  set D : ℝ := ((2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) with hD
  set G := Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))
  set R := a.filter
      fun w => w.1.1 ∉ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset
      (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow} : Finset
      (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have h6 : A + R = a := Finsupp.filter_add_filter_not a _
  have h8 : ∀ y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r, (0 : ℝ) ≤ (1 : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) y := fun _ => zero_le_one
  have hAa : wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) a = wdeg p 1 A := by
    have h9 : wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) R = 0 := by
      rw [wdeg_eq_wdeg2 (ω' := 0) fun w hw => by simp [indWt, hRs w hw]]
      simp [wdeg, Finsupp.weight_apply, Finsupp.sum]
    rw [← h6, wdeg_add_eq_wdeg_add_wdeg, h9, add_zero, wdeg_eq_wdeg2 (ω' := 1) fun w hw => by simp [indWt, hAs w hw]]
  have hAD : wdeg p 1 A ≤ D := hAa ▸ h₂
  have h10 : wdeg p 1 A + wdeg p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← wdeg_add_eq_wdeg_add_wdeg, h6]
  have x2 := zero_le36 (p := p) h8 A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h11 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have h14 : (mulPowMulMulAddMul r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, mulPowMulMulAddMul]; push_cast; ring
  have h15 : 18 * (r : ℝ) ^ 4 * D ≤ k := h14 ▸ (by exact_mod_cast hk)
  have h16 : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : eqGtEqGenPtSub p (Fbar p) r m (monomial a 1) =
      eqGtEqGenPtSub p (Fbar p) r m (monomial A 1) * monomial R 1 := by
    rw [← h6, ← eqGt_fbar_monomial_one p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have h17 : eqGtEqGenPtSub p (Fbar p) r m (monomial A 1) ∈
      wtLE p (addOneAbbrev r m) (Fbar p) 1 (6 * r ^ 4 * wdeg p 1 A) :=
    eqGt_fbar_mem_wtLE p r m hr _ _ (monomial_one_alg_mem le_rfl)
  rcases ha with hz | hz
  ·
    have hI : eqGtEqGenPtSub p (Fbar p) r m (monomial A 1) ∈ relSpanAddOne p (Fbar p) r m k := by
      rw [← fbar_fin_eq_gt_add_one_relPt p r m A hAs, relSpanAddOne, Arithmetic2.relSpan]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨mem_wtGE_dep_iff.2 fun b hb => ?_,
        monomial_one_alg_mem ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), wdeg_one_mapDomain_oneEq,
          ← hAa]
        exact hz
      · rw [wdeg_one_mapDomain_oneEq]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (monomial_one_alg_mem ?_)
    rw [h14]
    nlinarith [mul_nonneg (sub_nonneg.2 h11) hD0]
  ·
    set E := sumFinSum p r m
    set ψ := inclOfSectionVariable p (Fbar p) r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235
    have hle : G • E ≤ R := smul_sumFin_le p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [zeroSucc_posDefOneLeMon])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have x3 := zero_le36 (p := p) h8 E
    have h18 : (G : ℝ) * wdeg p 1 E + wdeg p 1 R' = wdeg p 1 R := by
      rw [← hR', wdeg_add_eq_wdeg_add_wdeg]
      simp only [wdeg, map_nsmul, nsmul_eq_mul]
    have h19 : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold mulPowMulMulAddMul Arithmetic2.NSFactPrimeField.mulAddOne4
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ relSpanAddOne p (Fbar p) r m k := by
      have := inclOf_addOne_fbar_map p r m k 6 h19
      rw [show Arithmetic2.NSFactPrimeField.rel r 6 = X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 - Arithmetic2.NSFactPrimeField.mul2 r from rfl, map_sub,
          map_X, map_sub, inclOf_addOne_fbar_map_castRingHom_mul_eq] at this
      exact this
    have hψ : ψ ∈ wtLE p (addOneAbbrev r m) (Fbar p) 1 1 := by
      simpa [ψ, inclOfSectionVariable] using inclOf_dep_mem_wtLE (p := p) (dep := addOneAbbrev r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (Fbar p) (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r))
    have h20 : (monomial R (1 : Fbar p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have h22 : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ wtLE p (addOneAbbrev r m) (Fbar p) 1 (G + G * wdeg p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => mem_wtLE_dep3
        (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hψ i) (pow_mem_wtLE_dep (monomial_one_alg_mem le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := eqGtEqGenPtSub p (Fbar p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ wtLE p (addOneAbbrev r m) (Fbar p) 1 (6 * r ^ 4 * wdeg p 1 A + wdeg p 1 R') :=
      mul_mem_wtLE_dep_add h17 (monomial_one_alg_mem le_rfl)
    have h24 : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (Arithmetic2.NSFactPrimeField.mulAddOne4 m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : eqGtEqGenPtSub p (Fbar p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, h20]
      linear_combination c * h22
    rw [heq, h14]
    have x4 := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have x5 := mul_nonneg (sub_nonneg.2 h11) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) x3
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (mem_wtLE_dep3 hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hS hc) ?_))
    · nlinarith
    · nlinarith

theorem wittPt_mem_span_fbar (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : Alg (Fbar p) (constDep 2 (m + 1))) (WittPt : Alg (Fbar p) (addOneAbbrev r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : mulPowMulMulAddMul r s l m ≤ k)
    (hP : P ∈ fn163 p (Fbar p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (Fbar p) (constDep 2 (m + 1)) (genPtPowMul p (Fbar p) r m) P =
      (inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ^ mulAddMulSub
          r s l m * WittPt) :
    WittPt ∈ (Submodule.span (Fbar p) {inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 ^ (Arithmetic2.NSFactPrimeField.mulAddOne4 m *
        (l - (2 * s + 1)))} ⊔
        relSpanAddOne p (Fbar p) r m k) *
      wtLE p (addOneAbbrev r m) _ 1 (mulPowMulMulAddMul r s l m) := by
  obtain ⟨x2, x3, h₁, h₂, h₃, h₄, h₅⟩ := eq_fbar_constDep_add p r s l m P hr hl hp hP
  obtain rfl := wittPt_eq p r m _ WittPt x2 (hE.symm.trans x3)
  obtain ⟨hd, x4⟩ := wittPt_mem_wtLE_addOne p r s l m WittPt hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := eqGt_fbar_mem_wtLE_addOne_one_add p r m hr _ _ WittPt (Nat.cast_nonneg _) hd x4
  have eqGt5 := oneLe13 p r s l m P WittPt hr hl hp hP hE
  rw [← eqGt_fbar_eqGt_fbar p r m WittPt, (eqGtEqGenPtAdd p (Fbar p) r m WittPt).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : Fbar p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (eqGt_fbar_monomial_one_mem_span_fbar p r s l m k hr hl hk a ?_
    (mem_wtLE_dep_iff.1 hsab a ha) (eqGt5 a ha))
  have := mem_wtLE_dep_iff.1 hs a ha
  push_cast at this ⊢
  linarith

end ExplicitBounds2.NSAevalEqAeval
