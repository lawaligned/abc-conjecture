import Arithmetic.DimCount.Statement

open MvPolynomial CoreLib.JetTheory.Jet

namespace Arithmetic2.DimCount

theorem weight_eq_gt_mul3 {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem pdeg_zero_add_pdeg (p : ℕ) {m : ℕ} (b : Mon (constDep 2 (m + 1))) :
    pdeg p b 0 + pdeg p b 1 = NSStruct7.wt p b := by
  simp only [pdeg, NSStruct7.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem weight_le_weight3 {u ω : VarT (constDep 2 (m + 1)) → ℤ}
    {z : WittPt p (Fin 2) (Alg K (constDep 2 (m + 1)))}
    (hz : ∀ v : VarT (constDep 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (NSAux32.eqCarrierEqAbsMem K u).F (ω v))
    (a : Mon (constDep 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 (NSAux32.RFiltration.aeval_mem4 _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact NSAux32.mem_eqCarrier_zero3 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem eqGt_genPt_coeff_mem {ι : Type} {dep : ι → ℕ} (l : ι) {u : VarT dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (NSAux32.eqGtEq p (genPt p dep K l).coeff).coeff j ∈ (NSAux32.eqCarrierEqAbsMem K u).F (c j) := by
  simp only [NSAux32.eqGtEq, genPt, WittVector.coeff_mk]
  split_ifs with x2 hj
  · subst x2
    exact NSAux32.monotone_eqCarrier4 u hc (NSAux32.eqCarrierEqAbsMem K u).one
  · exact NSAux32.monotone_eqCarrier4 u (hle j hj (Nat.pos_of_ne_zero x2)) (NSAux32.mem_eqCarrier u _)
  · exact zero_mem _

end Arithmetic2.DimCount
