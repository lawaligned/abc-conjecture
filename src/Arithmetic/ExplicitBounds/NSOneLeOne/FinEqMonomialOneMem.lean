import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def finEqGtEqGt (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    Alg K (fun _ : ι × Fin d => n) →ₐ[K] Alg K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* Alg K (fun _ : ι × Fin d => n)) (c q.2 a) *
      genPt p (fun _ : ι × Fin d => n) K (q.1, a))

section Sec77

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def eqWtEqDep (ω : σ → ℝ) (s : ℝ) : NSAux32.RFiltration (Alg K dep) where
  F γ := (wtEq p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using pow_mem_wtEq_dep_mul (zero_mem (wtEq p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using mul_mem_wtEq_dep ha hb

variable {p}

private theorem alg_dep_mem_wtEq_dep_one_mul (ω : σ → ℝ) (v : VarT dep) :
    (X v : Alg K dep) ∈ wtEq p dep K ω (ω v.1.1 * varWt p v) := by
  simp [mem_wtEq_dep_iff, support_X, wdeg, Finsupp.weight_single]

private theorem alg_dep_mem_wtEq_dep_zero (ω : σ → ℝ) (x : K) : (C x : Alg K dep) ∈ wtEq p dep K ω 0 := by
  rw [mem_wtEq_dep_iff]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, map_zero]

private theorem mem_eqWt_iff_mem {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : Alg K dep} :
    x ∈ (eqWtEqDep p ω s).F γ ↔ x ∈ wtEq p dep K ω (s * γ) := Iff.rfl

end Sec77

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem finEq_mem_wtEq_fin (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : VarT fun _ : ι × Fin d => n) :
    finEqGtEqGt p K ι d n c (X v) ∈
      wtEq p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * varWt p v) := by
  let Φ := eqWtEqDep p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have h6 (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : NSAux32.LeCoeffMemMulPow Φ 1 v.1.2 (genPt p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [mem_eqWt_iff_mem, h6]
    simp only [genPt, WittVector.coeff_mk]
    split_ifs with h
    · exact alg_dep_mem_wtEq_dep_one_mul (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (Alg K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [mem_eqWt_iff_mem, Int.cast_zero, mul_zero, algebraMap_eq]
    exact alg_dep_mem_wtEq_dep_zero _ x
  have h8 := NSAux32.LeCoeffMemMulPow.actOn hC c huni v.1.1.2 v.1.2 le_rfl
  rw [mem_eqWt_iff_mem, h6] at h8
  rw [finEqGtEqGt, eq_one_coeff_one]
  exact h8

theorem finEq_monomial_one_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : Mon (fun _ : ι × Fin d => n)) :
    finEqGtEqGt p K ι d n c (monomial a 1) ∈
      wtEq p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (wdeg p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [wdeg] using alg_dep_mem_wtEq_dep_zero (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, wdeg_add_eq_wdeg_add_wdeg]
    convert mul_mem_wtEq_dep (pow_mem_wtEq_dep_mul (finEq_mem_wtEq_fin c ω v) k) ih using 2
    simp [wdeg, Finsupp.weight_single]

theorem fin_eq_gt_comp (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : WittPt p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (finEqGtEqGt p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [finEqGtEqGt]
  have x2 (Q : Alg K (fun _ : ι × Fin d => n)) := eq_map_ringHom (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* Alg K (fun _ : ι × Fin d => n)) (c q.2 a) *
      genPt p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext x2).trans (eq152 fun q => ?_)
  simp only [WittPt.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (truncate_dep_map_dep (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem finEq_inclOf_fin_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    finEqGtEqGt p K ι d n c (inclOf p (fun _ : ι × Fin d => n) K (X q)) =
      inclOf p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have h6 : finEqGtEqGt p K ι d n c ((genPt p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (genPt p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [genPt]
    · rw [NSEq13.genPt_dep_coeff_eq hn, finEqGtEqGt, eq_one_coeff_one]
      dsimp only [NSEq13.theoremVarTDep]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [inclOf, aeval_X, map_pow, h6, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end ExplicitBounds2.NSOneLeOne
