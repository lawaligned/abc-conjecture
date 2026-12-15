import Arithmetic.ExplicitBounds.NSAux.EqInlSub
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Support.NSAux.ConstantCoeffEqZeroOfExistsField
import Arithmetic.CoreLib.JetTheory.TransRenameEqRename
import Arithmetic.CoreLib.JetTheory.DepMemVanishAtIntPt

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem indWt_le_indWt {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indWt T l ≤ indWt T' l := by
  unfold indWt
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem vanishAt_le_vanishAt {dep : ι → ℕ} {y : WittPt p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : vanishAt dep K y ω θ ≤ vanishAt dep K y ω' θ :=
  fun _ hQ => mem_wtGT_dep_iff.2 fun a ha => (mem_wtGT_dep_iff.1 hQ a ha).trans_le (wdeg_le_wdeg2 h a)

end Index

theorem fintypeDecidable36 : FintypeDecidableEqFact := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [vanishAt_dep_eq_vanishAt fun l hl => truncate_intPt_eq_truncate (h l ?_)]
  · exact vanishAt_le_vanishAt (indWt_le_indWt hT)
  · by_contra h'
    exact hl (by simp [indWt, h'])

section Span
open NSAux32
open scoped Polynomial

private theorem constantCoeff_eq_zero_of_exists_mvPolynomial (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : Struct55 w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : Pred19 w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ Pred19 w (Arithmetic2.ConstantTuple.absZeroEq2 l M) H ∧
      ∀ τ, Struct6 rk τ → Struct48 T τ → MemSupportLe w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show Pred19 w 0 1 by simpa using Pred19.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, x2, h8, x3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h8, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using h8)
    have hN₁ := hN.pred22 hP hd
    have hl₁ := mem_supported5 hl hP hd
    obtain ⟨Q, hPQ, x4, hQl, hQ⟩ := fn241 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, x5, x6, hs'', x7, h9⟩ :=
      elim hT.zeroLt hT.aux54 hP₁ hPQ hl₁ hQl hN₁ x4 (by omega) hM'
    obtain ⟨H', x8, x9, h10⟩ := ih _ R N' s' hR x5 x6 hs'' x7
    refine ⟨H * H', mul_ne_zero hH x8, x2.mul x9, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := x3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h8, map_mul] at h
      have h₁ := h.aux164 hU
      rw [h10 τ ht hc (h9 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end Span

private theorem eq_zero12 (d n M p : ℕ) [Fact p.Prime] (hp : Arithmetic2.ConstantTuple.mulSectionVariable d n M < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Alg K fun _ : Fin d => n)
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ wtLE p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic2.ConstantTuple.mulSectionVariable d n M) →
      Q ∈ vanishAt _ K (intPt p K ω) 1 θ) : Q = 0 := by
  by_contra h8
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h9 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, x2, x3⟩ := constantCoeff_eq_zero_of_exists_mvPolynomial (n * d) M (NSAux32.struct_pow_mulAdd_eq (p := p) (n := d)
    (k := K)) (rename FactPrimeLtImp.fn255 Q) _ _
    (fun h => h8 (rename_injective FactPrimeLtImp.fn255 FactPrimeLtImp.injective_varT_fin_eq (by simpa using h)))
    (FactPrimeLtImp.rename_mem_supported_abs Q) (FactPrimeLtImp.pred_pow_mul_pow hQ) (Nat.succ_pos _) h9
  obtain ⟨H₀, rfl, h6⟩ := NSAux32.NSRenameEqGt.rename_eq_gt_zero hp x2
  refine hH ?_
  rw [FactPrimeLtImp.eq_zero12 hp h6 fun ω h => ?_, map_zero]
  have h2 := x3 (NSAux32.trans (intPt p K ω)) (NSAux32.struct_mulAdd_trans _) (NSAux32.struct_eq_gt_shift _) (by
    rw [FactPrimeLtImp.trans_rename_eq_rename]
    exact FactPrimeLtImp.memSupport_pow_mul_pow hθ (hω ω h))
  rw [NSAux32.constantCoeff_trans_eq, NSAux32.ev, aeval_rename] at h2
  simpa [Function.comp_def, intPt_coeff_zero_eq, aeval_eq_eval] using h2

theorem factPrime78 : FactPrimeLtImp := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn x3 hθ hN hQ hω z
  refine dep_eq_zero.2 fun I hI => ?_
  have h6 : D p K I Q ∈ wtLE p dep K 1 N := mem_wtLE_dep_iff.2 fun a ha =>
    (mem_wtLE_dep_iff.1 (mem_wtLE_dep_sub I hQ) a ha).trans (sub_le_self _ (zero_le36 (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic2.ConstantTuple.mulSectionVariable d n M) :
      D p K I Q ∈ vanishAt dep K (intPt p K fun l => eval ω (Ξ l)) 1 θ := mem_wtGT_dep_iff.2 fun a ha => by
    have h1 := mem_wtGT_dep_iff.1 (mem_vanishAt_dep_sub I (hω ω h)) a ha
    have h2 : wdeg p (indWt T) a ≤ wdeg p 1 a :=
      wdeg_le_wdeg2 (fun l => by unfold indWt; split_ifs <;> simp) a
    linarith
  have h0 := eq_zero12 d n M p hp K _ θ _ hθ hN (FactPrimeLtImp.dep_mem_wtLE_one_mul hn x3 h6)
    fun ω h => FactPrimeLtImp.dep_mem_vanishAt_intPt hn ω (hind ω h)
  rw [← FactPrimeLtImp.intPt_dep_eq_dep hn z, h0, map_zero]

end ExplicitBounds2.NSAux11
