import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

variable [Pred13]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem null_fbar_add_one (p : ℕ) [Fact p.Prime] (r : WittPt p κ (Alg (ModP.Fbar p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Alg (ModP.Fbar p) fun _ : ι => n) (j : ℕ) :
    null p (ModP.Fbar p) n k r τ γ U (j + 1) = null p
        (ModP.Fbar p) n k r τ γ U j ⊔ NSAux11.wtLEOneWtLE p n k r τ γ U j :=
  rfl

theorem fbar_eq_gt_ne (p : ℕ) [Fact p.Prime] (r : WittPt p κ (Alg (ModP.Fbar p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Alg (ModP.Fbar p) fun _ : ι => n) (w : WittPt p ι (ModP.Fbar p)) :
    ∀ (j : ℕ) (F : Alg (ModP.Fbar p) fun _ : ι => n), F ∈ null p (ModP.Fbar p) n k r τ γ U j →
      ev (ModP.Fbar p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ NSAux11.wtLEOneWtLE p n k r τ γ U i, ev (ModP.Fbar p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, h6 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (h6 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, h6 => by
    rw [null_fbar_add_one] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases h8 : ev (ModP.Fbar p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ModP.Fbar p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact h6 (by rw [map_add, h, h8, add_zero])
      obtain ⟨i, hi, G, hG, x2⟩ := fbar_eq_gt_ne p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, x2⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, h8⟩

theorem fbar_absInr_intPt_fbar (p : ℕ) [Fact p.Prime] (y : NSAux11.Struct16 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : Alg (ModP.Fbar p) fun _ : ι => n) :
    ev (ModP.Fbar p) (NSAux11.absInrInl ι κ φ n s) (intPt p (ModP.Fbar p) y)
        (NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z) F := by
  unfold NSAux11.renameInlOneEq ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_intPt_eq_truncate (p := p) (S := ModP.Fbar p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 ht v.1.2 v.2

end chain

section constants
private theorem zero_le_eqZero4 (k s j : ℕ) : 0 ≤ NSAux11.eqZeroOneDivMul k s j := by
  unfold NSAux11.eqZeroOneDivMul NSAux11.powAddDefEqZeroEq NSAux11.oneDivMul2
  split_ifs
  · exact le_rfl
  · positivity

theorem eqZero_le_oneAdd {k s : ℕ} (hθ : 0 < NSAux11.eqZeroOneMul k s) (j : ℕ) : NSAux11.eqZeroOneMul k s ≤
    NSAux11.oneAddMulSubMul k s j := by
  unfold NSAux11.oneAddMulSubMul
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem eqZero_le_eqZero2 (k s j : ℕ) : NSAux11.eqZeroOneMul k s ≤ NSAux11.eqZeroAddPowAdd k s j := by
  unfold NSAux11.eqZeroAddPowAdd
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => zero_le_eqZero4 k s i))
  unfold NSAux11.powAddDefEqZeroEq; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem mem_wtLE_indWt_mul {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : Alg K dep} (hR : R ∈ wtLT p dep K 1
        (θ * N)) :
    R ∈ wtLE p dep K (indWt T) (μ * N) ∧ R ∈ wtLE p dep K 1 (μ * N) := by
  have h6 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_wtLE_dep_iff]
    intro a ha
    have h1 : wdeg p (indWt T) a ≤ wdeg p 1 a :=
      wdeg_le_wdeg2 (fun l => by unfold indWt; split_ifs <;> simp) a
    linarith [(mem_wtLT_dep_iff.1 hR) a ha]
  · rw [mem_wtLE_dep_iff]
    intro a ha
    linarith [(mem_wtLT_dep_iff.1 hR) a ha]
end count

end ExplicitBounds2.NSFactPrimeLt
