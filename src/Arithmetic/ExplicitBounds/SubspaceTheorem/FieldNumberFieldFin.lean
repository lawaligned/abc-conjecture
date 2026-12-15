import Arithmetic.ExplicitBounds.SubspaceTheorem.ComputableEqGtKappaKappa
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberFieldFinImpNe
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

def FieldNumberFieldFin12 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), NeBotAnd L U → affineHeight2FinBasisDef U ≤ (4 : ℝ) ^ n * n * (listHeight2 L + n)

def LeImpField16 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin
               R), Frames2 L T f3 f4 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T f3 f4 x ≤ relativeLogHeight2 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * oneAddListHeight2AddLog L T < affineHeight2 x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), NeBotAnd L U ∧ x ∈ U

def ImpFieldNumberImp4 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (f5 : ℕ → ℕ), FieldNumberFieldFin3 →
    FieldNumberFieldFinrank21 C₃ → FieldNumberFieldFinrank13 C₇ → FieldNumberFieldFinrank6 Cₛ →
        FieldNumberFieldFinrank11 f5 → LeImpField19 G →
    LeImpField16 (kappa38 G C₃ C₇ Cₛ f5)

def powMulAdd2 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem leImp_powMul {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : LeImpField16 A)
    (f6 : FieldNumberFieldFin12) (hN : FieldNumberFieldSubmoduleFinImp) (f7 : FieldNumberFieldFinImpNe) :
    LeImpFieldNumberDefExistsImp A powMulAdd2 := by
  intro n R d t hn K _ _ hd L T f3 f4 hF x hx hl hA
  have h7 : 0 ≤ listHeight2 L := (f7.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (powMulAdd2 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold powMulAdd2
    push_cast
    ring
  have h6 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T f3 f4 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := f7.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := f6 n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight2 L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L) := by
      nlinarith [mul_nonneg (mul_nonneg h8 h8) h7, mul_nonneg h8 h7]
    calc affineHeight2 y ≤ affineHeight2FinBasisDef U := hyh
      _ ≤ 4 ^ n * n * (listHeight2 L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight2 L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L) := by ring

theorem leImp_kappaKappa_powMul2 {f8 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {f5 : ℕ → ℕ} (hH : LeImpField3 f8) (i1 : ImpLeImpImp3) (i2 : ImpFieldNumberImp4) (h₁ :
             FieldNumberFieldFin3)
    (h₃ : FieldNumberFieldFinrank21 C₃) (h₄ : FieldNumberFieldFinrank15 f9) (hCB : CommRingMatrixFin) (f10 :
        FieldAbsoluteValueMatrix2)
    (f11 : FieldAbsoluteValueAdd) (f12 : FieldNumberFieldLt) (h₇ : FieldNumberFieldFinrank13 C₇) (f6 :
        FieldNumberFieldFin12)
    (hN : FieldNumberFieldSubmoduleFinImp) (hS : FieldNumberFieldFinrank6 Cₛ) (hP : FieldNumberFieldFinrank11
        f5) (f7 : FieldNumberFieldFinImpNe) :
    LeImpFieldNumberDefExistsImp (kappa38Kappa37Def f8 C₃ f9 C₇ Cₛ f5) powMulAdd2 :=
  leImp_powMul (i2 _ C₃ C₇ Cₛ f5 h₁ h₃ h₇ hS hP (i1 f8 C₃ f9 hH h₃ h₄ hCB f10 f11 f12))
    f6 hN f7

theorem existsImp26 {f8 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {f5 : ℕ → ℕ}
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f8 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f9 p.1 p.2.1 p.2.2)
    (h9 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h10 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c3 : Computable f5)
    (hH : LeImpField3 f8) (i1 : ImpLeImpImp3) (i2 : ImpFieldNumberImp4) (h₁ : FieldNumberFieldFin3)
    (h₃ : FieldNumberFieldFinrank21 C₃) (h₄ : FieldNumberFieldFinrank15 f9) (hCB : CommRingMatrixFin) (f10 :
        FieldAbsoluteValueMatrix2)
    (f11 : FieldAbsoluteValueAdd) (f12 : FieldNumberFieldLt) (h₇ : FieldNumberFieldFinrank13 C₇) (f6 :
        FieldNumberFieldFin12)
    (hN : FieldNumberFieldSubmoduleFinImp) (hS : FieldNumberFieldFinrank6 Cₛ) (hP : FieldNumberFieldFinrank11
        f5) (f7 : FieldNumberFieldFinImpNe) :
    ExistsImpComputable10 :=
  ⟨fun p => kappa38Kappa37Def f8 C₃ f9 C₇ Cₛ f5 p.1 p.2.1 p.2.2.1 p.2.2.2, powMulAdd2,
    computable_eq_gt_kappaKappa2 h6 c₃ h8 h9 h10 c3 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (computable_eq_gt_mul (computable_eq_gt_pow (computable_eq_gt 4) Computable.id) (computable_eq_gt_pow (computable_eq_gt_add Computable.id (computable_eq_gt 1)) (computable_eq_gt 2))).of_eq
      fun _ => rfl,
    leImp_kappaKappa_powMul2 hH i1 i2 h₁ h₃ h₄ hCB f10 f11 f12 h₇ f6 hN hS hP f7⟩

end ExplicitBounds2.SubspaceTheorem2
