import Arithmetic.ExplicitBounds.NSAevalEqAeval.InclOfAddOneProdFinFbarZeroMemNullEq
import Arithmetic.ExplicitBounds.NSAevalEqAeval.InclOfAddOneProdFinFbarAddOneMem
import Arithmetic.ExplicitBounds.NSAevalEqAeval.InclOfAddOneProdFinFbar

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.ModP (Fbar)

private theorem mem_null_add_one {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → Alg K fun _ : ι => n} {x : Alg K fun _ : ι => n}
    (h₁ : x ∈ wtLE p (fun _ : ι => n) K 1 k) (h₂ : x ∈ wtLE p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic2.relSpan p K n k rel ⊔
      Arithmetic2.null p K n k rel τ γ U j) * wtLE p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem mem_null_add_one3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d field13 : ℕ} {rel : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → Alg K fun _ : ι => n} (F : ℕ → Alg K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * field13 ≤ k)
    (h₀ : F 0 ∈ (Arithmetic2.null p K n k rel τ γ U 1 ⊔ Arithmetic2.relSpan p K n k rel) *
      wtLE p (fun _ : ι => n) K 1 (field13 : ℝ))
    (h6 : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ Arithmetic2.relSpan p K n k
        rel ⊔
      Submodule.span K {F j}) * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ))
    (h8 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ wtLE p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ wtLE p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic2.null p K n k rel τ γ U (d + 1) := by
  have h9 : wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) ≤ wtLE p _ K 1 (k : ℝ) :=
    wtLE2 (by exact_mod_cast (by omega : field13 ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic2.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ x2
    obtain ⟨x3, x4⟩ := h8 (j + 1) (by omega) x2
    refine mem_null_add_one x3 x4 fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ Arithmetic2.relSpan p K n k rel ⊔
      Arithmetic2.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * wtLE p _ K 1 (field13 : ℝ) ≤ S * wtLE p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * wtLE p _ K 1 (field13 : ℝ)
            ≤ (Arithmetic2.null p K n k rel τ γ U 1 ⊔ Arithmetic2.relSpan p K n k rel) * wtLE p _ K 1 (field13 : ℝ) *
                wtLE p _ K 1 (field13 : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (Arithmetic2.null p K n k rel τ γ U 1 ⊔ Arithmetic2.relSpan p K n k rel) *
                (wtLE p _ K 1 (field13 : ℝ) * wtLE p _ K 1 (field13 : ℝ)) := mul_assoc _ _ _
          _ ≤ S * wtLE p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((wtLE_mul_wtLE_le_wtLE2 _ _).trans (wtLE2 (by exact_mod_cast (by omega : field13 + field13 ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) h9
    have hle : (Submodule.span K {U (j + 1) f} ⊔ Arithmetic2.relSpan p K n k rel ⊔ Submodule.span K {F
        j}) *
        wtLE p _ K 1 (field13 : ℝ) ≤ S * wtLE p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left h9) hF
    exact hle (h6 j (by omega) f)

theorem mem_nullEq_fbar_add (p : ℕ) [Fact p.Prime] (d r m k field13 : ℕ) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → Alg (Fbar p) (addOneSection d r m)) (hd : 1 ≤ d) (hk : 2 * field13 ≤ k)
    (h₀ : F 0 ∈ (Arithmetic2.NSFactPrimeField.nullEqFin p (Fbar p) d r m k τ γ g 1 ⊔ relSpanAddOneAevalEqDef p (Fbar p) d r m
        k) *
      wtLE p (addOneSection d r m) _ 1 (field13 : ℝ))
    (h6 : ∀ j < d, F (j + 1) ∈
      (Submodule.span (Fbar p) {(∏ i, inclOf p (addOneSection d r m) _ (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i))) ^ g
          (j + 1)} ⊔
          relSpanAddOneAevalEqDef p (Fbar p) d r m k ⊔ Submodule.span (Fbar p) {F j}) *
        wtLE p (addOneSection d r m) _ 1 (field13 : ℝ))
    (h8 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ wtLE p (addOneSection d r m) _ 1 (k : ℝ) ∧
      F j ∈ wtLE p (addOneSection d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ Arithmetic2.NSFactPrimeField.nullEqFin p (Fbar p) d r m k τ γ g (d + 1) :=
  mem_null_add_one3 F hd hk h₀ (fun j hj _ => h6 j hj) h8

theorem aux328 : Arithmetic2.NSFactPrimeField.FactPrimeImpOne := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := pow_lt_mulPow_and s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, x2⟩ := hC p (Fbar p) (r ^ 2) (by omega) (by omega)
  refine ⟨addSumMem d κ δ, renamingGroupSectionDef d κ, ?_⟩
  rw [← prodFin_eq_prod_pow (Fbar p) d r κ δ h]
  exact mem_nullEq_fbar_add p d r m k (Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ / 2) τ (Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ)
      (Arithmetic2.NSFactPrimeField.absZeroEq26 d s l m κ)
    (fun j => inclOf p (addOneSection d r m) _ (prodFin (Fbar p) d r h κ δ j)) hd (by omega)
    (inclOf_addOne_prodFin_fbar_zero_mem_nullEq s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ x2 τ hτ)
    (fun j hj => inclOf_addOne_prodFin_fbar_add_one_mem s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := inclOf_addOne_prodFin_fbar s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨mem_wtLE_dep3 hF.1 (by exact_mod_cast hk), hF.2⟩

end ExplicitBounds2.NSAevalEqAeval
