module

public import Arithmetic.CoreLib.Counting.CardFinDivLt
import Arithmetic.CoreLib.Counting.ElimEqGtElimEq

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev finElimEq (D arg74 : Type) :=
  Σ q : divNotOne D arg74 ⊕ abbrevDivNotEq D arg74, Fin (q.elim (fun _ => 640) fun _ => 1279)

open CoreLib.Counting.NSAux.NSEqZeroOr in
theorem star (D arg74 : Type) [Fintype D] [Fintype arg74] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : FintypeZeroFinFintype) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.IsValid → 𝒜.k < 𝒜.km →
    ExistsExistsBoolAnd 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    ExistsFintypeImpBoolImp 𝒜 c nR N (fun (k : D × fn297 D arg74 × fn297 D arg74) b o => (fn37 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × fn297 D arg74 × fn297 D arg74) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.fn65 c' ≤ 𝒜.nb →
    ExistsFintypeImpBoolImp (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : finElimEq D arg74) b => elimEqGtCondEqGt π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (abbrevDivNotEq D arg74) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (divNotOne D arg74 ⊕ abbrevDivNotEq D arg74) (Fin 5) eq6 (by rintro (_ | _) <;> simp)
    (card (divNotOne D arg74) * (c₁ + 2) + card (fn297 D arg74 × fn297 D arg74) + card (abbrevDivNotEq D arg74 × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (abbrevDivNotEq D arg74) + t + card (fn297 D arg74) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, fn225, V, hR, x2, hst, x3, hK, hΨ⟩ hz hB hnb x4 => ?_⟩
  have hG : 4 * card (abbrevDivNotEq D arg74) ≤ (t + 4) * card (abbrevDivNotEq D arg74) := Nat.mul_le_mul_right _ (by omega)
  have h6 : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', x5, s₁⟩ := aux294 ok hk hψ x2 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le286 (by omega))) x4)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (Struct50.fin.mono (by omega)) pow_le11)) x4) hst
  obtain ⟨n', hn'⟩ : ∃ n' : fn298 D arg74 → X → (R ⊕ ((abbrevDivNotEq D arg74 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have h8 : ∀ k o, AlgPowAdd 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (x3 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have h9 : ∀ ω, And3 𝒜.σ₁ (elimEqGtElimEq fn225 (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (and_eq_gt_inl2 hω)
  have hμ := fun o => hc₁ ▸ algPow_card_abbrevDiv_mul (fun u b => Sum.inr (u, b)) o h8
  have eqGt15 : ∀ ω o g row, (defPredRowEq n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * field31 (defPredRowEq n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    o097893_oneLt_row_le (c := field31 (defPredImp (n' · · ω) o g)) (by have := field_defPred_mul_le (n := (n' · · ω)) o g; have := hK' (oneInlFalse g) o ω; omega)
  have s₂ := NSEqZeroOr.fn114 (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => fn72 (h9 ω hω) hB) s₁
  have s₃ := imp_card_add_mul (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => elimEqGtCondEqGt π q b) _ (2 * K) _ (3 * B) _ _ V' x5
    (fun q b => (elimEqGtCondEqGt π q b).injective)
    (fun q p o => (algPow_card_divNot_mul (fun k o => (h8 k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => field_one_le_mul (fun _ _ => rfl) (eqGt15 ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (sum_field_one_le (fun _ _ => rfl) (eqGt15 ω)).trans (Nat.mul_le_mul_left 3 (fn72 (h9 ω hω) hB)))
    fun ω hω => sum_field_defPred_bit (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (o097893_eq_gt_inr hω)
      (h9 ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (abbrevDivNotEq D arg74) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (abbrevDivNotEq D arg74) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (abbrevDivNotEq D arg74) + c₂ : ℝ) ≤ c' := by
      have : t * card (abbrevDivNotEq D arg74) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end CoreLib.Counting.NSAux
