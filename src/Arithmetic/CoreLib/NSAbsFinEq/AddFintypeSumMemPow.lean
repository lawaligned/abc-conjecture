module

public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
public import Arithmetic.CoreLib.NSAbsFinEq.SumMemNrmFrobLimit
import Arithmetic.CoreLib.NSAbsFinEq.NrmCombLeMulSumMulCard

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem addFintype_sum_mem_pow (𝒥 : ModP.CombFintypeImp W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ ModP.upperEnd η x ≤ l) :
    AddFintypeDecidableEq (eq21 𝒥) (∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η) (∑ x ∈ Λ, ModP.lo η x * ModP.logRatio η) l :=
  NSAddFintype.addFintype 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem pred_sum_mem_pow {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h6 : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : field33 (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : ModP.CombFintypeImp W n η Λ) (l : ℝ),
      𝒥.FinOmegaImp → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ModP.upperEnd η x ≤ l) → 2 * k + 8 ≤ p →
      Pred40 (eq21 𝒥) (∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η) α γ a k
        (η * (n * ∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, x2, parts⟩ := NSAddFintype.le_one_and_eq h6 ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη h8 hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, fn162 (fun j => NSAddFintype.eq48 η Λ a (α, l, j)) (m + 1) ≤
      fn162 (fun j => NSAddFintype.eq48 η Λ a (γ, l, j)) m := fun l m => by
    rw [NSAddFintype.eq_gt_eq_gt_mul_toNNReal, NSAddFintype.eq_gt_eq_gt_mul_toNNReal]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, eq21 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (NSAddFintype.fn215 E α γ (zModDefStruct (N v))) (NSAddFintype.eq48 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := NSAddFintype.eq_one_mul_zMod (N v)
    simpa only [one_mul, NSAddFintype.eq_comb2] using NSAddFintype.comb_update_eq_gt hE h6 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := NSAddFintype.aux345 hs
  simp only [label]
  rw [NSAddFintype.eq_comb2, NSAddFintype.eq_comb2, NSAddFintype.comb_update_eq_gt hE h6 𝒥 hβ hχ dep, NSAddFintype.nrm_comb_pow_eq 𝒥 hE, x2,
    NSAddFintype.frobLimit_eq_gt_algebraMap hN fun t => 𝒥.comb (NSAddFintype.fn215 E α γ t) (NSAddFintype.eq48 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := NSAddFintype.aux245 𝒥 hE h6 hK hη h8 hl (b := NSAddFintype.eq48 η Λ b)
    (fun l m => by simp only [NSAddFintype.field32, NSAddFintype.eq_gt_eq_gt_mul_toNNReal, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (NSAddFintype.nrm_le_sum_mem (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    NSAddFintype.nrm_comb_le_mul_sum_mul_card 𝒥 (NSAddFintype.isUniform20 hE h6 t) hη h8 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (NSAddFintype.zero_le_logRatio hη h8)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := NSAddFintype.mul_mul_pow (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (NSAddFintype.zero_le_card_mul hη h8 hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end CoreLib.NSAbsFinEq
