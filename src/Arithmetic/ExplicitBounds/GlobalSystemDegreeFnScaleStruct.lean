import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStructScalePow
import Arithmetic.CoreLib.NSAbsFinEq.NrmCombLeMulSumMulCard

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

def FintypeDecidableEqNe : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), field33 (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : ModP.CombFintypeImp W n η Λ) (l : ℝ),
  𝒥.FinOmegaImp → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ModP.upperEnd η x ≤ l) → 2 * k + 8 ≤ p →
  Pred40 (eq21 𝒥) (∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η) α γ a k
    (η * (n * ∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def GlobalSystemDegreeFnScaleStruct : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n),
  (∀ P ∈ iccPowMul W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → field33 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    Pred40 (W.eq32 P) (pow2 W.scale W.fieldOneDiv) α γ a k (W.field22 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.field22 k s ∧
      W.field22 k s ≤ n * ((fn289 W.field56 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.logScaleDef ^ 2)

def FintypeDecidableImpGlobalSystem : Prop := FintypeDecidableEqNe → GlobalSystemDegreeFnScaleStruct

theorem fintypeDecidable42 : FintypeDecidableEqNe := by
  intro n σ _ _ α γ x2 a ha k p _ _ W η Λ 𝒥 l hK hη x3 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, x4, parts⟩ := NSAddFintype.le_one_and_eq x2 ha
  have dep : ∀ (l : Λ) m, fn162 (fun j => NSAddFintype.eq48 η Λ a (α, l, j)) (m + 1) ≤
      fn162 (fun j => NSAddFintype.eq48 η Λ a (γ, l, j)) m := fun l m => by
    rw [NSAddFintype.eq_gt_eq_gt_mul_toNNReal, NSAddFintype.eq_gt_eq_gt_mul_toNNReal]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, eq21 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (NSAddFintype.fn215 E α γ (zModDefStruct (N v))) (NSAddFintype.eq48 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := NSAddFintype.eq_one_mul_zMod (N v)
    simpa only [one_mul, NSAddFintype.eq_comb2] using NSAddFintype.comb_update_eq_gt hE x2 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := NSAddFintype.aux345 hs
  simp only [label]
  rw [NSAddFintype.eq_comb2, NSAddFintype.eq_comb2, NSAddFintype.comb_update_eq_gt hE x2 𝒥 hβ hχ dep,
    NSAddFintype.nrm_comb_pow_eq 𝒥 hE, x4,
    NSAddFintype.frobLimit_eq_gt_algebraMap hN fun t => 𝒥.comb (NSAddFintype.fn215 E α γ t) (NSAddFintype.eq48 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := NSAddFintype.aux245 𝒥 hE x2 hK hη x3 hl (b := NSAddFintype.eq48 η Λ b)
    (fun l m => by simp only [NSAddFintype.field32, NSAddFintype.eq_gt_eq_gt_mul_toNNReal, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (NSAddFintype.nrm_le_sum_mem (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      NSAddFintype.nrm_comb_le_mul_sum_mul_card 𝒥 (NSAddFintype.isUniform20 hE x2 t) hη x3 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ModP.lo η x ^ 2 * ModP.logRatio η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (NSAddFintype.zero_le_logRatio hη x3)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := NSAddFintype.mul_mul_pow (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (NSAddFintype.zero_le_card_mul hη x3 hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem pow_le_and_pow_le_and_le {J : ℝ} {P : Nat.Primes} (hP : P ∈ iccPowMul J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold iccPowMul at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem zero_le_inv_pow {n k t J lam pow2 m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (h6 : 0 ≤ pow2) (h8 : pow2 ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * pow2) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * pow2) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have tendstoAtTop : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * pow2) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem fintypeDecidable51 : FintypeDecidableImpGlobalSystem := by
  intro x3 A d n W
  have hT := W.leMemField
  have hη := zero_invPow_and_invPow_one hT.field167
  obtain ⟨𝒥, x4, -⟩ := hT.eq32
  have hl : ∀ x ∈ W.fieldOneDiv, 0 < x ∧
      ModP.upperEnd (invPow W.scale) x ≤ ((fn289 W.field56 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans pow_le5⟩
  refine ⟨fun P hP σ _ _ α γ a k x2 ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := pow_le_and_pow_le_and_le hP
    obtain ⟨hK, hζ⟩ := x4 P h₁ h₂
    have key := x3 x2 a ha k P (A.res P) (invPow W.scale) W.fieldOneDiv (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold ScaleStructLogLe.field22
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.logScaleDef := W.field167.leAndMul.2.1
    have htJ : W.logScaleDef ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.field167.powMulAddLe
    obtain ⟨hκ, h6, -, hX⟩ := globalSystem45 W
    exact zero_le_inv_pow (t := W.logScaleDef) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (h6.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end ExplicitBounds2
