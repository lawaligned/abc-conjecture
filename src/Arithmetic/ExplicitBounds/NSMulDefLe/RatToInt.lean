import Arithmetic.ExplicitBounds.NSMulDefLe.MemNull
import Arithmetic.AbcSetup.Parameters

noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib Arithmetic2 Arithmetic2.E MvPolynomial

private theorem card_unitFin_le_mul {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (UnitFinAbbrev ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (FinSectionVariable κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ mulPowDef k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have h8 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have h6 : k ≤ k * k := Nat.le_mul_self k
  have h9 : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [mulPowDef, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem intCriterion_max_pow_mul (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : RatCriterion (UnitFinAbbrev ι φ s) (FinSectionVariable κ φ s) φ n s (mulPowDef k) J₀ Q) :
    IntCriterion ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M tendstoAtTop hz hρ hu hM x2
  obtain ⟨-, -, -, -, -, h6, hk⟩ := card_unitFin_le_mulPow hι hκ hφ hn hnk hs
  have hC : ConstantTuple.LogPlusLeMul s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans tendstoAtTop
  have h8 : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have h9 : (J₀ : ℝ) ≤ mulDefMulDef k * J := by
    have h : (1 : ℝ) ≤ mulDefMulDef k := by unfold mulDefMulDef; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans tendstoAtTop).trans (le_mul_of_one_le_left h8.le h)
  obtain ⟨hτ', x3, x4, x5⟩ := zero_le_absInl_eq hι hκ hφ hn hnk hs h8 hC hM x2
  obtain ⟨q, hq, x6, x7, x8⟩ := hF (mulDefMulDef k * J) (ltZeroInrInl s)
    (fun j f => eval z (u j f)) g (absInlEq19 n k τ u) (addOneDiv k γ) (mulProdFin s z u M)
    h9 hτ' x3 x4 x5
  obtain ⟨p, hp, x9, hkp, x10⟩ := x8 (absInlEq9 n k q J z u)
    (absInlEqGtDivMul n k q J τ z u) (absInlEqGtSumMem n k τ ρ u)
    (fun l => absInl_mul_log_le hι hκ hφ hn hnk hs hJ' le_rfl hC hq x7 l)
    (fun i => smallPoly_mulPow_mulDef_mul hι hκ hφ hn hnk hs hJ' le_rfl hC hq x7 i)
    (fun j hj f => absInl_ltZero_eq_eval z u hj f)
  refine ⟨p, hp, fun hd => x9 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    h6.trans hkp, ?_⟩
  exact memNull3 hι hκ hφ hn hnk hs h8 hC p (fun h => x9 (dvd_mul_of_dvd_left h _))
    x10

theorem ratToInt : AbcSetup.RatToInt := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', x2⟩ := card_unitFin_le_mul (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    card_unitFin_le_mulPow (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (mulPowDef k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (mulPowDef k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (intCriterion_max_pow_mul ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) x2 hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end ExplicitBounds2.NSMulDefLe
