module

public import Arithmetic.CoreLib.FinAddFinFinOption.OneSuccOne
public import Arithmetic.CoreLib.ImpZero.GeodPtEqAbsSubAbsMul
import Arithmetic.CoreLib.FinAddFinFinOption.ToLpOneLastEqOneOneDiv

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace finAddFinFinOption

theorem geodPt_pow_le_pow {P : Type} (G : ImpZero P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) :
    G.d (G.geodPt z c t) p ^ 2 ≤ t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have h6 := G.fn50 ht' (G.memIccZero z c t ht').1 (G.memIccZero z c t ht').2 p
  have hD : |G.d z c - G.d p c| ≤ t := by
    have h₁ := G.le_add4 z p c
    have h₂ := G.le_add4 p z c
    rw [G.eq137 p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁ : G.d z p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (G.zero_le22 z p) hp 2
  have h₂ : (G.d z c - G.d p c) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.eq137 c p] at h6
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]

private theorem geodPt_le_mul_add {P : Type} (G : ImpZero P) (z c p : P) {t η ρ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ) (h6 : ρ ≤ 2) :
    G.d (G.geodPt z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have x2 := geodPt_pow_le_pow G z c p ht hp
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.le_add4 z p c]
  generalize t - (G.d z c - G.d p c) = δ at *
  have x3 := ht.1
  have h8 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁ : t ^ 2 * (G.d z c - 1) ^ 2 ≤ (t * ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂ : 2 * t * G.d z c * δ ≤ (t * (η / 2) + 3 / η * δ) ^ 2 := by
    have hℓ : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have h9 : 4 * (t * (η / 2) * (3 / η * δ)) = 2 * t * 3 * δ := by field_simp; ring
    have : 2 * t * G.d z c * δ ≤ 2 * t * 3 * δ := by gcongr
    linarith [sq_nonneg (t * (η / 2) - 3 / η * δ)]
  have h₃ : 0 ≤ t * ρ * (t * (η / 2) + 3 / η * δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private theorem sum_struct_mul_sum_geodPt_toLp_target {P : Type} (G : ImpZero P) {m h : ℕ} {ι : Pred59 m → P} {Φ : Plane → P} {κ η : ℝ}
    (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : NSEq24.fn52 G.toImpZeroImp Φ)
    (hι : NSEq24.Eq7 G.toImpZeroImp ι Φ κ) :
    ∑ s : Struct63 (2 * m * h), ∑ l, G.d (G.geodPt (Φ (toLpEqGtSubOne s)) (ι (target (fn237 s) l)) (1 / (2 * m * h : ℕ)))
        (Φ (toLpEqGt (oneSuccOne s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * m * h)
  have ht : (1 : ℝ) / (2 * m * h : ℕ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ : κ + 2 / m ≤ 2 := by
    have : (2 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s : Struct63 (2 * m * h), ∑ l : NS3,
        (1 / (2 * m * h : ℕ) * (κ + 2 / m + η / 2) + 3 / η * NSEq24.fn227 G.toImpZeroImp ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          geodPt_le_mul_add G _ _ _ ht (hΦ.toLp_oneSucc_le_one s l) hη (hι.aux365 s l) hρ
    _ = 4 * (κ + 2 / m + η / 2) * (2 * m * h : ℕ) +
        3 / η * ∑ s : Struct63 (2 * m * h), ∑ l : NS3, NSEq24.fn227 G.toImpZeroImp ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2 * m * h : ℕ) : ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.sum_struct_mul_sum (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
        linarith

theorem sum_struct_mul_sum_of_atTop_exists {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : ImpZero P) (ι : Pred59 m → P) (Φ : Plane → P),
      (∀ a a' : Plane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : Plane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (toLpEqGtDivSub p)| ≤ κ) →
      ∑ s : Struct63 (2 * m * h), ∑ l, G.d (G.geodPt (Φ (toLpEqGtSubOne s)) (ι (target (fn237 s) l)) (1 / (2 * m * h : ℕ)))
          (Φ (toLpEqGt (oneSuccOne s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : LabelledNetwork (2 * m * h), G.d (Φ (toLpEqGt (oneLastZero e))) (ι (eqOne2 (oneDivNatDef e))) ≤ ε := by
  have hlim : ∀ᶠ m : ℕ in atTop, (12 + 288 / ε) / (m : ℝ) ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m h6 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ : (1 : ℝ) / m ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ : (1 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit : (12 + 288 / ε) / (m : ℝ) = 12 * (1 / m) + 288 / ε / m := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (sum_struct_mul_sum_geodPt_toLp_target G hm hh (hκ.trans hμ) (by positivity : 0 < ε / 4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε / (m : ℝ) := by field_simp; ring
    have h₂ : (2 : ℝ) / m = 2 * (1 / m) := by ring
    linarith
  · have h₁ : 0 ≤ 288 / ε / (m : ℝ) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / m := by positivity
    linarith [NSEq24.Eq7.toLp_oneLast_eqOne_oneDiv (F := G.toImpZeroImp) hι e]

end finAddFinFinOption

end CoreLib
