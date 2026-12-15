module

public import Arithmetic.CoreLib.NSAbsFinEq.NrmCombPowEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAddFintype
open MetricCone ModP Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ModP.CombFintypeImp W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω δ => E δ ω)
include hE

theorem inner__comb_add_sum {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    MetricCone.inner_ h (𝒥.comb E b) + ∑ x ∈ S, MetricCone.inner_ h (𝒥.comb E (P x)) ≤
      MetricCone.inner_ h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.add_eq_add E (P x) _ hE]
    linarith [inner__add_inner__inner_ h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem card_mul_linForm_le (h6 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, field32 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * linForm η b w ≤ MetricCone.inner_ (fn238 T (fun v => 𝒥.comb (fn215 E α γ v) w) s) (𝒥.comb (fn215 E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (fn215 E α γ t) b = 𝒥.comb E b := fun t =>
    comb_eq_comb hE h6 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (sum_mem_inner__le T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, inner__eq_sum_mul 𝒥 (isUniform20 hE h6 v), linForm_eq_linForm]

theorem aux245 (h6 : α ≠ γ) (hK : 𝒥.FinOmegaImp) (hη : 0 < η) (h8 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ upperEnd η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, field32 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • eq12 α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := fn238 T (fun v => 𝒥.comb (fn215 E α γ v) w) s
    T.card * linForm η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * logRatio η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L) / p) ≤
      MetricCone.inner_ h (𝒥.comb (fn215 E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • eq12 α γ x.1 x.2
  have parts : ∀ x, T.card * linForm η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * logRatio η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L) / p ≤ MetricCone.inner_ h (𝒥.comb (fn215 E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have Pred41 : ∀ l m, field32 α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [field_add_eq_field, hb, field_sum_mem_eq, P, field_smul_eq_mul, field_eq_and_eq h6, zero_add]
    have := aux266 𝒥 hE h6 hK hη h8 x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [Pred41]; positivity)
      (by
        rw [Pred41]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : linForm η w w = linForm η b w + ∑ x, linForm η (P x) w := by
    nth_rw 1 [hw]
    rw [linForm_add_eq_linForm, linForm_sum_mem_eq]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * logRatio η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * logRatio η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have indicMulIndic := inner__comb_add_sum 𝒥 (isUniform20 hE h6 s) Finset.univ b P h
  rw [← hw] at indicMulIndic
  have := card_mul_linForm_le 𝒥 hE h6 hb w T s
  rw [norm, mul_add]
  linarith

theorem nrm_comb_le_mul_sum_mul_card (hη : 0 < η) (h8 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ upperEnd η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : MetricCone.nrm (𝒥.comb E (eq48 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (nrm_comb_le_mul 𝒥 hE (zero_le_logRatio hη h8) (logRatio_le_one hη h8) _).trans ?_
  gcongr
  have field24 : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (le_upperEnd hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left field24 (by positivity))
  simp only [Fintype.sum_prod_type, eq48, NNReal.coe_mul, toNNReal_eq h8 fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem zero_le_card_mul (hη : 0 < η) (h8 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ upperEnd η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (zero_lt12 h8 (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (le_upperEnd hη (hl x hx).1).trans (hl x hx).2

theorem mul_mul_pow {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h9 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end CoreLib.NSAbsFinEq.NSAddFintype
