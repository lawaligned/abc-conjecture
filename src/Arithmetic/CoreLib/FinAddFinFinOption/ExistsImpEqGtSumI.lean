module

public import Arithmetic.CoreLib.ExistsImpFalseEq
public import Arithmetic.CoreLib.FinAddFinFinOption.ZeroFalseOne

@[expose] public section

open Finset Filter

namespace CoreLib

namespace finAddFinFinOption

theorem sum_zero_one_eq_sum {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def sumI₂₃Sum (t : LeTableFin u) (z : NS3 → Fin (2 ^ u)) : ℤ :=
  ∑ x2, ∑ i₂₃, ∑ x3, ∑ x4, (t.table 0 (z (zeroFalseOne 0)) x2 x3 : ℤ) * (t.table 1 (z (zeroFalseOne 1)) x2 x4 : ℤ) *
    (t.table 2 (z (zeroFalseOne 2)) i₂₃ x4 : ℤ) * (t.table 3 (z (zeroFalseOne 3)) i₂₃ x3 : ℤ)

theorem value2_eq_gt_zeroFalse (t : LeTableFin u) (z : NS3 → Fin (2 ^ u)) :
    t.value2 (fun v => z (zeroFalseOne v)) = sumI₂₃Sum t z / 2 ^ t.h := by
  simp [LeTableFin.value2, sumI₂₃Sum]

theorem abs_sumI_abs_le (t : LeTableFin u) (z : NS3 → Fin (2 ^ u)) : |(sumI₂₃Sum t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [sumI₂₃Sum, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem existsImp_eq_gt_sumI (t : LeTableFin u) : ExistsImpEqGtDef (fun z => (sumI₂₃Sum t z : ℚ))
    (falseEqTrue2 zeroFalseTheoremStruct fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine ExistsImpEqGtDef.existsImp_falseEq zeroFalseOne (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [sumI₂₃Sum, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (sum_zero_one_eq_sum (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem eq_zeroEq_eq_gt (z : NS3 → Fin (2 ^ u)) : fn91 _ z = zeroEqAnd u fun v => z (zeroFalseOne v) := by
  rw [fn91, zeroEqAnd, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [zeroFalseOne, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem sum_abs_le_pow_mul {T : (NS3 → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem zero_eq_sum_div {J C₀ : ℕ} (hu : 2 ≤ u) (tendstoAtTop : (J : ℝ) ≤ 2 ^ u)
    (h : ExistsFinImpLeTableFin u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (NS3 → Fin (2 ^ u)) → ℚ) (t : Fin J → LeTableFin u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (sumI₂₃Sum (t j) z : ℚ)) ∧
        Struct42 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, eqGt5⟩ := h
  set D : (NS3 → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (sumI₂₃Sum (t j) z : ℚ) with hD
  set Z' : (NS3 → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (zeroFalseOne v) with hZ'
  have h6 : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).value2 fun v => z (zeroFalseOne v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, value2_eq_gt_zeroFalse, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have h8 : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((fn91 (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := eqGt5 fun v => z (zeroFalseOne v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, h6, hZ', eq_zeroEq_eq_gt]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have h9 : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).value2 fun v => z (zeroFalseOne v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [value2_eq_gt_zeroFalse, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (h8 _)).trans (abs_sumI_abs_le _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [h6, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have h10 : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (h9 z)
    have h3 : |(fn91 _ z : ℝ)| ≤ 1 := by
      unfold fn91
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (h8 _)
    have h11 : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h14 : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, fn91 _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (sum_abs_le_pow_mul hE).trans ?_,
    div_le_self zero_le_one (h8 _), h8 _, (sum_abs_le_pow_mul h9).trans (le_trans (by gcongr; norm_num) h14),
    (sum_abs_le_pow_mul h10).trans h14⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end finAddFinFinOption

end CoreLib
