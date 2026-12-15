import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.NSFieldNumberField.LiftDefSubfields
import Arithmetic.ExplicitBounds.CountingFieldsBounds.Defs

section

noncomputable section

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FieldNumberImpFieldNumberImpFinAdd
open _root_.AbcStatement2

theorem tower2_add_le_tower2_add (h y c : ℕ) : tower2 h y + c ≤ tower2 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ tower2 h y + c ≤ 2 ^ tower2 h (y + c)
    have key : ∀ a b : ℕ, 0 < a → c + 1 ≤ b → a + c ≤ a * b := fun a b ha hb => by nlinarith
    calc 2 ^ tower2 h y + c ≤ 2 ^ tower2 h y * 2 ^ c :=
          key _ _ (Nat.two_pow_pos _) Nat.lt_two_pow_self
      _ = 2 ^ (tower2 h y + c) := (pow_add _ _ _).symm
      _ ≤ 2 ^ tower2 h (y + c) := Nat.pow_le_pow_right two_pos ih

theorem tower2_le_tower2_2 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower2 h y ≤ tower2 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower2_add_le_tower2_add h y c)

theorem pow_le_pow_mul4 (g : ℕ) : g ^ g ≤ 2 ^ (g * g) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le g

theorem powMul_lt_pow_add (g : ℕ) : CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd g < 2 ^ (g + 4) ^ 2 := by
  unfold CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd NSOneLeOne.mulAddOnePowDef
  have hP : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have hQ : g ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le g
  have hsq : (g + 4) ^ 2 = g * g + g * 8 + 16 := by ring
  have h6 : 2 ^ (g + 4) ^ 2 = (2 ^ g) ^ g * (2 ^ g) ^ 8 * 2 ^ 16 := by
    rw [hsq, pow_add, pow_add, pow_mul, pow_mul]
  rw [h6]
  generalize 2 ^ g = P at hP hQ ⊢
  have hP1 : 1 ≤ P := by omega
  have h9 : 1 ≤ P ^ g := Nat.one_le_pow _ _ hP1
  have h3 : (g + 1) ^ 3 ≤ P ^ 8 := (Nat.pow_le_pow_left hP 3).trans
      (Nat.pow_le_pow_right hP1 (by norm_num))
  have h10 : P ≤ P ^ 8 := by simpa using Nat.pow_le_pow_right hP1 (show 1 ≤ 8 by norm_num)
  have h1 : g ^ g * (g + 1) ≤ P ^ g * P ^ 8 := Nat.mul_le_mul hQ (hP.trans h10)
  have h11 : P ^ 8 ≤ P ^ g * P ^ 8 := Nat.le_mul_of_pos_left _ h9
  have h8 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [h8]
  generalize g ^ g * (g + 1) = a at h1 ⊢
  generalize (g + 1) ^ 3 = b at h3 ⊢
  generalize P ^ g * P ^ 8 = X at h1 h11 ⊢
  omega

theorem pow_add_one_pow (g A : ℕ) (hA : A = tower2 5 (6 * (g + 4) ^ 4 + 24)) :
    (3 ^ A + 1) ^ (g ^ g) ≤ tower2 6 (7 * (g + 4) ^ 4) := by
  have hy : 6 * (g + 4) ^ 4 + 24 + (1 + g * g) ≤ 7 * (g + 4) ^ 4 := by
    have h4 : (g + 4) ^ 4 = (g + 4) ^ 2 * (g + 4) ^ 2 := by ring
    have h2 : g * g + 16 ≤ (g + 4) ^ 2 := by nlinarith
    have h8 : 16 * (g + 4) ^ 2 ≤ (g + 4) ^ 2 * (g + 4) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [h4]
    generalize (g + 4) ^ 2 = Z at h2 h8 ⊢
    generalize Z * Z = W at h8 ⊢
    omega
  generalize 6 * (g + 4) ^ 4 + 24 = y at hy hA
  generalize 7 * (g + 4) ^ 4 = y' at hy
  have h9 : A = 2 ^ tower2 4 y := hA
  have h10 : tower2 6 y' = 2 ^ tower2 5 y' := rfl
  have h11 : tower2 5 y' = 2 ^ tower2 4 y' := rfl
  have hT : tower2 4 y + (1 + g * g) ≤ tower2 4 y' := (tower2_add_le_tower2_add 4 y _).trans (tower2_le_tower2_2 4 hy)
  rw [h10, h11, h9]
  generalize tower2 4 y = B at hT
  generalize tower2 4 y' = B' at hT
  have h14 : 3 ^ 2 ^ B + 1 ≤ 4 ^ 2 ^ B :=
    Nat.pow_lt_pow_left (by norm_num : 3 < 4) (Nat.two_pow_pos B).ne'
  have h4 : (4 ^ 2 ^ B) ^ (g ^ g) = 2 ^ (2 * (2 ^ B * g ^ g)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  have hgg : 2 * (2 ^ B * g ^ g) ≤ 2 ^ B' := by
    calc 2 * (2 ^ B * g ^ g) ≤ 2 ^ 1 * (2 ^ B * 2 ^ (g * g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_pow_mul4 g))
      _ = 2 ^ (B + (1 + g * g)) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ B' := Nat.pow_le_pow_right two_pos hT
  calc (3 ^ 2 ^ B + 1) ^ (g ^ g) ≤ (4 ^ 2 ^ B) ^ (g ^ g) := Nat.pow_le_pow_left h14 _
    _ = 2 ^ (2 * (2 ^ B * g ^ g)) := h4
    _ ≤ 2 ^ 2 ^ B' := Nat.pow_le_pow_right two_pos hgg

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FieldNumberImpFieldNumberImpFinAdd

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open _root_.NumberField Module CountingFields2 _root_.AbcStatement2
  CountingFieldsBounds2.TowerConstants2.FieldNumberImpFieldNumberImpFinAdd

theorem fieldNumber28 : FieldNumberImpFieldNumberImpFinAdd := by
  intro discriminant generated count g d h9 m M hm hmM
  classical
  cases d with
  | zero =>
    have hS : {K : Subfields2 | finrank ℚ K.1 = 0 ∧ (discr K.1).natAbs ≤ M ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd h (Module.finrank_pos).ne'
    rw [hS]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | succ n =>
    set N : ℕ := Fintype.card (Fin (n + 1) → Fin (n + 1)) with hN
    have hg0 : 0 < g := by omega
    have hn : n ≤ g := by omega
    have h10 : N ≤ g ^ g := by
      have hN' : N = (n + 1) ^ (n + 1) := by
        simp only [hN, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hN']
      exact (Nat.pow_le_pow_left h9 _).trans (Nat.pow_le_pow_right hg0 h9)
    have hcs : CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd g < 2 ^ (g + 4) ^ 2 :=
        FieldNumberImpFieldNumberImpFinAdd.powMul_lt_pow_add g
    have h11 : N * (g + 1) < 2 ^ (g + 4) ^ 2 := by
      have : N * (g + 1) ≤ CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd g := by
        unfold CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd
        exact (Nat.mul_le_mul_right _ h10).trans
            ((Nat.le_add_right _ (2 * g)).trans (Nat.le_add_right _ _))
      omega
    have h14 : NSOneLeOne.mulAddOnePowDef (n + 1) ≤
        NSOneLeOne.mulAddOnePowDef g := by
      unfold NSOneLeOne.mulAddOnePowDef
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
    have h15 : 2 * (n + 1) + NSOneLeOne.mulAddOnePowDef (n + 1) < 2 ^ (g + 4) ^ 2 :=
        by
      have : 2 * (n + 1) + NSOneLeOne.mulAddOnePowDef (n + 1) ≤
          CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd g := by
        unfold CountingFieldsBounds2.NSPowMulAdd.powMulAddOneAdd
        omega
      omega
    have h16 : ((2 ^ (g + 4) ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (g + 4) ^ 2 := by push_cast; rfl
    have hS1 : (1 : ℝ) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    obtain ⟨A, hA⟩ : ∃ A, A = tower2 5 (6 * (g + 4) ^ 4 + 24) := ⟨_, rfl⟩
    have h17 : 1 ≤ A := by
      rw [hA, show tower2 5 (6 * (g + 4) ^ 4 + 24) = 2 ^ tower2 4 (6 * (g + 4) ^ 4 + 24) from rfl]
      exact Nat.one_le_two_pow
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hm hmM)
    have h18 : (0 : ℝ) < M := by linarith
    have h19 : 0 ≤ Real.log M := Real.log_nonneg hM1
    set J : ℝ := (A : ℝ) + Real.log M with tendstoAtTop
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h17
    have h20 : 1 + Real.log M ≤ J := by rw [tendstoAtTop]; linarith
    have h22 : ((tower2 5 (6 * (g + 4) ^ 4 + 24) : ℕ) : ℝ) ≤ J := by
      rw [← hA, tendstoAtTop]; linarith
    have h24 : (m : ℝ) ≤ Real.exp J := by
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have h2 : Real.exp (Real.log M) = M := Real.exp_log h18
      have h3 : Real.exp (Real.log M) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
      linarith
    set P : Subfields2 → Prop := fun K => finrank ℚ K.1 = n + 1 ∧ (discr K.1).natAbs ≤ M ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m with hP
    have hgen : ∀ K : Subfields2, P K → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K.1,
        IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
          ∃ z, NSFieldNumberField.IntegralIsIntegralZero m π z ∧ ‖z‖ ≤ Real.exp ((2 : ℝ) ^ (g + 4) ^ 2 * J) ∧
            z 0 = NSFieldNumberField.NSAtMost.fn40 K (α π) := by
      intro K hK
      obtain ⟨hd, hD, hp⟩ := hK
      obtain ⟨α, hα, x2⟩ := generated n K.1 (NSFieldNumberField.NSAtMost.fn40 K) m hd
        (fun x => discriminant K.1 (NSFieldNumberField.NSAtMost.fn40 K) m x hp)
      refine ⟨α, hα, fun π => ?_⟩
      rcases x2 π with h0 | ⟨z, hz, h25, h26⟩
      · exact Or.inl h0
      · refine Or.inr ⟨z, hz, le_trans h25 (Real.exp_le_exp.mpr ?_), h26⟩
        have hD1 := NSFieldNumberField.NSAtMost.one_le_abs_discr_abs K.1
        have h27 : |(discr K.1 : ℝ)| ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hD
        have h28 : Real.log |(discr K.1 : ℝ)| ≤ Real.log M := Real.log_le_log (by linarith) h27
        have h29 : 0 ≤ Real.log |(discr K.1 : ℝ)| := Real.log_nonneg hD1
        have h30 : ((2 * (n + 1) + NSOneLeOne.mulAddOnePowDef (n + 1) : ℕ) : ℝ) ≤ (2
            : ℝ) ^ (g + 4) ^ 2 := by
          rw [← h16]; exact_mod_cast h15.le
        calc ((2 * (n + 1) + NSOneLeOne.mulAddOnePowDef (n + 1) : ℕ) : ℝ) * (1 +
            Real.log |(discr K.1 : ℝ)|)
            ≤ (2 : ℝ) ^ (g + 4) ^ 2 * (1 + Real.log |(discr K.1 : ℝ)|) :=
              mul_le_mul_of_nonneg_right h30 (by linarith)
          _ ≤ (2 : ℝ) ^ (g + 4) ^ 2 * J := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    choose α x3 x4 using hgen
    let γ : Subfields2 → (Fin (n + 1) → Fin (n + 1)) → ℂ := fun K π =>
      if h : P K then NSFieldNumberField.NSAtMost.fn40 K (α K h π) else 0
    have hinj : Set.InjOn γ {K | P K} := by
      intro K₁ h₁ K₂ h₂ hg
      have h₁' : P K₁ := h₁
      have h₂' : P K₂ := h₂
      have h33 : (fun π => (α K₁ h₁' π : AlgebraicClosure ℚ)) = fun π =>
          (α K₂ h₂' π : AlgebraicClosure ℚ) := by
        funext π
        have := congrFun hg π
        have e₁ : γ K₁ π = NSFieldNumberField.NSAtMost.fn40 K₁ (α K₁ h₁' π) := dite_eq_left h₁'
        have e₂ : γ K₂ π = NSFieldNumberField.NSAtMost.fn40 K₂ (α K₂ h₂' π) := dite_eq_left h₂'
        rw [e₁, e₂] at this
        exact NSFieldNumberField.NSAtMost.liftDefSubfields2.toRingHom.injective this
      apply Subtype.ext
      rw [NSFieldNumberField.NSAtMost.one_eq_adjoin_range K₁ _ (x3 K₁ h₁'),
          NSFieldNumberField.NSAtMost.one_eq_adjoin_range K₂ _ (x3 K₂ h₂'), h33]
    set E : ℝ := Real.exp (J / (2 : ℝ) ^ (g + 4) ^ 2) with hE
    have hbound : ∀ t : Finset Subfields2, ↑t ⊆ {K | P K} → (t.card : ℝ) ≤ (E + 1) ^ N := by
      intro t ht
      let T : (Fin (n + 1) → Fin (n + 1)) → Finset ℂ := fun π => (t.image fun K => γ K π).erase 0
      have hT : ∀ π, ((T π).card : ℝ) ≤ E := by
        intro π
        refine count g n m π J (T π) hn h22 hm h24 fun y hy => ?_
        simp only [T, Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨hy0, K, hK, rfl⟩ := hy
        have hPK : P K := ht hK
        simp only [γ, dite_eq_left hPK] at hy0 ⊢
        rcases x4 K hPK π with h0 | ⟨z, hz, h25, h26⟩
        · exact absurd (by rw [h0, map_zero] :
                             NSFieldNumberField.NSAtMost.fn40 K (α K hPK π) = 0) hy0
        · exact ⟨z, hz, h25, h26⟩
      have hsub : t.image γ ⊆ Fintype.piFinset fun π => insert 0 (T π) := by
        intro y hy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hy
        rw [Fintype.mem_piFinset]
        intro π
        by_cases h0 : γ K π = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hK⟩)
      have hcard : t.card = (t.image γ).card :=
        (Finset.card_image_of_injOn (fun K₁ h₁ K₂ h₂ => hinj (ht h₁) (ht h₂))).symm
      have h1 : ((t.image γ).card : ℝ) ≤ ∏ π, ((insert 0 (T π)).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Fintype.card_piFinset] at this
        exact_mod_cast this
      have h2 : ∏ π, ((insert 0 (T π)).card : ℝ) ≤ ∏ x5 : Fin (n + 1) → Fin (n + 1), (E + 1) := by
        refine Finset.prod_le_prod₀ (fun π _ => Nat.cast_nonneg _) fun π _ => ?_
        have := Finset.card_insert_le (0 : ℂ) (T π)
        have h3 : ((insert 0 (T π)).card : ℝ) ≤ (T π).card + 1 := by exact_mod_cast this
        linarith [hT π]
      rw [Finset.prod_const, Finset.card_univ, ← hN] at h2
      rw [hcard]
      linarith
    set R : ℝ := (M : ℝ) ^ (1 / (2 : ℝ) ^ (g + 4) ^ 2) with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by positivity)
    have h34 : Real.exp A ≤ (3 : ℝ) ^ A := by
      rw [← mul_one (A : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) A
    have h35 : E + 1 ≤ ((3 : ℝ) ^ A + 1) * R := by
      have hsplit : J / (2 : ℝ) ^ (g + 4) ^ 2 =
          A / (2 : ℝ) ^ (g + 4) ^ 2 + Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2) := by
        rw [tendstoAtTop, add_div, mul_one_div]
      have h36 : Real.exp (Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2)) = R := by
        rw [hR, Real.rpow_def_of_pos h18]
      have hAs : (A : ℝ) / (2 : ℝ) ^ (g + 4) ^ 2 ≤ A := div_le_self (by linarith) hS1
      have h1 : E ≤ (3 : ℝ) ^ A * R := by
        rw [hE, hsplit, Real.exp_add, h36]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hAs).trans h34) (by linarith)
      have h2 : ((3 : ℝ) ^ A + 1) * R = (3 : ℝ) ^ A * R + R := by ring
      rw [h2]
      exact add_le_add h1 hR1
    have h6 : (1 / (2 : ℝ) ^ (g + 4) ^ 2) * N ≤ 1 / ((g : ℝ) + 1) := by
      have h37 : (N : ℝ) * ((g : ℝ) + 1) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := by
        rw [← h16]; exact_mod_cast h11.le
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h38 : R ^ N ≤ (M : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul h18.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 h6
    have hconst : ((3 : ℝ) ^ A + 1) ^ N ≤ (tower2 6 (7 * (g + 4) ^ 4) : ℕ) := by
      have h1 : (3 ^ A + 1) ^ N ≤ (3 ^ A + 1) ^ (g ^ g) := Nat.pow_le_pow_right (Nat.succ_pos _) h10
      have h2 : (3 ^ A + 1) ^ N ≤ tower2 6 (7 * (g + 4) ^ 4) := h1.trans
          (FieldNumberImpFieldNumberImpFinAdd.pow_add_one_pow g A hA)
      exact_mod_cast h2
    apply NSFieldNumberField.NSAtMost.atMost2
    intro t ht
    refine le_trans (hbound t ht) ?_
    calc (E + 1) ^ N ≤ (((3 : ℝ) ^ A + 1) * R) ^ N := pow_le_pow_left₀ (by positivity) h35 N
      _ = ((3 : ℝ) ^ A + 1) ^ N * R ^ N := mul_pow _ _ _
      _ ≤ (tower2 6 (7 * (g + 4) ^ 4) : ℕ) * (M : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul hconst h38 (pow_nonneg (zero_le_one.trans hR1) N) (Nat.cast_nonneg _)

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
