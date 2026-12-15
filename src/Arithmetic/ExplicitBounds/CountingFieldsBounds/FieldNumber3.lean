import Arithmetic.V.NSExistsFiniteImp.ExistsFiniteImpFamEq
import Arithmetic.ExplicitBounds.NSFieldNumberField.ExistsEqTheoremFin
import Arithmetic.ExplicitBounds.NSDominates.FinrankEq

section

noncomputable section

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
open _root_.NumberField Module Polynomial Finset

theorem fieldNumber60 : FieldNumberFieldRingHom2 := by
  intro n K _ _ σ m hK x2
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := NSDominates.FieldCharImpAlgOfSize.finrankEq K (n + 1) hK
  obtain ⟨e, he⟩ := NSFieldNumberField.NSEqTop.zero_eq2 σ hK
  subst he
  set D : ℝ := 1 + Real.log |(discr K : ℝ)| with hD
  set B : ℝ := Real.exp (((2 * (n + 1) + NSOneLeOne.mulAddOnePowDef (n + 1) : ℕ) : ℝ)
      * D) with hB
  have hα : ∀ π : Fin (n + 1) → Fin (n + 1), ∃ a : K, (a = 0 ∧ ∀ y, y ∉
      NSFieldNumberField.NSEqTop.fn52 e π B) ∨
      (a ∈ NSFieldNumberField.NSEqTop.fn52 e π B ∧ ∀ y ∈ NSFieldNumberField.NSEqTop.fn52 e π B,
          ‖fun b => e b a‖ ≤ ‖fun b => e b y‖) := by
    intro π
    by_cases h : (NSFieldNumberField.NSEqTop.fn52 e π B).Nonempty
    · obtain ⟨a, ha, h6⟩ := Set.exists_min_image (NSFieldNumberField.NSEqTop.fn52 e π B)
        (fun y => ‖fun b => e b y‖)
        (NSFieldNumberField.NSEqTop.finite2 e π B) h
      exact ⟨a, Or.inr ⟨ha, h6⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun y hy => h ⟨y, hy⟩⟩⟩
  choose α hα using hα
  refine ⟨α, ?_, fun π => ?_⟩
  · by_contra hK₀
    set K₀ := IntermediateField.adjoin ℚ (Set.range α) with x3
    set π := NSFieldNumberField.NSEqTop.existsEqTheoremFin e K₀
    have h8 : (θ : K) ∉ K₀ :=
        fun h => hK₀ (NSFieldNumberField.NSEqTop.eq_top2 hK θ hT.linearIndependent K₀ h)
    set β : K := finrank K₀ K • (θ : K) - algebraMap K₀ K (Algebra.trace K₀ K θ) with hβ
    have h9 : Algebra.trace K₀ K β = 0 := by
      rw [hβ, map_sub, map_nsmul, Algebra.trace_algebraMap, sub_self]
    have h10 : β ≠ 0 := by
      intro h0
      apply h8
      have h1 : (finrank K₀ K : K) * (θ : K) ∈ K₀ := by
        have h11 : finrank K₀ K • (θ : K) = algebraMap K₀ K (Algebra.trace K₀ K θ) := by
          rw [hβ] at h0
          exact sub_eq_zero.1 h0
        rw [← nsmul_eq_mul, h11]
        exact (Algebra.trace K₀ K θ).2
      have h2 : (finrank K₀ K : K) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
      have h3 := K₀.mul_mem (K₀.inv_mem (K₀.natCast_mem (finrank K₀ K))) h1
      rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h3
    have h14 : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
    have h15 : IsIntegral ℤ β :=
      (h14.nsmul _).sub ((Algebra.isIntegral_trace h14).algebraMap)
    have h16 : finrank K₀ K ≤ n + 1 := by
      have := Module.finrank_mul_finrank ℚ K₀ K
      rw [hK] at this
      have hpos : 0 < finrank ℚ K₀ := Module.finrank_pos
      calc finrank K₀ K ≤ finrank ℚ K₀ * finrank K₀ K := Nat.le_mul_of_pos_left _ hpos
        _ = n + 1 := this
    have hH : ∀ b, ‖e b β‖ ≤ 2 * (n + 1) * house (θ : K) := by
      intro b
      have hs := NSFieldNumberField.NSEqTop.sum_mem_filter_eq e K₀
          (NSFieldNumberField.NSEqTop.fn40 e K₀ b) (θ : K)
      have hb : e b (algebraMap K₀ K (Algebra.trace K₀ K θ)) = NSFieldNumberField.NSEqTop.fn40 e
          K₀ b
          (Algebra.trace K₀ K θ) := rfl
      rw [hβ, map_sub, map_nsmul, hb, ← hs]
      have hsum : ‖∑ b' ∈ univ.filter
          (fun b' => NSFieldNumberField.NSEqTop.fn40 e K₀ b' =
              NSFieldNumberField.NSEqTop.fn40 e K₀ b),
          e b' (θ : K)‖ ≤
          (n + 1) * house (θ : K) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _
            (house (θ : K)) fun b' _ => norm_embedding_le_house _ _).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((univ.filter
            (fun b' => NSFieldNumberField.NSEqTop.fn40 e K₀ b' =
                NSFieldNumberField.NSEqTop.fn40 e K₀ b)).card :
            ℝ) ≤ n + 1 := by
          have := Finset.card_filter_le (univ : Finset (Fin (n + 1)))
            (fun b' => NSFieldNumberField.NSEqTop.fn40 e K₀ b' =
                NSFieldNumberField.NSEqTop.fn40 e K₀ b)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc (house_nonneg _)
      have h17 : ‖finrank K₀ K • e b (θ : K)‖ ≤ (n + 1) * house (θ : K) := by
        refine norm_nsmul_le.trans ?_
        have : ((finrank K₀ K : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast h16
        exact mul_le_mul this (norm_embedding_le_house _ _) (norm_nonneg _) (by positivity)
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (n + 1) * house (θ : K) + (n + 1) * house (θ : K) := add_le_add h17 hsum
        _ = 2 * (n + 1) * house (θ : K) := by ring
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
        have := Int.one_le_abs (NumberField.discr_ne_zero K)
        rw [← Int.cast_abs]
        exact_mod_cast this
      have := Real.log_nonneg h1
      linarith
    have h18 : house (θ : K) ≤ Real.exp ((NSOneLeOne.mulAddOnePowDef (n + 1) : ℝ) *
        D) := by
      have h1 := hT.logMaxOneLeMulAdd
      unfold NSFactPrimeField.oneAddLog4 at h1
      calc house (θ : K) ≤ max 1 (house (θ : K)) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (house (θ : K)))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [hD]; exact h1)
    have h19 : ‖fun b => e b β‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun b => (hH b).trans ?_
      have hx : (2 * (n + 1) : ℝ) ≤ Real.exp (2 * (n + 1)) := by
        have := Real.add_one_le_exp (2 * (n + 1) : ℝ)
        linarith
      have hx' : Real.exp (2 * (n + 1)) ≤ Real.exp (2 * (n + 1) * D) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hD1)
      calc 2 * (n + 1) * house (θ : K) ≤ Real.exp (2 * (n + 1) * D) * Real.exp
            ((NSOneLeOne.mulAddOnePowDef (n + 1) : ℝ) * D) :=
            mul_le_mul (hx.trans hx') h18 (house_nonneg _) (Real.exp_pos _).le
        _ = B := by
          rw [hB, ← Real.exp_add]
          congr 1
          push_cast
          ring
    have h20 : β ∈ NSFieldNumberField.NSEqTop.fn52 e π B := ⟨h15, h10,
        NSFieldNumberField.NSEqTop.sumMem_existsEq_eq_gt e K₀ β h9, h19⟩
    rcases hα π with ⟨_, hnone⟩ | ⟨hS, _⟩
    · exact hnone β h20
    · have hmem : α π ∈ K₀ := IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
      exact hS.2.1 (NSFieldNumberField.NSEqTop.eq_zero55 e K₀ (α π) hmem hS.2.2.1)
  · rcases hα π with ⟨h0, _⟩ | ⟨hS, h6⟩
    · exact Or.inl h0
    · exact Or.inr
        ⟨fun b => e b (α π), NSFieldNumberField.NSEqTop.integralIs_eq_gt e π B x2 (α π) hS h6,
            hS.2.2.2, rfl⟩


end ExplicitBounds2.CountingFieldsBounds2
