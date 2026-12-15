import Arithmetic.CountingFields.TorsionBound
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber7
import Arithmetic.ExplicitBounds.NSFieldNumberField.DvdProdMemDiscr
import Arithmetic.ExplicitBounds.NSFieldNumberField.AbsFinrankOneEqAnd
import Arithmetic.ExplicitBounds.NSFieldNumberField.MapSubOne
import Arithmetic.ExplicitBounds.NSFieldNumberField.DiscrNatAbsLePowFinrankPowAdd

section

namespace ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp
open CountingFields2
open _root_.NumberField Module

theorem atMost2_2 {S T : Set Subfields2} {x y : ℝ} (hT : AtMost2 T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : AtMost2 S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem atMost2_mul_pow {S : Set Subfields2} {T : ℕ → Set Subfields2} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → AtMost2 (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : AtMost2 S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have arg18 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have h8 : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h8 hε) hC)
  refine atMost2_2 ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum arg18
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem fn102 {C : ℕ → ℕ} (core : ZeroLtImpLeImp C) : UnramifiedOutsideWith2
    (addOne3 C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine atMost2_2 (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (NSFieldNumberField.NSFieldCharZero.NSDiscrNatAbs.discr_natAbs_le_pow_finrank_pow_add
        NSFieldNumberField.NSFieldCharZero.fieldNumber44 K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem discriminantMultiplicityWith2 {C : ℕ → ℕ} (h : UnramifiedOutsideWith2 C) :
    DiscriminantMultiplicityWith2 C :=
  fun g d hd D hD => atMost2_2 (h g d hd D hD)
      (NSFieldNumberField.NSFieldCharZero.NSAbsFinrankOne.absFinrank_subset d D) le_rfl

theorem nearlyLinearWith2 {C : ℕ → ℕ} (h : UnramifiedOutsideWith2 C) : NearlyLinearWith2 C := by
  intro g d hd X hX
  have h6 : 0 < X := by linarith
  refine atMost2_2 (atMost2_mul_pow (T := NSFieldNumberField.NSFieldCharZero.NSAbsFinrankOne.absFinrankOneEqAnd d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (discriminantMultiplicityWith2 h g d hd) h6.le le_rfl
        (NSFieldNumberField.NSFieldCharZero.NSAbsFinrankOne.subfields2_abs_finrank_one_eq_and_abs d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add h6, Real.rpow_one]
  ring

theorem malleUpperWith2 {C : ℕ → ℕ} (index : NSFieldNumberField.NSFieldCharZero.Subfields2PrimeImp) (h :
    UnramifiedOutsideWith2 C) :
    MalleUpperWith2 C := by
  intro g d a hd ha X hX
  have h6 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine atMost2_2 (atMost2_mul_pow (T :=
      NSFieldNumberField.NSFieldCharZero.NSAbsFinrankOne.fn102 d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, x2, hidx⟩
    obtain ⟨hm0, h8, hprimes⟩ := NSFieldNumberField.NSFieldCharZero.NSDvdProdMem.dvd_prod_mem_discr index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine NSFieldNumberField.NSFieldCharZero.NSDvdProdMem.le_pow_one_div ha (le_trans ?_ x2)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h8
  · rw [Real.rpow_add h6]
    ring

end ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp
