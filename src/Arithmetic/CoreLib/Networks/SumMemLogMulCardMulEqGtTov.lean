module

public import Arithmetic.CoreLib.Networks.SuppEqZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSNonnegZeroLe
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ} {s : ImpImp4 BitIdx ρ κ}

theorem PosZeroLt.sub_abs_add_sum [Nonempty ρ] {φ : ImpFintypeImp (BoolAbbrevFinset E)} {j n : ℕ} {L K : ℝ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}
    (h : PosZeroLt φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ cardMulSSup φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ subSumMul φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := suppEq h.ne
  have h1 := (hπ.nonnegZero2 h.pos h.ne).sum_mul_le_sum s.β
  simp only [hπ.sum_eq_inlFalse_div] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (subSumMul φ s I j L n τ + ∑ i, inlFalseInl τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem subSum_eqGt_tov412880_absInl (hs : s.AndAnd (Local2 I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → eqGtEq7 s I E j n τ ≠ 0 → SuppEqZero s.v τ π →
    subSumMul (eqGtG_nonneg F.toImpZeroImp (absInlFalse6 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - sumNegMulLogSum (fn195 π n)) := by
  classical
  obtain ⟨K, hK⟩ := defSum_eqGt_absInl_le hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [subSumMul, hπ.sumNeg_eq_sum_negMulLog, sub_le_iff_le_add, div_le_iff₀' hn', eqGt_eq_defSum]
  linarith [hK F j n L τ hj hL hn h0]

theorem eq_gt_and_eq [Nonempty ρ] (F : Flat) (hs : s.AndAnd (Local2 I E)) (Φ : ℕ × ℕ → ImpFintypeImp (BoolAbbrevFinset E))
    (hΦ : ∀ p {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (defSumLogStruct T (absInlFalse6 E p.2 p.1)))
    (J : ImpImpImpStructure BitIdx)
    (tendstoAtTop : ∀ β, Tendsto (fun p => cardMulSSup (Φ p) (s.defRescaleByImpImp β) I p.2 p.1) structureImpImpFlat (𝓝 (J (s.defRescaleByImpImp β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → BoolAbbrevFinset E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in structureImpImpFlat, PosZeroLt (Φ p) s I p.2 p.1 (n p) (τ p) ∧ SuppEqZero s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, NonnegZeroLe2 s.v (fun i => ∑ r, w r i) w ∧ AddSumMul J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (sumMulLog s.v (fn195 (π p) (n p)) - sumNegMulLogSum (fn195 (π p) (n p)))) structureImpImpFlat
        (𝓝 (sumMulLog s.v w)) := by
  obtain ⟨K, hK⟩ := subSum_eqGt_tov412880_absInl hs
  have hJs : Tendsto (fun p => cardMulSSup (Φ p) s I p.2 p.1) structureImpImpFlat (𝓝 (J s)) := tendstoAtTop s.β
  obtain ⟨w, hw, hcol, x3⟩ := nonnegZero_eq_gt_sum_and_tendsto_eq (v := s.v) structureImpImpFlat (π := fun p => fn195 (π p) (n p))
    (tendsto_eq_gt_one_atTop.mono_left structureImp_filter_le) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, structureImp_filter_le (le_one_and_le (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ x2
      refine ⟨hπ.nonnegZero2 ht.pos ht.ne, ?_⟩
      have h1 := ht.sub_abs_add_sum (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : subSumMul (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          subSumMul (eqGtG_nonneg F.toImpZeroImp (absInlFalse6 E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integral5 _ (integral6 s p.2) (n p) (τ p)) ht.ne
        simp only [subSumMul, eqGt_eq_defSum]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, x3⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_eq_gt_div_one_structureImp_zero 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (tendstoAtTop β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := card_mul_subSum_add (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum_eq_inlFalse_div, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem sum_mem_log_mul_cardMul_eqGt_tov412880 [Nonempty ρ] (C : SetFlatClosed) (hs : s.AndAnd (Local2 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ cardMulSSup (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E j L)) s I j L →
      ∃ n τ π, PosZeroLt (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E j L)) s I j L n τ ∧ SuppEqZero s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → ImpFintypeImp (BoolAbbrevFinset E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (BoolAbbrevFinset E → Fin n → StructVariableDef ρ κ I j) → ℚ,
            (ψ ℓ).val T = sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ (Flat.halfPerimeter (absInlFalse6 E j L)) T (absInlFalse6 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (cardMulSSup (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E j L)) s I j L - cardMulSSup (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (sumMulLog s.v (fn195 π n) - sumNegMulLogSum (fn195 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := sum_mem_log_mul_of_exists_le C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL x2 => ?_⟩
  have h6 : 0 < L := by linarith
  obtain ⟨n, τ, ht, x3⟩ := posZero_and_mul_log (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E j L)) hs hj h6 K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have h8 := ht.sub_abs_add_sum (by linarith) x2
  rw [subSumMul, le_sub_iff_add_le, le_div_iff₀' hn, eqGt_eq_defSum] at h8
  obtain ⟨π, h1, h2, h3, x4⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : SuppEqZero s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := eqGtEq7 s I E j n τ
  have x5 (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      cardMulSSup (eqGtG_nonneg C.F.toImpZeroImp (absInlFalse6 E j L)) s I j L - cardMulSSup (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (defSumLogStruct x (absInlFalse6 E j L)) -
          sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ (Flat.halfPerimeter (absInlFalse6 E j L)) x (absInlFalse6 E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ cardMulSSup (ψ ℓ) s I j L := card_mul_subSum_add (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [subSumMul, eqGt_eq_defSum, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((x4 P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right x3 _) _)
    (c := n * (sumMulLog s.v (fn195 π n) - sumNegMulLogSum (fn195 π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.sumNeg_eq_sum_negMulLog]
      simp only [sumMulLog, fn195]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (x5 ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end CoreLib.Networks.NSNonnegZeroLe
