import Arithmetic.ExplicitBounds.NSOneAlgebraMap.LeCardMulSup
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.AbsAddAlgebraMapMul
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.AbsExistsOver
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.IsIntegralAdjoinAlgebraicNumbers2Value
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.OneAbcNullLeOne
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.SizedSumMulPow

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D
private theorem Struct21.eq140 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (Pred36 : Struct21 Ω)
    {v : Place2 Ω}
    {b b' : AlgebraicNumbers2} {e e' : ℕ} (h : Pred36.Over v b e) (h' : Pred36.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h6 : b = b' := by
    by_contra h8
    have h1 : v.1 (algebraMap AlgebraicNumbers2 Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm h8))
    have h2 : algebraMap AlgebraicNumbers2 Ω (b' - b) = (Pred36.t - algebraMap AlgebraicNumbers2 Ω b) - (Pred36.t - algebraMap AlgebraicNumbers2 Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (Pred36.t - algebraMap AlgebraicNumbers2 Ω b) (Pred36.t - algebraMap AlgebraicNumbers2 Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst h6
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem fieldAlgebra5 : FieldAlgebraImpFieldAlgebraImpFieldAlgebra := by
  classical
  unfold FieldAlgebraImpFieldAlgebraImpFieldAlgebra FieldNumberFieldStruct3
  intro h6 x2 hPK hU hN K _ _ δ Λ M i Ω _ _ Pred36 y hg
  obtain ⟨h8, x3⟩ := M.one_le_finrankAlgebraic_and i Pred36 y hg
  have hδ : 1 ≤ δ := h8.trans x3
  obtain ⟨hfin, hcard⟩ := M.finite_and_ncard_le i Pred36 y h6 hU hg
  have h9 : ∀ v : Place2 Ω, ∃ e : ℕ, ∃ W : Submodule AlgebraicNumbers2 (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2),
      v ∈ Pred36.absExistsOver → (∃ b, Pred36.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (Pred36.d (M.abcNull i Pred36 y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases fn94 : v ∈ Pred36.absExistsOver
    · obtain ⟨b, e, h10, he⟩ := fn94
      obtain ⟨W, hW, x4⟩ := M.ne_top_and_not_mem i Pred36 y h6 x2 hPK hU hg h10 he
      exact ⟨e, W, fun _ => ⟨⟨b, h10⟩, hW, x4⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h fn94⟩
  choose x5 WF hF using h9
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have x6 := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt x6] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt x6] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, x7⟩ := le_card_mul_sup (F := AlgebraicNumbers2) _ hε hfin.toFinset WF
    (fun v fn94 => (hF v (hfin.mem_toFinset.mp fn94)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.abcNull i Pred36 y (fun p => (j : AlgebraicNumbers2) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have h11 : w = Pred36.fn8 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y (C M.R)) δ (2 * δ ^ 4)
      (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y (sum2 K δ j) /
        value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y (C M.Δ)) := by
    simp only [hw, Struct30.abcNull, value2_sum_eq_sum, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', x8, h14⟩ := hN K δ Λ _ M i Ω Pred36 y (sum2 K δ j) hg (sized_sum_mul_pow δ j)
  dsimp only at h14
  have x9 := h11.trans h14
  have h15 : IsIntegral (Algebra.adjoin AlgebraicNumbers2 {Pred36.t}) w := by
    rw [h11]
    exact M.isIntegral_adjoin_algebraicNumbers2_value2 i Pred36 y h6 hPK hN hg (sized_sum_mul_pow δ j)
  have x10 := M.isIntegral_adjoin_algebraicNumbers2 i Pred36 y hg
  have := Pred36.finite
  obtain ⟨x11, h16⟩ := abs_add_algebraMap_mul (k := AlgebraicNumbers2) Pred36.t y w hg.2.1
  have h17 : finrank AlgebraicNumbers2⟮Pred36.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left x3 2
  have h18 : ∀ v ∈ Pred36.absExistsOver,
      {c : AlgebraicNumbers2 | v.1 (Pred36.d w + c • Pred36.d y) < exp (x5 v - 1 : ℤ)}.Subsingleton := fun v fn94 =>
    algebraicNumbers2_abs_one_add v _ _ _
      ((hF v fn94).2.2 _ (x7 v (hfin.mem_toFinset.mpr fn94)))
  let f3 : Place2 Ω → Finset AlgebraicNumbers2 := fun v =>
    if h : {c : AlgebraicNumbers2 | v.1 (Pred36.d w + c • Pred36.d y) < exp (x5 v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (f3 v).card ≤ 1 := by
    intro v fn94
    have hs := h18 v (hfin.mem_toFinset.mp fn94)
    simp only [f3, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set fn136 := x11.toFinset ∪ hfin.toFinset.biUnion f3 with x12
  have h19 : fn136.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ x11]
      exact h16.trans h17
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : fn136.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : AlgebraicNumbers2)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, x13, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, x14, rfl⟩ := Finset.mem_image.mp x13
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp x14)
  have a4 : AlgebraicNumbers2⟮Pred36.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (x11.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have h20 : ∀ v ∈ Pred36.absExistsOver, ¬ v.1 (Pred36.d w + (c : AlgebraicNumbers2) • Pred36.d y) < exp (x5 v - 1 : ℤ) := by
    intro v fn94 h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr fn94, ?_⟩))
    simp only [f3, (h18 v fn94).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, x15⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((x15 0).2 0)
  have h22 := sized_add_mul_pow c hδ x8 M.sized.2.2.1
  have hD : value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y (C M.Δ) =
        aeval Pred36.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [value2, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp Pred36.transcendental _ h0))
  have v4 : value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y A' +
        (c : Ω) * y * value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) Pred36.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [value2, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold Sized at h22 ⊢
    exact ⟨h22.1, fun k => ⟨(h22.2 k).1, fun l =>
      ((h22.2 k).2 l).trans (mul_pow_add_one_mul_log_add hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [v4, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← x9]
  have hsint : IsIntegral (Algebra.adjoin AlgebraicNumbers2 {Pred36.t}) (w + (c : Ω) * y) :=
    h15.add ((isIntegral_natCast c).mul x10)
  refine ⟨hsint, a4, ?_⟩
  intro v b e fn94 he
  have h24 : v ∈ Pred36.absExistsOver := ⟨b, e, fn94, he⟩
  obtain ⟨⟨b', hv'⟩, -, x16⟩ := hF v h24
  have heq : x5 v = e := Struct21.eq140 Pred36 hv' fn94
  have hds : Pred36.d (w + (c : Ω) * y) = Pred36.d w + (c : AlgebraicNumbers2) • Pred36.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap AlgebraicNumbers2 Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have h25 := h20 v h24
  rw [heq, not_lt, ← hds] at h25
  refine le_antisymm ?_ h25
  refine Pred36.one_le_exp_sub2 x2 fn94 (Pred36.one_le_one5 ?_ hsint)
  have ht : Pred36.t = (Pred36.t - algebraMap AlgebraicNumbers2 Ω b) + algebraMap AlgebraicNumbers2 Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [fn94.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end ExplicitBounds2.NSOneAlgebraMap
