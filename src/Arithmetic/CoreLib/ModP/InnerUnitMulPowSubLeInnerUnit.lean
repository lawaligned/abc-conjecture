module

public import Arithmetic.CoreLib.ModP.SpreadStepMulPowDiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {M N : FinSystem.{0} K}

theorem OppositeRangeEq.eq_and2 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : ProjLine.OppositePair M} (he : OppositeRangeEq V V' κ θ R e)
    (hκ : κ ≠ 0) (d : FinSystem.FintypeSubImp M N) (hd : RFiltration.Opposite (d.unit2 V) (d.unit2 V')) :
    ∃ e' : ProjLine.OppositePair N, OppositeRangeEq (d.unit2 V) (d.unit2 V') κ θ R e' ∧ e'.z = d.unit2 e.z ∧ e'.z' = d.unit2 e.z' := by
  obtain ⟨e', h6⟩ := oppositeRange hd hκ θ R
  have hz : e'.z = d.unit2 e.z := by
    rw [h6.z, he.z]
    exact (pushforward_smul_aux_eq _ _ _ R κ θ V).symm
  obtain ⟨pred5, prod, -⟩ := pred_unit_and_inner_ d hd he.aux25.2
  refine ⟨e', h6, hz, h6.eq391 (eq_zero49 ?_ ?_) pred5⟩
  · rw [hz, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, (nrm_eq_nrm_and e.opposite2).1]
  · rw [hz, nrm_unit_eq_nrm3, ← (nrm_eq_nrm_and e.opposite2).2.1]
    exact (RFiltration.inner__pushforward_eq_inner_ _ _ _ (by rw [inner__eq_inner_, inner__eq_inner_ V]; exact prod.le) (he.step_eq_top_or hκ)).le

theorem unit_eq_unit5 {e : ProjLine.OppositePair M} {e' : ProjLine.OppositePair N} (d : FinSystem.FintypeSubImp M N) (hR : e'.R = e.R) (hz : e'.z = d.unit2 e.z)
    (hz' : e'.z' = d.unit2 e.z') {S : M.Sub Unit} (hS : RFiltration.Pred37 e.z e.z' S)
    (hS' : RFiltration.Pred37 e'.z e'.z' (d.eq53 Unit S)) {m : ℤ} (hm : m ∈ iccSubTheorem e') :
    d.eq53 Unit S ⊓ fn256 e' m = d.eq53 Unit (S ⊓ fn256 e m) := by
  have le : ∀ m, d.eq53 Unit (S ⊓ fn256 e m) ≤ d.eq53 Unit S ⊓ fn256 e' m := fun m => by
    rw [fn256, fn256, hz, hz']
    exact ((d.eq53 Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.eq53 Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ iccSubTheorem e', val (d.eq53 Unit (S ⊓ fn256 e m)) = ∑ m ∈ iccSubTheorem e', val (d.eq53 Unit S ⊓ fn256 e' m) := by
    rw [← eq_sum_mem_iccSub hS', iccSubTheorem, hR]
    simp only [FinSystem.eq_dimOf, d.dimOfEqDimOf]
    exact (eq_sum_mem_iccSub hS).symm
  exact (ModularVal.eq179 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => ModularVal.le79 (le m)).1 sum m hm).ge).symm

theorem sum_inner__eq_sum {ι : Type} [Fintype ι] {e : ProjLine.OppositePair M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, RFiltration.Pred64 e.z e.z' (x i)) (hy : ∀ i, RFiltration.Pred64 e.z e.z' (y i)) (hz : RFiltration.Pred64 e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ iccSubTheorem e, ∀ t, (x i).step t ⊓ fn256 e m = (y (σ m i)).step t ⊓ fn256 e m) :
    ∑ i, inner_ (x i) z = ∑ i, inner_ (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => RFiltration.inner__eq_inner__indic_step_sub (x i) z,
    Finset.sum_congr rfl fun i _ => RFiltration.inner__eq_inner__indic_step_sub (y i) z,
    ← integral_finsetSum _ fun i _ => RFiltration.integrable_eq_gt3 _ z,
    ← integral_finsetSum _ fun i _ => RFiltration.integrable_eq_gt3 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, inner__indic_eq_sum (hx _ t) hz, inner__indic_eq_sum (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => inner_ (RFiltration.indic ((y i).step t ⊓ fn256 e m)) z

private theorem aux93 {J : ℕ} (tendstoAtTop : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 tendstoAtTop
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : Struct34 K} {α α' β β' : M.F}
theorem inner__unit_mulPow_sub_le_inner__unit (hM : M.totalOf = 1) (H : OppositeAndModP α α' β β') (hβ : RFiltration.Opposite β' β) (ξ : DefEqEq Λ M)
    (hξ : ∀ t, RFiltration.Pred64 (α ⊞₂ β) (α' ⊞₂ β') (ξ.eq20 t)) (s : OnePoint K) (d : FinSystem.FintypeSubImp M N)
    (hd : RFiltration.Opposite (d.unit2 (α ⊞₂ β)) (d.unit2 (α' ⊞₂ β'))) (z : N.F)
    (hz : RFiltration.Pred64 (d.unit2 (α ⊞₂ β)) (d.unit2 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ n2 : ℕ, ∀ ϱ ≥ n2, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p hβ j θ ϱ))) z - ε ≤ inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p H.field78 j θ ϱ))) z := by
  have hn := zero_le_nrm z
  obtain ⟨n2, J, tendstoAtTop, main⟩ := zero_lt_and_ge (p := p) hM H hβ ξ hξ s (show 0 < ε / (nrm z + 1) by positivity)
  refine ⟨n2, fun ϱ x2 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, imp2⟩ := main ϱ x2 j
  obtain ⟨e', h6, h8, h9⟩ := he.eq_and2 hκ d hd
  have h10 : ∀ t, RFiltration.Pred64 e.z e.z' (ξ.eq20 t) := fun t => he.pred5 (hξ t)
  have x3 := fun i => ξ.pred66 j s (c i) e.opposite2 h10 (hc i).pred5.1 (hc i).pred5.2
  have x4 := fun θ => ξ.pred66 j s (mulPowDefOppositePairSub p H.field78 j θ ϱ) e.opposite2 h10 (H.pred_mulPow_and_pred_mulPow he j θ ϱ).1
    (H.pred_mulPow_and_pred_mulPow he j θ ϱ).2
  have down : ∀ {x : M.F}, RFiltration.Pred64 e.z e.z' x → RFiltration.Pred64 e'.z e'.z' (d.unit2 x) := fun hx => by
    have opposite2 := e'.opposite2
    rw [h8, h9] at opposite2 ⊢
    exact (pred_unit_and_inner_ d opposite2 hx).1
  choose σ hσ fract using aux93 tendstoAtTop
  have perm : ∑ i, inner_ (d.unit2 (ξ.fn275 j s (c i))) z =
      ∑ i : Fin J, inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p H.field78 j ((i : ℕ) / J) ϱ))) z := by
    refine sum_inner__eq_sum (fun i => down (x3 i)) (fun i => down (x4 _)) (h6.pred5 hz) hσ fun i m hm t => ?_
    have hR := h6.range.trans he.range.symm
    refine (unit_eq_unit5 d hR h8 h9 (x3 i t) (down (x3 i) t) hm).trans
      (Eq.trans ?_ (unit_eq_unit5 d hR h8 h9 (x4 _ t) (down (x4 _) t) hm).symm)
    rw [step_eq_step12 j s ξ h10 (hc i).pred5 (H.pred_mulPow_and_pred_mulPow he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p hβ j ((i : ℕ) / J) ϱ))) z - inner_ (d.unit2 (ξ.fn275 j s (c i))) z ≤
      nrm z * dist (ξ.fn275 j s (c i)) (ξ.fn275 j s (mulPowDefOppositePairSub p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [inner__eq_inner_ _ z, inner__eq_inner_ _ z, dist_comm]
    refine (inner__sub_inner__le_nrm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (lipschitzWith_one_unit2 d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : nrm z * (J * (ε / (nrm z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, tendstoAtTop⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p H.field78 j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left imp2 hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 tendstoAtTop)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end CoreLib.ModP
