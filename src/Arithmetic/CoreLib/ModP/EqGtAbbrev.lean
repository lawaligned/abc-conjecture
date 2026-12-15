module

public import Arithmetic.CoreLib.ModP.IsCoprimeAndZeroLe
import Arithmetic.CoreLib.ModP.Even

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP

section Real
variable {p : ℕ} [Fact p.Prime]
theorem tendsto_eq_gt_defOne (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsCoprimeAndIsCoprime (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (defOnePointEq (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, elimDivCoeff (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := NSAux23.tendsto_eq_gt_sSup ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, IsCoprimeAndIsCoprime (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (defOnePointEq (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [NSAux23.sSup_eq_defOne (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := NSAux23.elimDiv_eq ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def fn88 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (tendsto_eq_gt_defOne N ω).choose
def abbrevFinsetOnePoint (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (tendsto_eq_gt_defOne N ω).choose_spec.choose
abbrev eqGtAbbrev (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := fn88 N fun _ => ω
abbrev eq12 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := abbrevFinsetOnePoint N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_eq_gt_defOne_div_pow_atTop (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsCoprimeAndIsCoprime (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (defOnePointEq (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (fn88 N ω)) ∧
      (0 < fn88 N ω → ∀ᶠ e in atTop, elimDivCoeff (f e) (g e) = abbrevFinsetOnePoint N ω) :=
  (tendsto_eq_gt_defOne N ω).choose_spec.choose_spec f g h
private theorem tendsto_eq_gt_sSup_div_pow_atTop : Tendsto (fun e => (NSAux23.sSupAbsExists (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (fn88 N ω)) := by
  obtain ⟨F, G, h⟩ := NSAux23.zMod_isCoprime_of_exists ω N
  exact (tendsto_eq_gt_defOne_div_pow_atTop N ω F G h).1.congr fun e => by rw [NSAux23.sSup_eq_defOne (h e)]
theorem eq_and_abbrevFinset_eq {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (defOnePointEq (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (fn88 N ω : ℝ) = δ ∧ abbrevFinsetOnePoint N ω = elimDivCoeff f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < defOnePointEq (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (NSAux23.zero_lt_pow2 e)).1 he
  have h6 : (fn88 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_eq_gt_sSup_div_pow_atTop N ω) hl ?_
    filter_upwards [hp] with e he
    rw [NSAux23.sSup_eq_defOne (NSAux23.isCoprime4 (NSAux23.even2 ω e) (hc e) he)]
  refine ⟨h6, ?_⟩
  obtain ⟨F, G, hFG⟩ := NSAux23.zMod_isCoprime_of_exists ω N
  have h0 : 0 < fn88 N ω := NNReal.coe_pos.1 (h6 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendsto_eq_gt_defOne_div_pow_atTop N ω F G hFG).2 h0).and hp).exists
  rw [← h1, NSAux23.elimDiv_eq_elimDiv2 (NSAux23.even2 ω e) (hFG e) (hc e) h2, NSAux23.elimDiv_expand_pow_expand]
theorem abs_sub_abs_le_sum_mem_abs : |(fn88 N ω : ℝ) - fn88 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_eq_gt_sSup_div_pow_atTop N ω).sub (tendsto_eq_gt_sSup_div_pow_atTop N ω')).abs (NSAux23.tendsto_eq_gt_sum ω ω')
    fun e => NSAux23.aux268 (NSAux23.even2 ω' e) (NSAux23.even2 ω e) e 0
theorem min_eq_zero_or (h : abbrevFinsetOnePoint N ω ≠ abbrevFinsetOnePoint N ω') :
    min (fn88 N ω) (fn88 N ω') = 0 ∨ (fn88 N ω : ℝ) + fn88 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := NSAux23.zMod_isCoprime_of_exists ω N
  obtain ⟨F', G', x2⟩ := NSAux23.zMod_isCoprime_of_exists ω' N
  obtain ⟨t, hφ⟩ := tendsto_eq_gt_defOne_div_pow_atTop N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_eq_gt_defOne_div_pow_atTop N ω' F' G' x2
  refine le_of_tendsto_of_tendsto (t.add t') (NSAux23.tendsto_eq_gt_sum ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he x3
  have hle := (NSAux23.elimDiv_eq_elimDiv_or (NSAux23.even2 ω' e) (x2 e) (hFG e).1).resolve_left
    fun fn94 => h (he.symm.trans (fn94.symm.trans x3))
  have hle' : (defOnePointEq (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(defOnePointEq (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (NSAux23.zero_lt_pow2 e).le
  have hlip := NSAux23.aux202 (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem le_sum_mem2 : fn88 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := NSAux23.zMod_isCoprime_of_exists ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendsto_eq_gt_defOne_div_pow_atTop N ω F G hFG).1 fun e => ?_
  have h : (defOnePointEq (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast NSAux23.defOne_le_sum_mem (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (NSAux23.zero_lt_pow2 e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => NSAux23.le61 ω e v
theorem eq_gt_mul_eq_mul_and_zero : fn88 N (fun v => p * ω v) = p * fn88 N ω ∧
    (0 < fn88 N ω → abbrevFinsetOnePoint N (fun v => p * ω v) = abbrevFinsetOnePoint N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := NSAux23.zMod_isCoprime_of_exists ω N
  obtain ⟨t, hφ⟩ := tendsto_eq_gt_defOne_div_pow_atTop N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_eq_gt_defOne_div_pow_atTop N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => NSAux23.mul_add2 ω e ▸ hFG (e + 1)
  have hδ : fn88 N (fun v => p * ω v) = p * fn88 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [NSAux23.mul_add2, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end CoreLib.ModP
