module

public import Arithmetic.CoreLib.ProjLine.EqSwapUnit

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem le242 {𝔟 h6 : SatIsSaturatedNamespace M} (h : 𝔟 ≤ h6) (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) :
    𝔟.fn275 g c ≤ h6.fn275 g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (map_le_map2 _ (inf_le_inf_right _ (SatIsSaturatedNamespace.le239 h g _))) _)

theorem const_eq_unit (hg : g.det ≠ 0) (c : OppositePair M) (S : M.Sub Unit) : (SatIsSaturatedNamespace.const S).fn275 g c = c.eq50 Unit S := by
  refine FinSystem.eq282 ?_ (by rw [dimOf_eq4 hg, SatIsSaturatedNamespace.const_eq_dimOf, c.dimOf_eq_dimOf5])
  rw [eq_iSup_fin_mul, unit_eq_iSup_eqGt]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (le229 fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := mem_oneComap_iff_exists_mem.1 hw
  rw [SatIsSaturatedNamespace.const_eq_boxProd_eq_gt S hg, mem_boxProd_one_iff_eq_gt_mem] at hx
  exact mem_oneComap_iff_exists.2 ⟨x j, mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : OppositePair M} {m : ℤ} (hz : c'.z = c.z.aux30 m) (hz' : c'.z' = c.z'.aux30 (-m))
include hz hz'

omit hz' in
private theorem eqGt_eq_eqGt_sub (k : ℤ) : eqGt4 c'.z k = eqGt4 c.z (k - m) := by
  rw [hz, eqGt4, RFiltration.aux_step_eq_step_sub, step_eq_eqGt _ (Int.cast_sub k m).symm]

omit hz in
private theorem eqGt_eq_eqGt_add2 (k : ℤ) : eqGt4 c'.z' k = eqGt4 c.z' (k + m) := by
  rw [hz', eqGt4, RFiltration.aux_step_eq_step_sub, step_eq_eqGt _ (m := k + m) (by simp)]

theorem eq411 (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) : fn108 𝔟 g c' = fn108 𝔟 g c := by
  have e : ∀ n N, window (eqGt4 c'.z) n (N + m) = window (eqGt4 c.z) n N := fun n N =>
    congrArg boxProd (funext fun i => by rw [eqGt_eq_eqGt_sub hz]; congr 1; ring)
  have e' : ∀ n N, fn264 c' n (N + m) = fn264 c n N := fun n N =>
    congrArg boxProd (funext fun i => by simp only [eqGt_eq_eqGt_sub hz, eqGt_eq_eqGt_add2 hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← lead_eqGt_eq 𝔟 hg h.1.1 h.1.2, ← lead_eqGt_eq 𝔟 hg h.2.1 h.2.2, lead, lead, eq19, eq19, add_right_comm, e, e, e']

theorem swap_unit_eq_swap (S : M.Sub Unit) : (swap c').eq50 Unit S = (swap c).eq50 Unit S := by
  rw [unit_eq_iSup_eqGt, unit_eq_iSup_eqGt, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ eqGt4 (swap c).z k) ⊔ eqGt4 (swap c).z (k + 1)) ⊓ eqGt4 (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, eqGt_eq_eqGt_sub hz, eqGt_eq_eqGt_add2 hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem eq479 (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) : 𝔟.fn275 g c' = 𝔟.fn275 g c := by
  rw [eq_swap_unit, eq_swap_unit, eq411 hz hz' hg, swap_unit_eq_swap hz hz']
end Cells

theorem eq429 (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) {c c' : OppositePair M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.fn275 g c' = 𝔟.fn275 g c :=
  eq479 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem eq518 (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) {c : OppositePair M} (hz : c.z = 0) : 𝔟.fn275 g c = 𝔟.eq20 (subZeroOne g) := by
  have hp : subZeroOne g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FinSystem.eq282 ?_ (by rw [dimOf_eq4 hg, 𝔟.dimOf_eq3 hp])
  let c₀ : OppositePair M := ⟨c.z, c.z', 0, c.opposite2, hz ▸ IntegralIn.trivObj⟩
  rw [← eq429 hg 𝔟 (c := c) (c' := c₀) rfl rfl, eq_iSup_fin_mul, ← 𝔟.one_map_coordOf_one_zero_eq_subZero hg]
  refine iSup_le fun j => inf_le_left.trans (le229 fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := mem_oneComap_iff_exists_mem.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [eqGt_eq_bot2 c₀.int (by simp), mem_bot_sub_unit_oneComap_iff_eq, sub_eq_zero] at h
  exact mem_map_oneComap_iff.2 ⟨x, hx, (actOn_eq (0 : Fin 1) x).trans h.symm⟩

section FactPrimeCommRingAlgFin
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem actOn_sub_smul_mem (h : ∀ k < i, y k ∈ U) : actOn M.W T y i - T i i • y i ∈ U := by
  rw [actOn_eq_sum_smul, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem actOn_mem (h : ∀ k ≤ i, y k ∈ U) : actOn M.W T y i ∈ U := by
  rw [← sub_add_cancel (actOn M.W T y i) (T i i • y i)]
  exact U.add_mem (actOn_sub_smul_mem hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end FactPrimeCommRingAlgFin

private theorem linFactor_eq_le_zero {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    linFactorZeroPow τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (linFactor τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [linFactorZeroPow, linFactor, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem le224 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : SatIsSaturatedNamespace M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.fn237 (τ * g) z R j ≤ 𝔟.fn237 g z R j := by
  have mono := 𝔟.monotone_eq_gt_pullback (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (map_le_iff_le_pullback.2 ?_) le_sup_right
  rw [inf_comm, SatIsSaturatedNamespace.fn125, ValLattice.iSup_eq_iSup3 mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → linFactorZeroPow τ e i k = 0 := fun i k hi => by
    rw [linFactor_eq_le_zero h, ite_eq_right (by omega)]
  have h6 : linFactorZeroPow τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [linFactor_eq_le_zero h, linFactor, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (eqGt4 z (R - i + if i < j then 1 else 0)).oneComapEqGt := fun k i hk => by
    have := (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx'.1 i
    rw [actOn_trunc_eq he, step_eq_eqGt z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have fn125 : actOn M.W (trunc K (2 * R + 1) e) (actOn M.W (linFactorZeroPow τ e) y) ∈ (𝔟.fn125 g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).pullback (linFactorZeroPow g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, mem_pullback_one_iff_actOn_mem_one, actOn_eq_actOn_mul, ← linFactor_mul_eq_linFactor_mul_linFactor], rfl⟩
  rw [mem_pullback_one_iff_actOn_mem_one, mem_one_iff_mem_oneComap, actOn_eq, actOn_trunc_eq he]
  rw [actOn_trunc_eq he] at fn125
  refine mem_oneComap_iff_exists_mem.2 ⟨_, Submodule.smul_mem _ (linFactorZeroPow τ e (j.castLE he) (j.castLE he))⁻¹ fn125, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (actOn_mem hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine oneComap_le_oneComap (antitone_eqGt z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ h6 (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (actOn_sub_smul_mem hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine oneComap_le_oneComap (antitone_eqGt z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem eq358 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SatIsSaturatedNamespace M) (c : OppositePair M) : 𝔟.fn275 g' c = 𝔟.fn275 g c := by
  refine FinSystem.eq282 ?_ (by rw [dimOf_eq4 hg, dimOf_eq4 hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have fn103 : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (le224 fn103 (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end ProjLine.NSDimOfEq
end CoreLib
