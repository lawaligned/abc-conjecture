module

public import Arithmetic.CoreLib.ProjLine.SumFinPrOf

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SatIsSaturatedNamespace M}

theorem mem_oneComap_iff_exists_mem {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.fn237 g z R j).oneComapEqGt ↔ ∃ x ∈ (𝔟.fn125 g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (eqGt4 z (R - i + if i < j then 1 else 0)).oneComapEqGt) ∧
        w - x j ∈ (eqGt4 z (R - j + 1)).oneComapEqGt := by
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      eqGt4 z (R - i + if i < j then 1 else 0) := fun i => step_eq_eqGt z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [SatIsSaturatedNamespace.fn237, step_eq_eqGt z (m := R - j + 1) (by simp), mem_oneComap_iff_exists]
  simp only [e, mem_map_oneComap_iff, actOn_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (mem_boxProd_one_iff_eq_gt_mem _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (mem_boxProd_one_iff_eq_gt_mem _ x).2 hx'⟩, rfl⟩, h⟩

theorem eqGt_sub_add_one (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    eqGt4 z (R - j + 1) ≤ 𝔟.fn237 g z R j := (step_eq_eqGt z (by simp)).ge.trans le_sup_right

theorem le135 (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.fn237 g z R j ≤ eqGt4 z (R - j) := le229 fun w hw => by
  obtain ⟨x, -, hx, h⟩ := mem_oneComap_iff_exists_mem.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (oneComap_le_oneComap (antitone_eqGt z (by omega)) h) (by simpa using hx j)

theorem eq_iSup_fin_mul (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) :
    𝔟.fn275 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.fn237 g c.z c.R j ⊓ eqGt4 c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [step_eq_eqGt c.z' (m := -(c.R - j)) (by simp)]

variable {c : OppositePair M}

theorem mem_oneComap_iff_exists_mem_mul_add {w : M.W} : w ∈ (fn108 𝔟 g c).oneComapEqGt ↔ ∃ x ∈ (𝔟.fn125 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (eqGt4 c.z (c.R - i)).oneComapEqGt) ∧ sumFinPrOf c _ c.R x = w :=
  (mem_lead_oneComap_iff (le_window2 _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, aux384.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, aux384.2 hx'⟩, e⟩⟩

private theorem eqGt_sub_le_swap (j : Fin (2 * c.R + 1)) :
    𝔟.fn237 g c.z c.R j ⊓ eqGt4 c.z' (-(c.R - j)) ≤ (swap c).eq50 Unit (fn108 𝔟 g c) := by
  rw [unit_eq_iSup_eqGt]
  refine le_iSup_of_le (-(c.R - j)) (le229 fun w hw => ?_)
  have hw₀ : w ∈ (eqGt4 c.z (c.R - j)).oneComapEqGt := oneComap_le_oneComap (le135 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := mem_oneComap_iff_exists_mem.1 hw.1
  have ht : sumFinPrOf c _ c.R x ∈ (eqGt4 c.z' (-(c.R - j))).oneComapEqGt := mem_eqGt_sub_oneComap.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact prOf_eq_zero5 hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [prOf_sub_sumFin_eq]
      exact mem_eqGt_oneComap_iff.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : prOf c (c.R - j) (sumFinPrOf c _ c.R x) = w := by
    rw [prOf_sub_sumFin_eq, ← prOf_eq2 hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact mem_eqGt_oneComap_iff.1 h _ (by omega)
  refine mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨mem_oneComap_iff_exists.2 ⟨_, mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨mem_oneComap_iff_exists_mem_mul_add.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact oneComap_le_oneComap (antitone_eqGt _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact sub_prOf_mem_eqGt ht
  · rwa [neg_neg]

private theorem swap_unit_le : (swap c).eq50 Unit (fn108 𝔟 g c) ≤ 𝔟.fn275 g c := by
  rw [unit_eq_iSup_eqGt, eq_iSup_fin_mul]
  refine iSup_le fun m => le229 fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := mem_oneComap_iff_exists.1 hw.1
  have hw₀ : w ∈ (eqGt4 c.z m).oneComapEqGt := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (eqGt4 c.z' (-m)).oneComapEqGt := ht.2
  replace h : w - t ∈ (eqGt4 c.z' (-(m - 1))).oneComapEqGt := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (eqGt4 c.z' (-m)).oneComapEqGt := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (oneComap_le_oneComap (antitone_eqGt _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← prOf_eq2 hw₀ hw₁, hm.elim (prOf_eq_zero6 · w) (prOf_eq_zero5 · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := mem_oneComap_iff_exists_mem_mul_add.1 ht.1
  refine oneComap_le_oneComap (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.fn237 g c.z c.R j ⊓ eqGt4 c.z' (-(c.R - j))) j)
    (mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨mem_oneComap_iff_exists_mem.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := sub_prOf_mem_eqGt_add_one_oneComap (hx' i)
      rwa [← prOf_sub_sumFin_eq, mem_eqGt_sub_oneComap.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : prOf c (c.R - j) (x j) = w := by
      rw [← prOf_sub_sumFin_eq, ← prOf_eq2 hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact mem_eqGt_sub_oneComap.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact sub_prOf_mem_eqGt_add_one_oneComap (hx' j)

theorem eq_swap_unit (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) :
    𝔟.fn275 g c = (swap c).eq50 Unit (fn108 𝔟 g c) :=
  le_antisymm ((eq_iSup_fin_mul 𝔟 g c).trans_le (iSup_le eqGt_sub_le_swap)) swap_unit_le

theorem dimOf_eq4 (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) (c : OppositePair M) : FinSystem.dimOf (𝔟.fn275 g c) = 𝔟.fn262 := by
  rw [eq_swap_unit, OppositePair.dimOf_eq_dimOf5, dimOf_eq2 𝔟 hg]

theorem pred89 (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) :
    RFiltration.Pred37 c.z c.z' (𝔟.fn275 g c) := by
  rw [eq_swap_unit]
  exact pred_swap_iff_pred.1 ((swap c).pred_unit4 _)

theorem sub_sub_add_one_eq (𝔟 : SatIsSaturatedNamespace M) (g : Matrix (Fin 2) (Fin 2) K) (c : OppositePair M) (j : Fin (2 * c.R + 1)) :
    (𝔟.fn275 g c ⊓ eqGt4 c.z (c.R - j)) ⊔ eqGt4 c.z (c.R - j + 1) = 𝔟.fn237 g c.z c.R j := by
  have part : 𝔟.fn275 g c ≤ (𝔟.fn237 g c.z c.R j).oneComapCompLeft (defPrOfLinearMap c (c.R - j)) := by
    rw [eq_iSup_fin_mul]
    refine iSup_le fun i => le229 fun w hw => mem_oneComap_iff_one.2 ?_
    rw [one_eq_one8, ← prOf_eq2 (oneComap_le_oneComap (le135 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [prOf_eq_prOf, prOf_eq2 (oneComap_le_oneComap (le135 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [prOf_eq_zero2 c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (le229 fun w hw => ?_) (eqGt_sub_add_one 𝔟 g c.z c.R j)) (le229 fun w hw => ?_)
  · rw [← sub_add_cancel w (prOf c (c.R - j) w)]
    exact Submodule.add_mem _ (oneComap_le_oneComap (eqGt_sub_add_one 𝔟 g c.z c.R j) (sub_prOf_mem_eqGt_add_one_oneComap hw.2)) (oneComap_le_oneComap part hw.1)
  · have h := sub_prOf_mem_eqGt_add_one_oneComap (oneComap_le_oneComap (le135 𝔟 g c.z j) hw)
    refine mem_oneComap_iff_exists.2 ⟨_, mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨?_, prOf_mem_eqGt_oneComap c _ w⟩, h⟩
    rw [eq_iSup_fin_mul]
    refine oneComap_le_oneComap (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.fn237 g c.z c.R j ⊓ eqGt4 c.z' (-(c.R - j))) j)
      (mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨?_, prOf_mem_eqGt_sub c _ w⟩)
    rw [← sub_sub_cancel w (prOf c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (oneComap_le_oneComap (eqGt_sub_add_one 𝔟 g c.z c.R j) h)

end ProjLine.NSDimOfEq
end CoreLib
