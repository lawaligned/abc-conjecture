module
public import Arithmetic.CoreLib.JetTheory.LinFormDefOneDef

@[expose] public section
open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSBigSumUniv
open ModP
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : fn85 p m} {d : ℕ} {a : VecPow p m}

theorem eq_zero_of_mem_low : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem eq_sum_fin_smul_basisVec (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • basisVec l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [eq_zero_of_mem_low.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem linForm_eq_gt_sum (h : g.1.symm a ∈ low p m d) :
    linFormDefOneDef ι a = fun ω => ∑ l : Fin d, g.1.symm a l * linFormDefOneDef ι (ModP.absEqGt g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → VecPow p m), linFormDefOneDef ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, linFormDefOneDef ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [linForm]
    | insert l s hl ih => simp only [Finset.sum_insert hl, linForm_add_eq_linForm_add_linForm, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • ModP.absEqGt g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, eq_sum_fin_smul_basisVec h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [linForm_smul_eq_gt]

theorem one_mem_low (hg : carrierEqAbsAtTopSingle.Within g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [eq_sum_fin_smul_basisVec h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem low_eq_one_fin_eq_gt_add (hg : carrierEqAbsAtTopSingle.Within g d) (hg' : carrierEqAbsAtTopSingle.Within g⁻¹ d) : low p m d = fn264 g fun _ : Fin d => m + 1 := by
  ext a
  rw [one_symm_eq_zero fun _ => le_rfl, ← eq_zero_of_mem_low]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨one_mem_low hg', fun h => g.1.apply_symm_apply a ▸ one_mem_low hg h⟩

theorem factorsThru_coordsOn_rangeImage_pow (hg : carrierEqAbsAtTopSingle.Within g d) (hg' : carrierEqAbsAtTopSingle.Within g⁻¹ d) :
    FactorsThru (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => linFormDefOneDef ι (ModP.absEqGt g l) ω) ∧
    FactorsThru (fun ω (l : Fin d) => linFormDefOneDef ι (ModP.absEqGt g l) ω) (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (basisVec l : VecPow p m) ∈ low p m d := fun l =>
    eq_zero_of_mem_low.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (oneEq_rangeImage_fin_eq ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← linForm_single_one_eq, show linForm _ ι (Finsupp.single (l : ℕ) 1) = _ from linForm_eq_gt_sum (one_mem_low hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact dependsOn_linForm_rangeImage_set ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem le_add_one_and {N : Struct50 p m} (h : N.FG) :
    ∃ (g : fn85 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = fn264 g j :=
  let ⟨d, hd⟩ := iff_exists_le_low.1 h
  let ⟨g, j, _, _, hj, e⟩ := of_exists8 hd
  ⟨g, d, j, hj, e⟩

end CoreLib.JetTheory.NSBigSumUniv
