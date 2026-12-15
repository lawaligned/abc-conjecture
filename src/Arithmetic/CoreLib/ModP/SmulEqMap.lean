module

public import Arithmetic.CoreLib.ModP.IsCoprimeAndZeroLe
public import Arithmetic.CoreLib.ModP.SumMemRangeAddOne

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace CoreLib.ModP.NSAux8
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem elimEq_map_eq_elimEq_map (l : OnePoint k) (x y : k[X]) : elimEqGtSubMul (l.map φ) (x.map φ) (y.map φ) = (elimEqGtSubMul l x y).map φ := by
  cases l <;> simp [elimEqGtSubMul]

theorem elimSub_map_eq_elimSub (b : OnePoint k) (D : ℕ) (q : k[X]) : elimSubNatDegree (b.map φ) D (q.map φ) = elimSubNatDegree b D q := by
  cases b
  · simp [elimSubNatDegree]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem natDegree_eq_gt_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : NatDegreeLeAndNatDegreeLe n N b l D x y) :
    NatDegreeLeAndNatDegreeLe n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v fn94 => ?_⟩
  simpa only [elimEq_map_eq_elimEq_map, elimSub_map_eq_elimSub, Polynomial.map_eq_zero] using h.2.2 v fn94

theorem prodMem_eq_gt_map_eq_prodMem_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    prodMemElim n N (fun v => (b v).map φ) = (prodMemElim n N b).map φ := by
  rw [prodMemElim, prodMemElim, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem mul_eq_gt_mul {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsCoprimeAndIsCoprime (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    mul5 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ defOnePointEq (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := le_sum_mem_and n N id id (Set.injOn_id _)
  have up : mul5 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have field32 := mul_eq_mul_imp_mul_eq_gt (Option.map_injective φ.injective).injOn hG (natDegree_eq_gt_map φ s) (natDegree_eq_gt_map φ s')
      ((by simp [← hd] : _ = (prodMemElim n N id).map φ).trans (prodMem_eq_gt_map_eq_prodMem_map φ n N id).symm) h'
    by_cases elimEqGtInlInr : f' * y.map φ = g' * x.map φ
    · exact (field32.1 elimEqGtInlInr).le
    · exact (field32.2 elimEqGtInlInr).trans (by omega)
  obtain ⟨f₀, g₀, h6, nonneg⟩ := isCoprime_and_zero_le (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ h6.1
  have field32 := mul_eq_mul_imp_mul_eq_gt (Set.injOn_id _) hG s s' hd h.1
  rw [← defOnePointEq] at field32
  by_cases elimEqGtInlInr : f * y = g * x
  · exact up.trans (field32.1 elimEqGtInlInr).ge
  · have := field32.2 elimEqGtInlInr
    omega

theorem mul_eq_gt_symm (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    mul5 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = mul5 a N b l f g := by
  rw [mul5, mul5, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem smul_eq_map [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem eq_gt_eq_gt10 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsCoprimeAndIsCoprime (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      mul5 (fun v => 2 * n v) N b (fun v => v.map φ) F G = defOnePointEq (fun v => 2 * n v) N f g ∧
      (∀ s, elimDivCoeff F G (b s) = (elimDivCoeff f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        mul5 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ defOnePointEq (fun v => 2 * n v) N f g := by
  obtain ⟨co, field32, val⟩ := isCoprime_sumMem_maxNat_sumMem γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨h6, val'⟩ := mul_eq_gt_map φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [field32, hb]
    exact h6
  · obtain ⟨imp9, back, -⟩ := isCoprime_sumMem_maxNat_sumMem γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact mul_eq_gt_mul φ h imp9

end CoreLib.ModP.NSAux8
