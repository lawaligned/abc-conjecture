module

public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef
import Arithmetic.CoreLib.ModP.ElimDivMulEqElimDiv

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP

section Split
variable {k : Type} [Field k] {ι : Type}
theorem le_sum_mem_and (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ NatDegreeLeAndNatDegreeLe n N b l (∑ v ∈ N, n v - G) x y ∧
      NatDegreeLeAndNatDegreeLe n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = prodMemElim n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := NSAux14.eq299 (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, NSAux14.natDegree_iff_struct_eq.2 ?_, NSAux14.natDegree_iff_struct_eq.2 ?_,
    hd.trans (NSAux14.prodMem_eq_gt_mul_eq_prodMem n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem mul_eq_mul_imp_mul_eq_gt {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : NatDegreeLeAndNatDegreeLe n N b l (∑ v ∈ N, n v - G) x y)
    (h' : NatDegreeLeAndNatDegreeLe n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = prodMemElim n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → mul5 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → mul5 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [NSAux14.natDegree_iff_struct_eq] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have h6 : x * y' - y * x' ≠ 0 := by
    rw [hd, ← NSAux14.prodMem_eq_gt_mul_eq_prodMem]
    exact NSAux14.prodMem_ne_zero _ N b
  rw [NSAux14.mul_eq_sum_mem_sub_mul_sumMem]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := NSAux14.sumMem_eq2 hb h h' (by omega) h6 hfg e
    omega
  · have := NSAux14.sum_mem_le_sumMem hb h e
    omega
private theorem mul_eq_mul_imp {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → defOnePointEq a N f g = 2 * G) ∧ (f * y ≠ g * x → defOnePointEq a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := le_sum_mem_and n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => mul_eq_mul_imp_mul_eq_gt (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← NSAux14.prodMem_eq_gt_mul_eq_prodMem] at hd
  exact NSAux14.prodMem_ne_zero _ _ _ hd.symm
theorem isCoprime_and_zero_le (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsCoprimeAndIsCoprime a N f g ∧ 0 ≤ defOnePointEq a N f g := by
  obtain ⟨G, x, y, -, field32⟩ := mul_eq_mul_imp ha N
  obtain ⟨f, g, hfg, e⟩ := NSAux14.eq80 x y
  have hG := (field32 f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (field32 f' g' h').1 e']
  · have := (field32 f' g' h').2 e'
    omega
theorem mul_eq_mul12 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < defOnePointEq a N f g) (hp' : 0 < defOnePointEq a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, field32⟩ := mul_eq_mul_imp ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < defOnePointEq a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (field32 f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem elimDiv_eq_elimDiv3 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    elimDivCoeff f g = elimDivCoeff f' g' := by
  obtain ⟨c, rfl, rfl⟩ := NSAux14.eq_mul_and_eq h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (NSAux14.elimDiv_mul_eq_elimDiv hu.ne_zero f g).symm
theorem aux331 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |defOnePointEq a N f g - defOnePointEq a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [defOnePointEq, defOnePointEq, mul5, mul5, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => NSAux14.aux242 _ _ _ _ f g)
end Split

end CoreLib.ModP
