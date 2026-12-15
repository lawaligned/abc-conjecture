module

public import Arithmetic.CoreLib.ModP.Mk0PowPowNeZero
public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.ModP.IsCoprimeAndZeroLe

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace CoreLib.ModP.NSAlg
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem mul_eq_zero_mul (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem inv_zero_eq_one : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem invZero_inv_mul_zero (j : Fin 2) :
    ((invZeroDet_fin_two t)⁻¹ * g) 0 j = t * g 0 j ∧ ((invZeroDet_fin_two t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inv_zero_eq_one (invZeroDet_fin_two t)
  rw [mul_eq_zero_mul, mul_eq_zero_mul, h₀, h₁, h₂, h₃]
  simp [invZeroDet_fin_two]
theorem mul_invZero_inv_zero (i : Fin 2) :
    (g * (invZeroDet_fin_two t)⁻¹) i 0 = t * g i 0 ∧ (g * (invZeroDet_fin_two t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inv_zero_eq_one (invZeroDet_fin_two t)
  rw [mul_eq_zero_mul, mul_eq_zero_mul, h₀, h₁, h₂, h₃]
  simp [invZeroDet_fin_two, mul_comm]
end Entries

theorem prodMem_univ_eq_gt : prodMemElim n Finset.univ (fun v => (b v : OnePoint K)) = prodSubPow b n * prodSubPow b n := by
  rw [prodMemElim, prodSubPow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem sub_pow_mul_dvd {D : ℕ} {x y : K[X]} (h : NatDegreeLeAndNatDegreeLe n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((elimZeroSub (l v))⁻¹ 1 0) * x + C ((elimZeroSub (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ elimEqGtSubMul (l v) x y := by
    rcases eq_or_ne (elimEqGtSubMul (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(inv_zero_eq_one _).2.2.1, (inv_zero_eq_one _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [elimEqGtSubMul] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [elimEqGtSubMul, sub_eq_neg_add]

theorem memAlg_onePoint_elimZero_mul (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, NatDegreeLeAndNatDegreeLe n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = fn30 (x j) / fn30 (prodSubPow b n)) (h₁ : ∀ j, g 1 j = fn30 (y j) / fn30 (prodSubPow b n)) (v : Fin k) :
    MemAlgAbbrev (b v : OnePoint K) ((fn274 (elimZeroSub (l v)) * invZeroDet_fin_two (mk0GenPtPow (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := eval_ne_zero_and n hb v
  have hu := pow_ne_zero (n v) (genPt_ne_zero (b v))
  have hq₀ : fn30 q ≠ 0 := ne_zero43 (by rintro rfl; simp at hq)
  have row (i j) : ((fn274 (elimZeroSub (l v)))⁻¹ * g) i j =
      fn30 (C ((elimZeroSub (l v))⁻¹ i 0) * x j + C ((elimZeroSub (l v))⁻¹ i 1) * y j) / (genPt (b v) ^ n v * fn30 q) := by
    rw [← map_inv, mul_eq_zero_mul, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, sub_eq_genPt, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(invZero_inv_mul_zero _ _ j).1, row, mk0GenPtPow, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact div_mem_alg_onePoint _ hq
  · obtain ⟨p, hp⟩ := sub_pow_mul_dvd (h j) v
    rw [(invZero_inv_mul_zero _ _ j).2, row, hp, mk0GenPtPow, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, sub_eq_genPt]
    convert div_mem_alg_onePoint p hq using 1
    field_simp
    ring

theorem pred_eq_gt_elimZero (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : NatDegreeLeAndNatDegreeLe n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : NatDegreeLeAndNatDegreeLe n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = prodMemElim n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, Pred10 b (fun v => elimZeroSub (l v)) n G g ∧ g 0 0 = fn30 x / fn30 (prodSubPow b n) ∧ g 1 0 = fn30 y / fn30 (prodSubPow b n) := by
  have hQ := ne_zero43 (prodSub_ne_zero b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![fn30 x / fn30 (prodSubPow b n), fn30 x' / fn30 (prodSubPow b n); fn30 y / fn30 (prodSubPow b n), fn30 y' / fn30 (prodSubPow b n)], by
      have := congrArg fn30 hd
      rw [prodMem_univ_eq_gt, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, memAlg_onePoint_elimZero_mul (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (invZeroDet_fin_two (mk0PowPow_ne_zero K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact div_mem_alg_onePoint _ (prodSub_eval_ne_zero n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := pow_mul_div_mem (G : ℤ) (p := p) (prodSub_ne_zero b n)
      (by rw [prodSub_natDegree_eq_sum]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := pow_mul_div_mem (-G : ℤ) (p := p) (prodSub_ne_zero b n)
      (by rw [prodSub_natDegree_eq_sum]; omega)
    have hX : ((mk0PowPow_ne_zero K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [mk0PowPow_ne_zero]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (mul_invZero_inv_zero g _ 0).1 ▸ up h.1
    · rw [(mul_invZero_inv_zero g _ 0).2, hX]; exact down h'.1
    · exact (mul_invZero_inv_zero g _ 1).1 ▸ up h.2.1
    · rw [(mul_invZero_inv_zero g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem eq80 {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem eq_eq3 {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : fn30 f * g 1 0 = fn30 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, Eq15 (s : OnePoint K) ((g * (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := eq_invZero_mul_oneZero (g⁻¹ * SpecialLinearGroup.map fn30 κ) <| by
    rw [mul_eq_zero_mul, (inv_zero_eq_one g).2.2.1, (inv_zero_eq_one g).2.2.2]
    change _ * fn30 f + _ * fn30 f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨mem_alg_onePoint s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end CoreLib.ModP.NSAlg
