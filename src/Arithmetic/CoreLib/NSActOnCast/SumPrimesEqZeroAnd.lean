module

public import Arithmetic.CoreLib.GlobalSystem.AbsNilFintype

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSActOnCast
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section SysAction
variable {R : Type} [CommRing R]

theorem actOn_eq_sum_smul {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    actOn W t x k = ∑ i, t k i • x i := rfl

theorem actOn_mul_eq_actOn2 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : actOn W (s * t) x = actOn W s (actOn W t x) := by
  funext m
  simp only [actOn_eq_sum_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem actOn_one_matrix_eq2 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    actOn W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [actOn_eq_sum_smul, Matrix.one_apply]

variable {M : LatticeSystem.{u} R}

theorem mem_map_one_iff_exists_mem_one {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, actOn M.W t x = y := Submodule.mem_map

theorem mem_pullback_one_iff_actOn_mem_one {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.pullback t).1 ↔ actOn M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_one_iff_mem_one_and_mem {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem mem_bot_sub_one_iff_eq_zero {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_oplus_one_iff_eq_gt_inl {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.oplus S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem eq182 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem map_eq_map_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine eq182 fun z => ?_
  simp only [mem_map_one_iff_exists_mem_one, actOn_mul_eq_actOn2]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem map_one_matrix_eq [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine eq182 fun z => ?_
  simp only [mem_map_one_iff_exists_mem_one, actOn_one_matrix_eq2]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem pullback_bot_eq_bot2 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ LatticeSystem.Sub.pullback t ⊥ = ⊥ := by
  refine eq182 fun x => ?_
  rw [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, mem_bot_sub_one_iff_eq_zero]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← actOn_one_matrix_eq2 (R := R) x, ← h, actOn_mul_eq_actOn2, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem eq_bot3 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  eq182 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => mem_bot_sub_one_iff_eq_zero.2 rfl, fun _ => S.1.zero_mem⟩

theorem rel_le_rel_map (N : LatticeSystemRelFintypeSubImp.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toLatticeSystem.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.rel_le_rel6 s (X.map t) (Y.map t)
  rwa [map_eq_map_mul, map_eq_map_mul, h, map_one_matrix_eq, map_one_matrix_eq] at this

theorem zero_le_dimOf {N : FinSystem.{u} R} (S : N.Sub ι) : 0 ≤ FinSystem.dimOf S := ENNReal.toReal_nonneg

theorem dimOf_eq_map_le_dimOf {N : FinSystem.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : FinSystem.dimOf (M := N) (S.map t) ≤ FinSystem.dimOf S := by
  rw [FinSystem.dimOf_eq_dimOf_map t S]
  exact le_add_of_nonneg_right (zero_le_dimOf _)

theorem dimOf_eq_map_eq_dimOf2 {N : FinSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : FinSystem.dimOf (M := N) (S.map t) = FinSystem.dimOf S := by
  rw [FinSystem.dimOf_eq_dimOf_map t S, pullback_bot_eq_bot2 h, FinSystem.dimOf_bot_sub_eq, add_zero]

end SysAction

omit [Fintype ι] [Fintype μ] in
theorem castMat_mul_eq_castMat_mul_castMat (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castMat ℚ (s * t) = castMat ℚ s * castMat ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem castMat_one_matrix_eq_one [DecidableEq ι] : castMat ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mul_castMat_eq_one [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * castMat ℚ g = 1 := by
  have h6 : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, fn94, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact fn94 (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (castMat ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast h6
  refine ⟨(castMat ℚ (g.transpose * g))⁻¹ * castMat ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← castMat_mul_eq_castMat_mul_castMat, Matrix.nonsing_inv_mul _ hunit]

variable {A : GlobalSystem}
open GlobalSystem

theorem aux_eq_aux_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux23 s (aux23 t S) = aux23 (s * t) S := by
  rw [aux23, aux23, aux23, map_eq_map_mul, castMat_mul_eq_castMat_mul_castMat]

theorem dimOf_aux_eq_dimOf {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FinSystem.dimOf (aux23 g S) = FinSystem.dimOf S := by
  classical
  obtain ⟨s, hs⟩ := mul_castMat_eq_one hg
  exact dimOf_eq_map_eq_dimOf2 hs S

theorem sumPrimes_eq_zero [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.sumPrimesOfReal t S = 0 := by
  simp [sumPrimesOfReal, relIncl_eq_zero _ h]

theorem sum_primes_ofReal_log {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem sumPrimes_mul_le_sumPrimes (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.sumPrimesOfReal (s * t) S ≤ A.sumPrimesOfReal s (aux23 t S) + A.sumPrimesOfReal t S := by
  rw [sumPrimesOfReal, sumPrimesOfReal, sumPrimesOfReal, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (relIncl_mul_le_relIncl ℓ s t S) _

theorem sumPrimes_eq_zero_and (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = eqOneZero ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.AbsNilFintype κ (aux23 t S) a c X y) :
    A.sumPrimesOfReal t S = 0 ∧ A.AbsNilFintype ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : eqOneZero ℤ e * t = 1 := by
    ext i j
    simp [ht, eqOneZero, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : eqOneZero ℚ e = castMat ℚ (eqOneZero ℤ e) := by
    ext i j
    simp [eqOneZero]
  have hS : aux21 e (aux23 t S) = S := by
    rw [aux21, hcast, ← aux23, aux_eq_aux_mul2, hinv, aux23, castMat_one_matrix_eq_one, map_one_matrix_eq]
  refine ⟨sumPrimes_eq_zero hinv S, ?_⟩
  have := h.aux21 e
  rwa [hS] at this

end NSActOnCast
end CoreLib
