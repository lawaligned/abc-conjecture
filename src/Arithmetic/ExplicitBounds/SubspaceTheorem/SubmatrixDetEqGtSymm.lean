import Arithmetic.ExplicitBounds.SubspaceTheorem.DetNeZero
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def eqGt9 {R : ℕ} (L : Fin R → Fin n → K) (φ : Fin n → Fin R) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => L (φ i) j

def omitNumberFieldTheorem {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin m) (Fin m) (𝓞 K) :=
  fun i j => ⟨M i j, h i j⟩

omit [NumberField K] in
theorem algebraMap_mapMatrix_omitNumber_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    (algebraMap (𝓞 K) K).mapMatrix (omitNumberFieldTheorem M h) = M := by
  ext i j
  rfl

omit [NumberField K] in
theorem isIntegral_submatrixDet (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, IsIntegral ℤ (M i j)) (I J : Fin (n.choose s)) :
    IsIntegral ℤ (submatrixDetDef s M I J) :=
  isIntegral_det _ fun _ _ => h _ _

open Classical in
def submatrixDetEqGtSymm {R : ℕ} (L : Fin R → Fin n → K) (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) :
    Fin (R ^ n) → Matrix (Fin (n.choose s)) (Fin (n.choose s)) (𝓞 K) :=
  fun f =>
  if (submatrixDetDef s (eqGt9 L (finFunctionFinEquiv.symm f))).det ≠ 0 then
    omitNumberFieldTheorem (submatrixDetDef s (eqGt9 L (finFunctionFinEquiv.symm f)))
      (isIntegral_submatrixDet s _ fun _ _ => hL _ _)
  else 1

theorem submatrixDet_det_ne_zero2 {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (f : Fin (R ^ n)) :
    (submatrixDetEqGtSymm L hL s f).det ≠ 0 := by
  unfold submatrixDetEqGtSymm
  split_ifs with hd
  · intro h0
    apply hd
    have h1 := congrArg (algebraMap (𝓞 K) K) h0
    rw [RingHom.map_det, algebraMap_mapMatrix_omitNumber_eq, map_zero] at h1
    exact h1
  · simp

omit [NumberField K] in
theorem sumFin_submatrixDet_finFunctionFinEquiv_eq (hCB : CommRingMatrixFin) {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (φ : Fin n → Fin R)
    (hφ : (eqGt9 L φ).det ≠ 0) (i : Fin (n.choose s)) (z : Fin (n.choose s) → K) :
    sumFinMul (submatrixDetEqGtSymm L hL s) (finFunctionFinEquiv φ) i z =
      (submatrixDetDef s (eqGt9 L φ) *ᵥ z) i := by
  have hd : (submatrixDetDef s (eqGt9 L φ)).det ≠ 0 := submatrixDet_det_ne_zero hCB s _ hφ
  have hf : (submatrixDetDef s (eqGt9 L (finFunctionFinEquiv.symm (finFunctionFinEquiv
      φ)))).det ≠ 0 := by
    rw [Equiv.symm_apply_apply]
    exact hd
  have h : sumFinMul (submatrixDetEqGtSymm L hL s) (finFunctionFinEquiv φ) i z =
      (submatrixDetDef s (eqGt9 L (finFunctionFinEquiv.symm (finFunctionFinEquiv φ))) *ᵥ z) i := by
    unfold sumFinMul submatrixDetEqGtSymm
    rw [ite_eq_left hf]
    rfl
  rw [h, Equiv.symm_apply_apply]

theorem maxOne_submatrixDet_eq_gt {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : IsIntegralAndLe L h₁) (hh₁ : 0 ≤ h₁) (s : ℕ) :
    maxOneISup (submatrixDetEqGtSymm L (fun r j => (hL r j).1) s) ≤ s.factorial * Real.exp (s * h₁) := by
  have h8 : (1 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by
    have h1 : (1 : ℝ) ≤ s.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero s)
    have h2 : 1 ≤ Real.exp (s * h₁) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have h0 : (0 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by linarith
  have hz : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have ho : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  refine max_le h8 (Real.iSup_le (fun f => Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) h0)
      h0) h0)
  unfold submatrixDetEqGtSymm
  split_ifs with hd
  · show house (submatrixDetDef s (eqGt9 L (finFunctionFinEquiv.symm f)) i j) ≤ _
    calc house (submatrixDetDef s (eqGt9 L (finFunctionFinEquiv.symm f)) i j)
        ≤ s.factorial * Real.exp h₁ ^ s := det_le_factorial_mul2 _ _ fun _ _ => (hL _ _).2
      _ = s.factorial * Real.exp (s * h₁) := by rw [Real.exp_nat_mul]
  · rw [Matrix.one_apply]
    split_ifs
    · simpa [ho] using h8
    · simpa [hz] using h0

omit [NumberField K] in
theorem castLE_eq_castLE {x g : Fin n → Fin n → K}
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i)
    (k : ℕ) (hk : k ≤ n) : fn44 (castLEAbbrevEq g k hk) = fn44 (castLEAbbrevEq x k hk) := by
  classical
  choose t ht hgt using hg
  funext I
  unfold fn44 castLEAbbrevEq
  set U : Matrix (Fin k) (Fin k) K :=
    1 + Matrix.of fun i b => t (Fin.castLE hk b) (Fin.castLE hk i)
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [U, ht (Fin.castLE hk i) (Fin.castLE hk i) le_rfl]
    · intro i b h8
      have h9 : Fin.castLE hk b ≤ Fin.castLE hk i := Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.val_castLE]; exact (Fin.lt_def.mp h8).le)
      have h6 : i ≠ b := fun h => by subst h; exact lt_irrefl _ h8
      simp [U, ht _ _ h9, h6]
  have hsum : ∀ (b : Fin k) (r : Fin n), ∑ i : Fin n, t (Fin.castLE hk b) i * x i r =
      ∑ i : Fin k, t (Fin.castLE hk b) (Fin.castLE hk i) * x (Fin.castLE hk i) r := by
    intro b r
    have hsub : ∑ i ∈ Finset.univ.image (Fin.castLE hk), t (Fin.castLE hk b) i * x i r =
        ∑ i, t (Fin.castLE hk b) i * x i r := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hik : ¬ i.val < k := fun hlt =>
        hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [ht _ _ (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castLE]; omega)), zero_mul]
    rw [← hsub, Finset.sum_image fun a _ c _ h => Fin.castLE_injective hk h]
  have h10 : (Matrix.of fun a b => g (Fin.castLE hk b) (fn207 n k I a)) =
      (Matrix.of fun a b => x (Fin.castLE hk b) (fn207 n k I a)) * U := by
    ext a b
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      hgt, Pi.add_apply, Finset.sum_apply]
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h10, Matrix.det_mul, hU, mul_one]

omit [NumberField K] in
theorem linearIndependent2 {x g : Fin n → Fin n → K}
    (hx : LinearIndependent K x)
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i) :
    LinearIndependent K g := by
  classical
  choose t ht hgt using hg
  set V : Matrix (Fin n) (Fin n) K := 1 + Matrix.of fun j i => t j i
  have hV : V.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [V, ht i i le_rfl]
    · intro j i hji
      have hlt : j < i := hji
      have h6 : j ≠ i := ne_of_lt hlt
      simp [V, ht j i (le_of_lt hlt), h6]
  have hX : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  have hG : Matrix.of g = V * Matrix.of x := by
    ext j c
    rw [Matrix.of_apply, hgt, Matrix.mul_apply]
    simp [V, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_apply]
  have h8 : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (by rw [hV]; exact isUnit_one)
  have : IsUnit (Matrix.of g) := by rw [hG]; exact h8.mul hX
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr this

end ExplicitBounds2.SubspaceTheorem2
