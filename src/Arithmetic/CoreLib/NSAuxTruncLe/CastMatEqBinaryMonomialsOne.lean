module

public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
public import Arithmetic.CoreLib.NSAuxTruncLe.MapLeMapPowerOf

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace CoreLib.NSAuxTruncLe
open LatticeSystem LatticeSystem.Sub Closed2 ProjLine GlobalSystem

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := binaryMonomials (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := mulMatrix X n n

theorem eq199 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [binaryMonomials]
theorem mulMatrix_eq_add_one {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    mulMatrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [mulMatrix, ← pow_succ', coeff_X_pow]
theorem castMat_eq_binaryMonomials_one (u : ℤ) (e : ℕ) : castMat ℚ (ev u e) = binaryMonomials ((u : ℚ), 1) e := by
  ext k i
  simp [binaryMonomials]
theorem castMat_shift_eq_mulMatrix (n : ℕ) : castMat ℚ (shift n) = mulMatrix X n n := by
  ext r i
  simp [mulMatrix_eq_add_one]
theorem castMat_trunc_eq_trunc (n e : ℕ) : castMat ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem dvd_sub_zero (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [eq199, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem sub_dvd_sum (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem pow_dvd_sub_mul (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, eq199, trunc] using sub_dvd_sum u n i
theorem pow_dvd_mul_smul (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := sub_dvd_sum u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, eq199, mulMatrix_eq_add_one, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem inf_eq_gt_pullback_eqOne_unit_eq {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).pullback (eqOneZeroTheoremCommRing R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : actOn M.W c x = ∑ j, actOn M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [actOn_eq_sum_smul]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, mem_pullback_eqOne_one.1 (mem_inf_one_iff.1 hx j hj), rfl⟩

theorem boxProd_fin_eq_gt_add_one_map {K : Type} [Field K] {M : FinSystem.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (boxProd fun j : Fin n => U (j + (i + 1))).map (mulMatrix X n n) ≤ boxProd fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => ?_
  have e : (fun _ : Unit => actOn M.W (mulMatrix (X : K[X]) n n) x r) =
      ∑ j, mulMatrix (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [actOn_eq_sum_smul]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mulMatrix_eq_add_one]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : GlobalSystem} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padicValInt_pow_eq_mul (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem rel_map2 (Γ : A.M.Sub (Fin e)) (hlg : FinSystem.dimOf (aux23 (ev u e) Γ) = FinSystem.dimOf (aux23 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.inclOf ℓ (aux23 (ev u e) Γ)) ((A.inclOf ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.powerOf (n * padicValInt ℓ u) (A.inclOf ℓ (aux23 (ev u e) Γ))) ≤ n * A.relInclOfMap ℓ (ev 0 e) Γ := by
  have hΓ := (A.fintypeSubMemAnd ℓ Γ).1
  refine (rel_powerOf_mul_le (A.fintypeSubMemAnd ℓ _).1.1 ((A.pl ℓ).T.fintypeMatrixMemMapMem _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_powerOf_eq_rel (A.fintypeSubMemAnd ℓ _).1 (A.fintypeSubMemAnd ℓ (aux23 (ev 0 e) Γ)).1
    (by rw [(A.fintypeSubMemAnd ℓ _).2, (A.fintypeSubMemAnd ℓ _).2, hlg]) (A.field76 ℓ _ Γ) (A.field76 ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_map_powerOf (A.fintypeDecidable49 ℓ) hu (dvd_sub_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_map_powerOf (A.fintypeDecidable49 ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_sub_zero u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.rel_le_rel3 _ le_sup_left

theorem inclOf_map_le_inclOf {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (tendstoAtTop : aux23 (trunc ℤ n e) Γ ≤ H) :
    (A.inclOf ℓ Γ).map (ev u e) ≤ (A.inclOf ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.powerOf (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padicValInt_pow_eq_mul]
  refine (map_le_map_powerOf (A.fintypeDecidable49 ℓ) (pow_ne_zero n hu) (pow_dvd_sub_mul u n) (A.fintypeSubMemAnd ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.map_eq_map_mul]
  exact map_le_map2 _ ((A.field76 ℓ _ Γ).trans ((A.inclOf ℓ).mono tendstoAtTop))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h6 : ∀ i : ℕ, (A.pl ℓ).T.powerOf (i * padicValInt ℓ u) (A.inclOf ℓ (U i)) ≤ 𝔫)
include mono top h6

theorem rel_inclOf_map_add {H : A.M.Sub (Fin n)} (hN : aux23 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.inclOf ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FinSystem.dimOf (M := A.M) (H ⊓ boxProd fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FinSystem.dimOf H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ boxProd fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, boxProd_eq_gt_top, inf_top_eq]
  have low : (A.pl ℓ).T.powerOf (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicValInt_pow_eq_mul, ← inclOf_top_eq, ← top]
    exact h6 n
  have h := rel_add_ofReal_mul (H := fun i => A.inclOf ℓ (F i)) (Z := 𝔫.pullback (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.fintypeSubMemAnd ℓ _).1)
    (fun i => (A.inclOf ℓ).mono (inf_le_inf_left H (boxProd_le_boxProd fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.fintypeSubMemAnd ℓ _).2, (A.fintypeSubMemAnd ℓ _).2, last, ← LatticeSystemRelFintypeSubImp.rel_map_eq_rel_pullback] at h
  ·
    refine ((A.inclOf ℓ).mono inf_le_right).trans (map_le_iff_le_pullback.1 ?_)
    rw [inclOf_boxProd_eq_inf]
    refine inf_eq_gt_pullback_eqOne_unit_eq _ _ fun j => ?_
    rw [eq199, A.fn87 ℓ _ (A.fintypeSubMemAnd ℓ _).1.1 _ (pow_ne_zero _ hu), padicValInt_pow_eq_mul]
    exact h6 j
  ·
    have pure := (A.fintypeSubMemAnd ℓ (F (i + 1))).1
    rw [← A.fn87 ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le_map _ _ _).trans (sup_le_sup ((A.field76 ℓ _ _).trans ((A.inclOf ℓ).mono ?_)) (map_le_iff_le_pullback.1 ?_))
    · refine (map_le_map _ _ _).trans (inf_le_inf hN ?_)
      rw [castMat_shift_eq_mulMatrix]
      exact boxProd_fin_eq_gt_add_one_map U n i
    · rw [Sub.map_eq_map_mul]
      refine (map_le_map_powerOf (A.fintypeDecidable49 ℓ) (pow_ne_zero n hu) (pow_dvd_mul_smul u) pure.2.1).trans ?_
      rwa [map_zero_matrix_eq, bot_sup_eq]

theorem rel_inclOf_aux_add {Γ : A.M.Sub (Fin e)} (hlg : FinSystem.dimOf (aux23 (ev u e) Γ) = FinSystem.dimOf (aux23 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (tendstoAtTop : aux23 (trunc ℤ n e) Γ ≤ H) (hN : aux23 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.inclOf ℓ (aux23 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FinSystem.dimOf (M := A.M) (H ⊓ boxProd fun j : Fin n => U j)) ≤
      n * A.relInclOfMap ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FinSystem.dimOf H) := by
  have low : (A.pl ℓ).T.powerOf (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← inclOf_top_eq, ← top]
    exact h6 n
  have pure := (A.fintypeSubMemAnd ℓ (aux23 (ev u e) Γ)).1
  have mid : (A.inclOf ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.powerOf (n * padicValInt ℓ u) (A.inclOf ℓ (aux23 (ev u e) Γ)) ≤
      (A.pl ℓ).T.powerOf (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.inclOf ℓ H).map (ev u n) :=
    sup_le ((inclOf_map_le_inclOf ℓ hu tendstoAtTop).trans_eq (sup_comm _ _))
      (((powerOf_le_powerOf_iff _ pure.1 mem54).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.rel_le_rel7 mid 𝔫
  rw [LatticeSystemRelFintypeSubImp.rel_eq_rel6 _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.rel_le_rel_add_rel _ _ 𝔫).trans (add_le_add (rel_map2 ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (rel_inclOf_map_add ℓ hu mono top h6 hN)

end CoreLib.NSAuxTruncLe
