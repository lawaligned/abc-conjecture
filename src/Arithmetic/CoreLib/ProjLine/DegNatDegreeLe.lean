module

public import Arithmetic.CoreLib.ProjLine.IInfPullbackSelMat

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSDegNatDegree
open LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type}

def fn86 (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mulMatrix_mul_eq_gt (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    mulMatrix p n n' * fn86 f n = fn86 (fun j => p * f j) n' := by
  ext i j
  simp only [Matrix.mul_apply, mulMatrix, fn86]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem mul_pow_natDegree_le (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem mulMatrix_mul_mulMatrix_eq (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    mulMatrix p' e' e'' * mulMatrix p e e' = mulMatrix (p' * p) e e'' := by
  refine (mulMatrix_mul_eq_gt p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := mul_pow_natDegree_le p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem eq_one9 (q e : ℕ) : trunc K q e = mulMatrix 1 e q := by
  ext i j
  simp [trunc, mulMatrix, coeff_X_pow]

theorem mulMatrix_one_eq_one (e : ℕ) : mulMatrix (1 : K[X]) e e = 1 := by
  ext i j
  simp [mulMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_eq {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * fn86 f n = fn86 f q := by
  simp only [eq_one9, mulMatrix_mul_eq_gt 1 hf, one_mul]

theorem trunc_mul_mulMatrix_eq {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * mulMatrix p e e' = mulMatrix p e q := by
  rw [eq_one9, mulMatrix_mul_mulMatrix_eq 1 hp, one_mul]

theorem mulMatrix_mul_pow_mul (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    mulMatrix (r * X ^ i) q n * trunc K q e = mulMatrix (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), mulMatrix, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem trunc_mul_trunc_eq {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← eq_one9] using mulMatrix_mul_pow_mul (1 : K[X]) (i := 0) h e

theorem pullback_trunc_add_bot (i q : ℕ) :
    pullback (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (mulMatrix (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, mem_top_sub_one _, funext fun r => ?_⟩
    simp only [actOn_eq_sum_smul, mulMatrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx)) ⟨r, hr⟩
      rw [actOn_eq_sum_smul, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← map_le_iff_le_pullback, LatticeSystem.Sub.map_eq_map_mul, trunc_mul_mulMatrix_eq (by simp [add_comm])]
    have : mulMatrix (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [mulMatrix, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, map_zero_matrix_eq]

theorem pullback_mulMatrix_pow_add (i q : ℕ) : pullback (mulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  pullback_eq_tov747052_mulMatrix (pow_ne_zero i X_ne_zero) q i (by simp)

theorem natDegree_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem linFactor_zero_pow_mul (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (linFactor g 0 ^ (j : ℕ) * linFactor g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (linFactor g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (natDegree_le_one (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem trunc_mul_linFactor_eq_mul_trunc (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * linFactorZeroPow g e =
    fn86 (fun j : Fin e => linFactor g 0 ^ (j : ℕ) * linFactor g 1 ^ (e - 1 - j)) n :=
  trunc_mul_eq (linFactor_zero_pow_mul g) n

variable {a : fn2 M}

theorem mapEq2 (h : a.IsSaturated) : a.MapEqAddLe := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : eqAddOne (0 : K) 0 e = 0 := by
      ext i j
      simp [eqAddOne]
    rw [this, map_zero_matrix_eq]
    exact bot_le
  · exact map_le_iff_le_pullback.2 (h α β e h₀).ge

theorem map_mulMatrix_pow_add (h : a.MapEqAddLe) (e d : ℕ) : ∀ k ≤ d, (a e).map (mulMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show mulMatrix (1 : K[X]) e (e + 0) = 1 from mulMatrix_one_eq_one e, LatticeSystem.Sub.map_one_matrix_eq]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (mulMatrix ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← mulMatrix_mul_mulMatrix_eq _ (e' := e + d) (by simp; omega), ← LatticeSystem.Sub.map_eq_map_mul, ← eqAdd_eq_mulMatrix_mul]
      exact (map_le_map2 _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem map_mulMatrix_le (h : a.MapEqAddLe) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (mulMatrix p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (mulMatrix p 0 e') 0, map_zero_matrix_eq]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : mulMatrix p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • mulMatrix (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [mulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, mulMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact map_sum_mem_le _ _ fun k hk => (map_smul_le_map _ _ _).trans
    (map_mulMatrix_pow_add h e d k (by have := Finset.mem_range.1 hk; omega))

structure DegNatDegreeLe (a : fn2 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').pullback (mulMatrix p e e') = a e

theorem DegNatDegreeLe.one_one : DegNatDegreeLe a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), mulMatrix_one_eq_one, LatticeSystem.Sub.pullback_one_matrix_eq]⟩

theorem DegNatDegreeLe.mulSum (h : a.IsSaturated) {α β : K} (h₀ : (α, β) ≠ 0) : DegNatDegreeLe a (C α * X + C β) 1 :=
  ⟨natDegree_le_one α β, by rintro e _ rfl; rw [← eqAdd_eq_mulMatrix_mul]; exact h α β e h₀⟩

theorem DegNatDegreeLe.mul {p p' : K[X]} {d d' : ℕ} (h : DegNatDegreeLe a p d) (h' : DegNatDegreeLe a p' d') : DegNatDegreeLe a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← mulMatrix_mul_mulMatrix_eq p (e' := e + d') (by have := h'.deg; omega), ← pullback_eq_pullback_mul,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem DegNatDegreeLe.pow {p : K[X]} (h : DegNatDegreeLe a p 1) (n : ℕ) : DegNatDegreeLe a (p ^ n) n := by
  induction n with
  | zero => simpa using DegNatDegreeLe.one_one
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem DegNatDegreeLe.aux5 {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, DegNatDegreeLe a (p j) (d j)) :
    DegNatDegreeLe a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegNatDegreeLe.one_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem DegNatDegreeLe.pow6 (h : a.IsSaturated) (n : ℕ) : DegNatDegreeLe a (X ^ n) n := by
  simpa using (DegNatDegreeLe.mulSum h (α := 1) (β := 0) (by simp)).pow n

end NSDegNatDegree
end ProjLine
end CoreLib
