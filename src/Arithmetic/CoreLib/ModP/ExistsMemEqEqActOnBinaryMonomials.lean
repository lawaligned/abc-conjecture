module

public import Arithmetic.CoreLib.ModP.SmulMemSpanAbs
public import Arithmetic.CoreLib.ProjLine.ConstBddAboveAndConst
public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace CoreLib.ModP.NSAlg
open ProjLine
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def eqEq (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (fn30 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem eqEq_eq (e : ℕ) (x : Fin e → W) : eqEq K e x = ∑ i : Fin e, fn30 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [eqEq, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem eqEq_actOn_eq_sum {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    eqEq K e (actOn W t x) = ∑ j, fn30 (f j) ⊗ₜ x j := by
  simp only [eqEq_eq, actOn_eq_sum_smul, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem eqEq_actOn_mulMatrix_eq {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    eqEq K e' (actOn W (mulMatrix q e e') x) = fn30 q • eqEq K e x := by
  rw [eqEq_actOn_eq_sum (fun i : Fin e => q * X ^ (i : ℕ)) (mulMatrix q e e') (fun _ _ => rfl) x
    fun j => .inl (ExistsFinFintypeEq.mul_degree_lt le_rfl (ExistsFinFintypeEq.pow_degree_lt j.2) h), eqEq_eq, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem eqEq_actOn_linFactor_ptMatrix (c : K) (e : ℕ) (u : Fin e → W) :
    eqEq K e (actOn W (linFactorZeroPow (ptMatrix (c : OnePoint K)) e) u) = ∑ j : Fin e, fn30 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine eqEq_actOn_eq_sum _ _ (fun r j => ?_) u fun j => .inl (ExistsFinFintypeEq.degree_lt (by simp [natDegree_pow]))
  simp [linFactorZeroPow, linFactor, ptMatrix, sub_eq_add_neg]

theorem existsMem_eqEq_actOn_binaryMonomials (c : K) (e : ℕ) (x : Fin e → W) : ExistsMemSpanAbs c (eqEq K e x) (actOn W (binaryMonomials (c, 1) e) x ()) := by
  rw [eqEq_eq, actOn_eq_sum_smul]
  exact existsMem_sum_mem_sum _ fun i _ => by simpa [binaryMonomials] using existsMem_tensor_eval_smul c (X ^ (i : ℕ)) (x i)

theorem eqEq_eq_eqEq_of_exists_fin {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (fn30 q)⁻¹) • eqEq K e' y ∈ spanAbsExists OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, eqEq K e x = eqEq K e' y := by
  refine ⟨actOn W (mulMatrix (1 : K[X]) e' e) y, ?_⟩
  rw [eqEq_actOn_eq_sum (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (mulMatrix 1 e' e) (fun _ _ => by simp [mulMatrix]) y, eqEq_eq]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp ExistsFinFintypeEq.pow_degree_lt fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := aux261 φ h
  rw [map_smul, eqEq_eq, sum_tensor_eq_sum, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (pow_mul_div_mem_alg_infty_onePoint c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : FinSystem.{0} K} {a : fn2 M}

def ExistsMemOne (a : fn2 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = eqEq K e y

theorem ExistsMemOne.existsMem_smul_add_smul (h : a.MapEqAddLe) {w w'} (hw : ExistsMemOne a w) (hw' : ExistsMemOne a w') (q q' : K[X]) :
    ExistsMemOne a (fn30 q • w + fn30 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h6 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (ExistsFinFintypeEq.map_mulMatrix_le2 h he ⟨y, hy, rfl⟩) (ExistsFinFintypeEq.map_mulMatrix_le2 h h6 ⟨y', hy', rfl⟩),
    by rw [map_add, eqEq_actOn_mulMatrix_eq he, eqEq_actOn_mulMatrix_eq h6]⟩

theorem ExistsMemOne.existsMem (h : a.IsSaturated) {c : K} {w} (hw : w ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : ExistsMemOne a (genPt c • w)) : ExistsMemOne a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, genPt c • u = genPt c • u' → u = u' := fun h =>
    smul_right_injective _ (genPt_ne_zero c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, eqEq_eq])⟩
  | succ e =>
    have h₀ : actOn M.W (binaryMonomials (c, 1) (e + 1)) y () = 0 := (he ▸ existsMem_eqEq_actOn_binaryMonomials c _ y).eq301 (existsMem_genPt_smul_zero hw)
    have hk : y ∈ (LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (binaryMonomials (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [pullback_eq_tov747052_binaryMonomials (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, eqAdd_eq_mulMatrix_mul, eqEq_actOn_mulMatrix_eq (Nat.add_le_add_left natDegree_linear_le e), ← sub_eq_genPt]
    simp [sub_eq_add_neg]

theorem ExistsMemOne.aux453 [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : ExistsMemOne a (fn30 q • w)) :
    ExistsMemOne a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.existsMem_smul_add_smul h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, sub_eq_genPt, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.existsMem h (smul_mem_spanAbs (mem_alg_onePoint c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.MapEqAddLe) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ ExistsMemOne a (fn30 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.existsMem_smul_add_smul h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.existsMem_smul_add_smul h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_eq_num r]
    congr 1; ring

theorem eq_eqEq [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = eqEq K e y := by
  have hs : fn2.IsSaturated (M := M) fun _ => ⊤ := fun _ _ _ _ => LatticeSystem.Sub.top_sub_pullback_eq_top _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [eqEq_eq]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.aux453 hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def oneComapEqGt (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_oneComap_iff_eq_gt_mem {A : M.Sub Unit} {x : M.W} : x ∈ oneComapEqGt A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem oneComap_le_oneComap {A B : M.Sub Unit} (h : A ≤ B) : oneComapEqGt A ≤ oneComapEqGt B := Submodule.comap_mono h
theorem le229 {A B : M.Sub Unit} (h : ∀ x ∈ oneComapEqGt A, x ∈ oneComapEqGt B) : A ≤ B := fun x hx => h (x ()) hx

theorem mem28 [IsAlgClosed K] (𝔟 : SatIsSaturatedNamespace M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : ExistsMemSpanAbs s w x) :
    x ∈ oneComapEqGt (𝔟.eq20 (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have fn94 := existsMem_smul_eval_smul q' hx
  obtain ⟨e, y, hy, he⟩ := h.aux453 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact mem_spanAbs_onePoint_top fn94
  have hy' : actOn M.W (binaryMonomials (s, 1) e) y () ∈ oneComapEqGt (𝔟.eq20 (s, 1)) :=
    oneComap_le_oneComap (le_iSup (fun e => (𝔟.b e).map (binaryMonomials (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at fn94
  rw [← fn94.eq301 (existsMem_eqEq_actOn_binaryMonomials s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end CoreLib.ModP.NSAlg
