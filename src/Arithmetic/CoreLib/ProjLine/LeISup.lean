module

public import Arithmetic.CoreLib.ProjLine.DegNatDegreeLe
public import Arithmetic.CoreLib.ProjLine.MulEqAddEqSucc

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSAbsOneZero
open LatticeSystem.Sub FinSystem NSDegNatDegree
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem pullback_iSup_sub_eq (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    pullback t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).pullback t : M.Sub ι) := by
  refine ValLattice.iSup_eq_iSup4 (L := M.Sub κ) (L' := M.Sub ι) (f := pullback t) (fun _ _ => aux293 t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, eq_dimOf, eq_dimOf, eq_dimOf, eq_dimOf, ← rel_toReal_eq_dimOf hxy,
    ← rel_toReal_eq_dimOf (aux293 t hxy)]
  exact ENNReal.toReal_mono (rel_ne6 _ _) (M.rel_pullback_le_rel t x y)

theorem dimOf_iSup_sub_le {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, dimOf (A j) ≤ c) :
    dimOf (⨆ j, A j : M.Sub ι) ≤ c :=
  (ValLattice.isLUB_range_eq_gt_iSup (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive AbsOneZero : K[X] → ℕ → Prop
  | one : AbsOneZero 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : AbsOneZero q m → AbsOneZero ((C α * X + C β) * q) (m + 1)

theorem AbsOneZero.natDegree_le2 {q : K[X]} {m : ℕ} (h : AbsOneZero q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (natDegree_le_one _ _) ih).trans_eq (add_comm _ _))

theorem AbsOneZero.mul {q q' : K[X]} {m m' : ℕ} (h : AbsOneZero q m) (h' : AbsOneZero q' m') : AbsOneZero (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem absOne_prod_one_mul {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    AbsOneZero (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using AbsOneZero.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem AbsOneZero.eq85 {q : K[X]} {m : ℕ} (h : AbsOneZero q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section NSEq11
variable {a : fn2 M}

abbrev divAbsOneOne (K : Type) [Field K] := {x : K[X] × ℕ // AbsOneZero x.1 x.2}

instance : Nonempty (divAbsOneOne K) := ⟨⟨(1, 0), .one⟩⟩

def fn279 (a : fn2 M) (e : ℕ) (x : divAbsOneOne K) : M.Sub (Fin e) := (a (e + x.1.2)).pullback (mulMatrix x.1.1 e (e + x.1.2))

theorem iSup_eq_iSup5 (a : fn2 M) (e : ℕ) : a.iSupFinImp e = ⨆ x, fn279 a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (fn279 a e) ⟨(_, m), absOne_prod_one_mul l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.eq85
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [fn279, hx]))

theorem pullback_mulMatrix_le_iSup {q : K[X]} {m e e' : ℕ} (h : AbsOneZero q m) (he : e' = e + m) :
    (a e').pullback (mulMatrix q e e') ≤ a.iSupFinImp e := by
  subst he
  exact iSup_eq_iSup5 a e ▸ le_iSup (fn279 a e) ⟨(q, m), h⟩

theorem le_iSup3 (a : fn2 M) (e : ℕ) : a e ≤ a.iSupFinImp e := by
  simpa [mulMatrix_one_eq_one] using pullback_mulMatrix_le_iSup (a := a) (e := e) (e' := e) AbsOneZero.one rfl

theorem pullback_mulMatrix_le_pullback (h : a.MapEqAddLe) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').pullback (mulMatrix q e e') ≤ (a e'').pullback (mulMatrix (q' * q) e e'') := by
  rw [← mulMatrix_mul_mulMatrix_eq q' hq, ← pullback_eq_pullback_mul]
  exact aux293 _ (map_le_iff_le_pullback.1 (map_mulMatrix_le h fun j hj => by omega))

theorem directed_le2 (h : a.MapEqAddLe) (e : ℕ) : Directed (· ≤ ·) (fn279 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.natDegree_le2
  have d' := hq'.natDegree_le2
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, pullback_mulMatrix_le_pullback h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [fn279, mul_comm q' q] at *
    exact pullback_mulMatrix_le_pullback h (by omega) (by omega)

theorem isSaturated (h : a.MapEqAddLe) : a.iSupFinImp.IsSaturated := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := natDegree_le_one α β
    omega
  have lin : AbsOneZero (C α * X + C β) 1 := by simpa using AbsOneZero.one.cons h₀
  rw [iSup_eq_iSup5 a (e + 1), pullback_iSup_sub_eq _ (directed_le2 h _)]
  simp only [fn279, pullback_eq_pullback_mul, eqAdd_eq_mulMatrix_mul, mulMatrix_mul_mulMatrix_eq _ hl]
  refine le_antisymm (iSup_le fun x => pullback_mulMatrix_le_iSup (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [iSup_eq_iSup5]
  refine iSup_mono fun x => ?_
  have d := x.2.natDegree_le2
  have := natDegree_le_one α β
  rw [mul_comm x.1.1]
  exact pullback_mulMatrix_le_pullback h (by omega) (by omega)

end NSEq11

theorem boxProd_eq_gt_eq_gt {J : Type} [Fintype J] (S : M.Sub Unit) : (boxProd fun _ : J => S) = S.pow J :=
  eq213 fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans mem_one_iff_eq_gt_mem.symm

theorem isSaturated_eq_gt_boxProd_fin_eq_gt (S : M.Sub Unit) : fn2.IsSaturated fun e => boxProd fun _ : Fin e => S := fun α β e h₀ => by
  simp only [boxProd_eq_gt_eq_gt]
  refine le_antisymm ?_ (map_le_iff_le_pullback.1 (pow_map_le_pow _ S))
  obtain ⟨s, hs⟩ := mul_eqAdd_eq_one2
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc pullback (eqAddOne α β e) (S.pow _) ≤ pullback (eqAddOne α β e) (pullback s (S.pow _)) :=
        aux293 _ (map_le_iff_le_pullback.1 (pow_map_le_pow s S))
    _ = S.pow _ := by rw [pullback_eq_pullback_mul, hs, LatticeSystem.Sub.pullback_one_matrix_eq]

theorem linFactor_add_one_mul (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    linFactorZeroPow g (e + 1) * eqAddOne α β e =
      eqAddOne (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * linFactorZeroPow g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * linFactor g 0 + C β * linFactor g 1 := by
    simp only [linFactor, map_add, map_mul]
    ring
  rw [eqAdd_eq_mulMatrix_mul (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (mulMatrix_mul_eq_gt _ (linFactor_zero_pow_mul g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [mul_eqAdd_eq_succ, linFactorZeroPow, fn86, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem map_linFactor_matrix_fin (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (linFactorZeroPow (γ : Matrix (Fin 2) (Fin 2) K) e) = A.pullback (linFactorZeroPow (γ⁻¹ : GL (Fin 2) K) e) :=
  map_eq_pullback (by rw [← linFactor_mul_eq_linFactor_mul_linFactor, Units.inv_mul, linFactor_one_matrix_fin_eq_one])
    (by rw [← linFactor_mul_eq_linFactor_mul_linFactor, Units.mul_inv, linFactor_one_matrix_fin_eq_one]) A

theorem isSaturated_eq_gt_pullback (γ : GL (Fin 2) K) {a : fn2 M} (h : a.IsSaturated) :
    fn2.IsSaturated fun e => (a e).pullback (linFactorZeroPow (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [pullback_eq_pullback_mul, linFactor_add_one_mul, ← pullback_eq_pullback_mul, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem isSaturated_eq_gt_map (γ : GL (Fin 2) K) {a : fn2 M} (h : a.IsSaturated) :
    fn2.IsSaturated fun e => (a e).map (linFactorZeroPow (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [map_linFactor_matrix_fin] using isSaturated_eq_gt_pullback γ⁻¹ h

end NSAbsOneZero
end ProjLine
end CoreLib
