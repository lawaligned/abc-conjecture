module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
namespace NSActOnCast2
variable {A : GlobalSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem eq182 {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem actOn_eqOne_eq_symm (e : ι ≃ κ) (x : ι → A.M.W) : CoreLib.actOn A.M.W (eqOneZero ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [CoreLib.actOn, eqOneZero, ← Equiv.eq_symm_apply]

theorem actOn_castMat_eqInl_eq_inl (x : ι ⊕ κ → A.M.W) : CoreLib.actOn A.M.W (castMat ℚ (eqInlOne ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [CoreLib.actOn, eqInlOne]

omit [Fintype ι] in
theorem actOn_castMat_eqInr_eq_elim_eq (x : κ → A.M.W) : CoreLib.actOn A.M.W (castMat ℚ (eqInrOne ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [CoreLib.actOn, eqInrOne, Sum.inr.injEq]

theorem mem_bot_sub_one_iff_eq_zero {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_aux_one_iff_inl {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (aux51 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_aux_one_iff_mem {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (aux21 e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [actOn_eqOne_eq_symm]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [actOn_eqOne_eq_symm]; funext k; simp⟩

theorem mem_flat_one_iff_elim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← actOn_castMat_eqInr_eq_elim_eq]
  rfl

theorem mem_aux_one_iff_exists_elim_mem {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (aux50 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [actOn_castMat_eqInl_eq_inl, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [actOn_castMat_eqInl_eq_inl]; rfl⟩

theorem mem_iInf_one_iff_mem_one {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem mem_boxProd_one_iff_eq_gt_mem {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (ProjLine.boxProd U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [ProjLine.boxProd, mem_iInf_one_iff_mem_one]
  refine forall_congr' fun j => ?_
  change CoreLib.actOn A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [CoreLib.actOn]

theorem mem_aux_one_iff_eq_gt_mem {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (aux10 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [aux10, LatticeSystem.Sub.piProd, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem aux_refl_eq : aux21 (Equiv.refl ι) S = S := eq182 fun _ => mem_aux_one_iff_mem

theorem aux_trans_eq_aux (e : ι ≃ κ) (f : κ ≃ μ) : aux21 (e.trans f) S = aux21 f (aux21 e S) :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem]; rfl

theorem aux_symm_eq {e : ι ≃ κ} (h : aux21 e S = T) : aux21 e.symm T = S := by
  rw [← h, ← aux_trans_eq_aux, Equiv.self_trans_symm, aux_refl_eq]

theorem aux_sumCongr_aux_eq_aux {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    aux21 (e.sumCongr f) (aux51 S T) = aux51 (aux21 e S) (aux21 f T) :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; rfl

theorem aux_sumComm_aux_eq_aux : aux21 (Equiv.sumComm ι κ) (aux51 S T) = aux51 T S :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; exact and_comm

theorem aux_sumAssoc_aux_eq_aux : aux21 (Equiv.sumAssoc ι κ μ) (aux51 (aux51 S T) V) = aux51 S (aux51 T V) :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; exact and_assoc

def eqElimInrCompInl (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem aux_eqElim_aux_eq_aux : aux21 (eqElimInrCompInl ι κ μ) (aux51 S (aux51 T V)) = aux51 T (aux51 S V) :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; exact and_left_comm

theorem aux_sumEmpty_aux_eq [IsEmpty κ] : aux21 (Equiv.sumEmpty ι κ) (aux51 S T) = S := by
  refine eq182 fun x => ?_
  rw [mem_aux_one_iff_mem, mem_aux_one_iff_inl, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem eq250 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine eq182 fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem boxProd_elim_eq_aux_boxProd (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    ProjLine.boxProd (Sum.elim U U') = aux51 (ProjLine.boxProd U) (ProjLine.boxProd U') :=
  eq182 fun _ => by simp only [mem_aux_one_iff_inl, mem_boxProd_one_iff_eq_gt_mem, Sum.forall]; rfl

theorem aux_boxProd_eq_boxProd (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : aux21 e (ProjLine.boxProd U) = ProjLine.boxProd (U ∘ e.symm) := by
  refine eq182 fun x => ?_
  simp only [mem_aux_one_iff_mem, mem_boxProd_one_iff_eq_gt_mem]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem boxProd_unit_eq_gt_eq (U : A.M.Sub Unit) : ProjLine.boxProd (fun _ : Unit => U) = U := by
  refine eq182 fun x => ?_
  rw [mem_boxProd_one_iff_eq_gt_mem, Unique.forall_iff]

theorem boxProd_eq_gt_bot_sub_unit_eq : ProjLine.boxProd (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine eq182 fun x => ?_
  simp only [mem_boxProd_one_iff_eq_gt_mem, mem_bot_sub_one_iff_eq_zero, funext_iff, Pi.zero_apply, forall_const]

def eqElimEqGtZero (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem aux_eqElim_aux_eq (n : ℕ) : aux21 (eqElimEqGtZero ι n) (aux51 S (aux10 n S)) = aux10 (n + 1) S :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl, mem_aux_one_iff_eq_gt_mem, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem aux379 : flat (aux21 (Equiv.sumSumSumComm ι κ μ ν) (aux51 Q (aux51 V T'))) = aux51 (flat Q) T' := by
  refine eq182 fun x => ?_
  simp only [mem_flat_one_iff_elim, mem_aux_one_iff_mem, mem_aux_one_iff_inl]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem aux_sumSumSumComm_aux_eq_aux : aux50 (aux21 (Equiv.sumSumSumComm ι κ μ ν) (aux51 Q (aux51 V T'))) = aux51 (aux50 Q) V := by
  refine eq182 fun x => ?_
  simp only [mem_aux_one_iff_exists_elim_mem, mem_aux_one_iff_mem, mem_aux_one_iff_inl]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem eqInl_eq_fromBlocks_eqInl : eqInlOne (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (eqInlOne ι κ) 0 0 (eqInlOne μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [eqInlOne, Sum.inl.injEq, Sum.inr.injEq]

theorem eqInl_mul_fromRows_one [DecidableEq ι] (t : Matrix κ ι ℤ) :
    eqInlOne κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [eqInlOne, Matrix.mul_apply]

end NSActOnCast2
end GlobalSystem
end CoreLib
