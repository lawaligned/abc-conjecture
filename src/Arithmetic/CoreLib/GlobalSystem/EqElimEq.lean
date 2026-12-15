module

public import Arithmetic.CoreLib.GlobalSystem.ActOnUnitEqGt

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
namespace NSEq5
variable {A : GlobalSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def Eq2 (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, aux21 e S = S'

theorem aux_eq3 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : aux21 e S = S' :=
  eq182 fun x => (mem_aux_one_iff_mem e S x).trans (h x)

theorem eq_gt_mem_one_iff_mem_one {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : aux21 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, mem_aux_one_iff_mem]

theorem Eq2.aux37 (S : A.M.Sub ι) : Eq2 S S := ⟨.refl ι, aux_eq3 _ fun _ => Iff.rfl⟩

theorem Eq2.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Eq2 S S') : Eq2 S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, aux_eq3 _ fun x => ?_⟩
  rw [← eq_gt_mem_one_iff_mem_one h]
  simp

theorem Eq2.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : Eq2 S S') (h' : Eq2 S' S'') :
    Eq2 S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', aux_eq3 _ fun x => ?_⟩
  rw [← eq_gt_mem_one_iff_mem_one h', ← eq_gt_mem_one_iff_mem_one h]
  rfl

theorem Eq2.aux51 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : Eq2 S S') (h' : Eq2 T T') :
    Eq2 (aux51 S T) (aux51 S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', aux_eq3 _ fun x => ?_⟩
  rw [mem_aux_one_iff_inl, mem_aux_one_iff_inl, ← eq_gt_mem_one_iff_mem_one h', ← eq_gt_mem_one_iff_mem_one h]
  rfl

theorem Eq2.aux10 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Eq2 S S') (n : ℕ) : Eq2 (aux10 n S) (aux10 n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), aux_eq3 _ fun x => ?_⟩
  rw [mem_piProd_one_iff_eq_gt, mem_piProd_one_iff_eq_gt]
  refine forall_congr' fun j => ?_
  rw [← eq_gt_mem_one_iff_mem_one h]
  rfl

theorem aux454 (S : A.M.Sub ι) (T : A.M.Sub κ) : Eq2 (aux51 S T) (aux51 T S) :=
  ⟨Equiv.sumComm ι κ, aux_eq3 _ fun x => by rw [mem_aux_one_iff_inl, mem_aux_one_iff_inl, and_comm]; rfl⟩

theorem aux438 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    Eq2 (aux51 (aux51 S T) V) (aux51 S (aux51 T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, aux_eq3 _ fun x => by simp only [mem_aux_one_iff_inl, and_assoc]; rfl⟩

theorem aux269 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : Eq2 (aux51 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, aux_eq3 _ fun x => ?_⟩
  rw [mem_aux_one_iff_inl, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem aux487 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    Eq2 (aux10 n (aux51 S T)) (aux51 (aux10 n S) (aux10 n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, aux_eq3 _ fun x => by simp only [mem_aux_one_iff_inl, mem_piProd_one_iff_eq_gt, forall_and]; rfl⟩

theorem aux_boxProd_eq_boxProd_fin_eq_gt (n : ℕ) (U : ι → A.M.Sub Unit) :
    aux10 n (ProjLine.boxProd U) = ProjLine.boxProd fun p : ι × Fin n => U p.1 :=
  eq182 fun x => by
    simp only [mem_piProd_one_iff_eq_gt, mem_boxProd_one_iff_eq_gt_mem, Prod.forall]
    exact forall_comm

theorem aux_mul (m n : ℕ) (S : A.M.Sub ι) : Eq2 (aux10 m (aux10 n S)) (aux10 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), aux_eq3 _ fun x => ?_⟩
  simp only [mem_piProd_one_iff_eq_gt]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def eqElimEq (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem aux_eqElim_aux_zero {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    aux21 (eqElimEq ι n) (aux51 (S 0) (LatticeSystem.Sub.piProd fun j : Fin n => S j.succ)) = LatticeSystem.Sub.piProd S :=
  aux_eq3 _ fun x => by
    rw [mem_aux_one_iff_inl, mem_piProd_one_iff_eq_gt, mem_piProd_one_iff_eq_gt, Fin.forall_fin_succ]
    rfl

theorem aux_add_one (n : ℕ) (S : A.M.Sub ι) : Eq2 (aux51 S (aux10 n S)) (aux10 (n + 1) S) :=
  ⟨eqElimEq ι n, aux_eqElim_aux_zero fun _ => S⟩

theorem dimOf_map_eq_dimOf {t : Matrix κ ι ℚ} (ht : Function.Injective (actOn A.M.W t)) (S : A.M.Sub ι) :
    FinSystem.dimOf (LatticeSystem.Sub.map t S : A.M.Sub κ) = FinSystem.dimOf S := by
  have hk : S ⊓ LatticeSystem.Sub.pullback t ⊥ = ⊥ := eq182 fun x => by
    rw [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, mem_bot_sub_one_iff_eq_zero, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [FinSystem.dimOf_eq_dimOf_map t S, hk, FinSystem.dimOf_bot_sub_eq, add_zero]

theorem Eq2.dimOf_eq_dimOf3 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Eq2 S S') : FinSystem.dimOf S = FinSystem.dimOf S' := by
  obtain ⟨e, rfl⟩ := h
  refine (dimOf_map_eq_dimOf (fun x y h => ?_) S).symm
  rw [actOn_eqOne_eq_symm, actOn_eqOne_eq_symm] at h
  ext i
  simpa using congrFun h (e i)

theorem dimOf_eq_zero [IsEmpty ι] (S : A.M.Sub ι) : FinSystem.dimOf S = 0 := by
  have : S = ⊥ := eq182 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, FinSystem.dimOf_bot_sub_eq]

theorem dimOf_piProd_sub_fin {n : ℕ} (S : Fin n → A.M.Sub ι) :
    FinSystem.dimOf (LatticeSystem.Sub.piProd S : A.M.Sub (ι × Fin n)) = ∑ j, FinSystem.dimOf (S j) := by
  induction n with
  | zero => simp [dimOf_eq_zero]
  | succ n ih => rw [← Eq2.dimOf_eq_dimOf3 ⟨_, aux_eqElim_aux_zero S⟩, FinSystem.dimOf_oplus_sub_eq, ih, Fin.sum_univ_succ]

theorem dimOf_aux_eq_mul (n : ℕ) (S : A.M.Sub ι) : FinSystem.dimOf (aux10 n S) = n * FinSystem.dimOf S := by
  simp [dimOf_piProd_sub_fin]

theorem dimOf_boxProd_eq_sum_dimOf (U : ι → A.M.Sub Unit) : FinSystem.dimOf (ProjLine.boxProd U) = ∑ j, FinSystem.dimOf (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : Eq2 (LatticeSystem.Sub.piProd (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (ProjLine.boxProd U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, aux_eq3 _ fun x => by
      rw [mem_piProd_one_iff_eq_gt, mem_boxProd_one_iff_eq_gt_mem, ← e.forall_congr_right]
      rfl⟩
  rw [← this.dimOf_eq_dimOf3, dimOf_piProd_sub_fin, e.sum_comp fun j => FinSystem.dimOf (U j)]

theorem dimOf_flat_add_dimOf (S : A.M.Sub (ι ⊕ κ)) : FinSystem.dimOf (flat S) + FinSystem.dimOf (aux50 S) = FinSystem.dimOf S := by
  have hk : S ⊓ LatticeSystem.Sub.pullback (castMat ℚ (eqInlOne ι κ)) ⊥ = aux23 (eqInrOne ι κ) (flat S) := eq182 fun x => by
    rw [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, mem_map_one_iff_exists_mem_one, actOn_castMat_eqInl_eq_inl]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [mem_flat_one_iff_elim, e], by rwa [actOn_castMat_eqInr_eq_elim_eq]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [actOn_castMat_eqInr_eq_elim_eq]
      exact ⟨(mem_flat_one_iff_elim S y).1 hy, rfl⟩
  have hi : Function.Injective (actOn A.M.W (castMat ℚ (eqInrOne ι κ))) := fun x y h => by
    rw [actOn_castMat_eqInr_eq_elim_eq, actOn_castMat_eqInr_eq_elim_eq] at h
    ext k
    exact congrFun h (.inr k)
  rw [FinSystem.dimOf_eq_dimOf_map (castMat ℚ (eqInlOne ι κ)) S, hk, dimOf_map_eq_dimOf hi, add_comm]

omit [Fintype κ] in
theorem actOn_mul_eq_actOn2 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    actOn A.M.W (s * t) x = actOn A.M.W s (actOn A.M.W t x) := by
  ext k
  simp only [actOn_eq_sum_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem injective_actOn_castMat {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (actOn A.M.W (castMat ℚ g)) := by
  classical
  have hq : Function.Injective (castMat ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (castMat ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (castMat ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * castMat ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : actOn A.M.W (LinearMap.toMatrix' s) (actOn A.M.W (castMat ℚ g) x) = x := by
    rw [← actOn_mul_eq_actOn2, h1]
    ext i
    simp [actOn_eq_sum_smul, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem dimOf_aux_eq_dimOf2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FinSystem.dimOf (aux23 g S) = FinSystem.dimOf S := dimOf_map_eq_dimOf (injective_actOn_castMat hg) S

theorem zero_le_binEntropy_dimOf (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (FinSystem.dimOf U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((FinSystem.strictMono_dimOf_sub_imp.monotone le_top).trans A.mass.le)

end NSEq5
end GlobalSystem
end CoreLib
