module

public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
public import Arithmetic.CoreLib.GlobalSystem.SumPrimesNe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSSmulMul
open GlobalSystem

variable {A : GlobalSystem} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section SysAction
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem actOn_eq_sum_smul (t : Matrix κ ι R) (x : ι → W) (k : κ) : actOn W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem actOn_mul_eq_actOn2 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : actOn W (s * t) x = actOn W s (actOn W t x) := by
  ext m
  simp only [actOn_eq_sum_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem actOn_eqOne_eq_symm (e : ι ≃ κ) (x : ι → W) : actOn W (eqOneZero R e) x = x ∘ e.symm := by
  ext k
  rw [actOn_eq_sum_smul, Finset.sum_eq_single (e.symm k)]
  · simp [eqOneZero]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [eqOneZero, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem actOn_fromBlocks_eq_elim_actOn_eq (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    actOn W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (actOn W t (x ∘ .inl)) (actOn W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [actOn_eq_sum_smul]

theorem actOn_castMat_eqInl_eq_inl (x : ι ⊕ κ → W) : actOn W (castMat R (eqInlOne ι κ)) x = x ∘ .inl := by
  ext i
  rw [actOn_eq_sum_smul, Finset.sum_eq_single (.inl i)]
  · simp [eqInlOne]
  · intro j _ hj
    simp [eqInlOne, hj]
  · simp

omit [Fintype ι] in
theorem actOn_castMat_eqInr_eq_elim_eq (x : κ → W) : actOn W (castMat R (eqInrOne ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [actOn_eq_sum_smul, eqInrOne]
  · rw [actOn_eq_sum_smul, Finset.sum_eq_single k]
    · simp [eqInrOne]
    · intro j _ hj
      simp [eqInrOne, hj.symm]
    · simp
end SysAction

omit [Fintype ι] in
theorem eq182 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem mem_map_one_iff_exists_mem_one {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, actOn A.M.W t x = y := Submodule.mem_map

theorem mem_aux_one_iff_mem {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (aux21 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_map_one_iff_exists_mem_one]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [actOn_eqOne_eq_symm]
    convert hx using 1
    ext i; simp
  · rw [actOn_eqOne_eq_symm]
    ext k; simp

theorem mem_aux_one_iff_inl {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (aux51 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat_one_iff_elim {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← actOn_castMat_eqInr_eq_elim_eq (R := ℚ)]; rfl

theorem mem_aux_one_iff_exists_elim_mem {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (aux50 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [mem_map_one_iff_exists_mem_one]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [actOn_castMat_eqInl_eq_inl, Sum.elim_comp_inl_inr]
  · rw [actOn_castMat_eqInl_eq_inl]; rfl

omit [Fintype κ] in
theorem mem_iInf_one_iff_mem_one [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem mem_boxProd_one_iff_eq_gt_mem {U : ι → A.M.Sub Unit} {y} : y ∈ (ProjLine.boxProd U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [ProjLine.boxProd, mem_iInf_one_iff_mem_one]
  refine forall_congr' fun j => ?_
  have : actOn A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (actOn_eq_sum_smul _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem aux_refl_eq (S : A.M.Sub ι) : aux21 (.refl ι) S = S := eq182 fun _ => mem_aux_one_iff_mem

theorem aux_trans_eq_aux (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : aux21 f (aux21 e S) = aux21 (e.trans f) S :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem]; rfl

theorem aux_sumCongr_aux_eq_aux (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    aux21 (e.sumCongr f) (aux51 S S') = aux51 (aux21 e S) (aux21 f S') :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; rfl

theorem aux_sumComm_aux_eq (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux21 (.sumComm ι κ) (aux51 S S') = aux51 S' S :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; exact and_comm

theorem aux_sumAssoc_aux_eq (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    aux21 (.sumAssoc ι κ μ) (aux51 (aux51 S S') S'') = aux51 S (aux51 S' S'') :=
  eq182 fun _ => by simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]; exact and_assoc

theorem aux_emptySum_aux_eq [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux21 (.emptySum ι κ) (aux51 S S') = S' :=
  eq182 fun y => by
    simp only [mem_aux_one_iff_mem, mem_aux_one_iff_inl]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem boxProd_unit_eq_gt_eq (U : A.M.Sub Unit) : ProjLine.boxProd (fun _ : Unit => U) = U :=
  eq182 fun y => by rw [mem_boxProd_one_iff_eq_gt_mem]; exact ⟨fun h => h (), fun h _ => h⟩

theorem boxProd_elim_eq_aux_boxProd (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    ProjLine.boxProd (Sum.elim U U') = aux51 (ProjLine.boxProd U) (ProjLine.boxProd U') :=
  eq182 fun y => by simp only [mem_boxProd_one_iff_eq_gt_mem, mem_aux_one_iff_inl, Sum.forall]; rfl

theorem aux_mul_eq_aux2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux23 (s * t) S = aux23 s (aux23 t S) := by
  have h : castMat ℚ (s * t) = castMat ℚ s * castMat ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine eq182 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, h, actOn_mul_eq_actOn2]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem aux_one_matrix_eq [DecidableEq ι] (S : A.M.Sub ι) : aux23 (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : actOn A.M.W (castMat ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [actOn_eq_sum_smul, Matrix.one_apply]
  exact eq182 fun y => by simp only [mem_map_one_iff_exists_mem_one, h, exists_eq_right]

theorem aux_smul_eq_aux {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux23 (q • t) S = aux23 t S := by
  have h (x : ι → A.M.W) : actOn A.M.W (castMat ℚ (q • t)) x = actOn A.M.W (castMat ℚ t) ((q : ℚ) • x) := by
    ext k; simp [actOn_eq_sum_smul, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine eq182 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem aux_submatrix_symm_eq (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    aux23 (t.submatrix f.symm id) S = aux21 f (aux23 t S) := by
  refine eq182 fun y => ?_
  rw [mem_aux_one_iff_mem, mem_map_one_iff_exists_mem_one, mem_map_one_iff_exists_mem_one]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change actOn A.M.W (castMat ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem aux_fromBlocks_zero_aux_eq_aux (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    aux23 (Matrix.fromBlocks t 0 0 t') (aux51 S S') = aux51 (aux23 t S) (aux23 t' S') := by
  have h : castMat ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (castMat ℚ t) 0 0 (castMat ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine eq182 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_aux_one_iff_inl, h, actOn_fromBlocks_eq_elim_actOn_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem aux_sumSumSumComm_aux_eq (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    aux50 (aux21 (.sumSumSumComm ι κ ι' κ') (aux51 X Y)) = aux51 (aux50 X) (aux50 Y) := by
  refine eq182 fun y => ?_
  simp only [mem_aux_one_iff_exists_elim_mem, mem_aux_one_iff_mem, mem_aux_one_iff_inl]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flat_aux_sumSumSumComm_aux (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (aux21 (.sumSumSumComm ι κ ι' κ') (aux51 X Y)) = aux51 (flat X) (flat Y) := by
  refine eq182 fun y => ?_
  simp only [mem_flat_one_iff_elim, mem_aux_one_iff_mem, mem_aux_one_iff_inl]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem aux_eq_pullback_castMat (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux51 S S' =
    S.pullback (castMat ℚ (eqInlOne ι κ)) ⊓ S'.pullback (castMat ℚ (eqInlOne κ ι) * eqOneZero ℚ (.sumComm ι κ)) := by
  refine eq182 fun y => ?_
  change _ ↔ actOn A.M.W _ y ∈ S.1 ∧ actOn A.M.W _ y ∈ S'.1
  rw [actOn_mul_eq_actOn2, actOn_eqOne_eq_symm, actOn_castMat_eqInl_eq_inl, actOn_castMat_eqInl_eq_inl]
  rfl

theorem app_aux_eq_aux (φ : A.M.toLatticeSystem.Hom A.M.toLatticeSystem) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (aux51 S S') = aux51 (φ.app ι S) (φ.app κ S') := by
  rw [aux_eq_pullback_castMat, aux_eq_pullback_castMat, map_inf, φ.fintypeMatrix3, φ.fintypeMatrix3]

theorem zero_le52 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Struct70 S) : 0 ≤ A.fn119 t S := by
  rw [eq369 (sumPrimes_ne t h)]; exact ENNReal.toReal_nonneg

theorem app_eq8 (g : RenamingGroup CoordIdx) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.fn119 t ((A.act.hom g).app ι S) = A.fn119 t S := by
  simp only [fn119, relIncl_eq_relIncl_toReal, relIncl_app_eq_relIncl]

theorem submatrix_symm_aux_eq (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.fn119 (t.submatrix f.symm e.symm) (aux21 e S) = A.fn119 t S := by
  simp only [fn119, relIncl_eq_relIncl_toReal, relIncl_submatrix_symm_aux]

theorem fromBlocks_zero_aux_eq (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.Struct70 S)
    (h' : A.Struct70 S') : A.fn119 (Matrix.fromBlocks t 0 0 t') (aux51 S S') = A.fn119 t S + A.fn119 t' S' := by
  rw [eq369 (sumPrimes_ne _ (struct_aux2 h h')), eq369 (sumPrimes_ne _ h), eq369 (sumPrimes_ne _ h'),
    ← ENNReal.toReal_add (sumPrimes_ne _ h) (sumPrimes_ne _ h')]
  simp only [sumPrimesOfReal, relIncl_fromBlocks_zero_aux, mul_add, ENNReal.tsum_add]

theorem mul_le_aux_add (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Struct70 S) :
    A.fn119 (s * t) S ≤ A.fn119 s (aux23 t S) + A.fn119 t S := by
  have h' : A.Struct70 (aux23 t S) := struct_map_sub _ h
  rw [eq369 (sumPrimes_ne _ h), eq369 (sumPrimes_ne _ h), eq369 (sumPrimes_ne _ h'),
    ← ENNReal.toReal_add (sumPrimes_ne _ h') (sumPrimes_ne _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨sumPrimes_ne _ h', sumPrimes_ne _ h⟩) ?_
  simp only [sumPrimesOfReal, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact relIncl_mul_le_relIncl ℓ s t S

theorem dimOf_aux_eq_dimOf2 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FinSystem.dimOf (aux23 t S) = FinSystem.dimOf S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      FinSystem.dimOf (aux23 t S) ≤ FinSystem.dimOf S := by
    rw [FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have h6 : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, fn94, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact fn94 (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : aux23 ((t.conjTranspose * t).adjugate * t.conjTranspose) (aux23 t S) = S := by
    rw [← aux_mul_eq_aux2, Matrix.mul_assoc, Matrix.adjugate_mul, aux_smul_eq_aux h6, aux_one_matrix_eq]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (aux23 t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem smul_eq_add_dimOf_mul_log {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.Struct70 S) : A.fn119 ((q : ℤ) • t) S = A.fn119 t S + FinSystem.dimOf S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ FinSystem.dimOf S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [eq369 (sumPrimes_ne _ h), eq369 (sumPrimes_ne _ h), sumPrimes_smul_eq_sumPrimes hq', dimOf_aux_eq_dimOf2 ht,
    ENNReal.toReal_add (sumPrimes_ne _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end CoreLib.NSSmulMul
