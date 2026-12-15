module

public import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf
import Arithmetic.CoreLib.ProjLine.TheoremImpStep

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace CardMulCard
open GlobalSystem LatticeSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem castMat_one_matrix_eq_one2 [DecidableEq ι] : castMat ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem castMat_zero_matrix_eq : castMat ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem castMat_mul_eq_castMat_mul_castMat2 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castMat ℚ (s * t) = castMat ℚ s * castMat ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem castMat_sub_eq_castMat (s t : Matrix κ ι ℤ) : castMat ℚ (s - t) = castMat ℚ s - castMat ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem castMat_smul_eq_smul (q : ℤ) (t : Matrix κ ι ℤ) : castMat ℚ (q • t) = (q : ℚ) • castMat ℚ t := by ext; simp

theorem castMat_fromCols_eq_fromCols (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    castMat ℚ (fromCols t t') = fromCols (castMat ℚ t) (castMat ℚ t') := Matrix.fromCols_map _ _ _

theorem castMat_fromRows_eq_fromRows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    castMat ℚ (fromRows t t') = fromRows (castMat ℚ t) (castMat ℚ t') := Matrix.fromRows_map _ _ _

theorem castMat_fromBlocks_zero_eq_fromBlocks_castMat (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    castMat ℚ (fromBlocks t 0 0 t') = fromBlocks (castMat ℚ t) 0 0 (castMat ℚ t') := by
  simp [castMat, Matrix.fromBlocks_map]

theorem injective_castMat_matrix_imp : Function.Injective (castMat ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem zero_lt_prodOne (t : Matrix κ ι ℚ) : 0 < prodOneDen t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem castMat_prodOne_eq_prodOne_smul (t : Matrix κ ι ℚ) : castMat ℚ (prodOneMulNum t) = (prodOneDen t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ prodOneDen t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (prodOneDen t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, prodOneMulNum, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem ne_zero_and_castMat_eq_smul (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ castMat ℚ u = (q : ℚ) • t :=
  ⟨prodOneDen t, prodOneMulNum t, by exact_mod_cast (zero_lt_prodOne t).ne', by exact_mod_cast castMat_prodOne_eq_prodOne_smul t⟩

theorem ne_zero_and_castMat (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ castMat ℚ u = (q : ℚ) • t ∧ castMat ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := ne_zero_and_castMat_eq_smul t
  obtain ⟨q', u', hq', h'⟩ := ne_zero_and_castMat_eq_smul t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [castMat_smul_eq_smul, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [castMat_smul_eq_smul, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem actOn_eq_actOn2 (h : X ≤ pullback (t - t') ⊥) {x} (hx : x ∈ X.1) : actOn M.W t x = actOn M.W t' x := by
  have := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 (h hx))
  rwa [actOn_sub_eq_actOn_sub_actOn, sub_eq_zero] at this

theorem map_eq_map2 (h : X ≤ pullback (t - t') ⊥) : X.map t = X.map t' :=
  eq213 fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [actOn_eq_actOn2 h hx]

theorem pullback_bot_eq_pullback (h : X ≤ pullback (t - t') ⊥) : X ⊓ pullback t ⊥ = X ⊓ pullback t' ⊥ :=
  eq213 fun _ => and_congr_right fun hx => mem_pullback_one_iff_actOn_mem_one.trans (actOn_eq_actOn2 h hx ▸ mem_pullback_one_iff_actOn_mem_one.symm)

theorem oplus_pullback_fromCols_bot [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.oplus X' ⊓ pullback (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ pullback t' (X.map t) := eq213 fun y => by
  simp only [mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change actOn M.W t (-x) + actOn M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem oplus_pullback_fromCols_bot_pullback_fromCols [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.oplus X' ⊓ pullback (fromCols t t') ⊥ ⊓ pullback (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ pullback t ⊥).oplus ⊥ := eq213 fun x => by
  simp only [mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem oplus_pullback_fromBlocks_zero (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.oplus X' ⊓ pullback (fromBlocks t 0 0 t') ⊥ = (X ⊓ pullback t ⊥).oplus (X' ⊓ pullback t' ⊥) := eq213 fun x => by
  simp only [mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : GlobalSystem} {S : A.M.Sub ι}

theorem eq397 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : castMat ℚ u = q • t)
    (S : A.M.Sub ι) : aux23 u S = S.map t := by rw [aux23, h, map_smul_eq_map2 hq.isUnit]

theorem botEq_eq_bot {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : castMat ℚ u = q • t)
    (S : A.M.Sub ι) : botEq u S = S ⊓ pullback t ⊥ := by rw [botEq, h, pullback_smul_eq_pullback hq.isUnit]

theorem aux_mul_eq_aux2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux23 (s * t) S = aux23 s (aux23 t S) := by
  rw [aux23, castMat_mul_eq_castMat_mul_castMat2, ← LatticeSystem.Sub.map_eq_map_mul]

theorem aux_botEq_mul_eq (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux23 t (botEq (s * t) S) = botEq s (aux23 t S) := by rw [botEq, castMat_mul_eq_castMat_mul_castMat2, ← pullback_eq_pullback_mul, aux23, pullback_map_eq_map]

theorem botEq_mul_eq_botEq (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : botEq t (botEq (s * t) S) = botEq t S := by
  rw [botEq, botEq, castMat_mul_eq_castMat_mul_castMat2, ← pullback_eq_pullback_mul, inf_assoc, ← pullback_eq_pullback, inf_bot_eq]

omit [Fintype κ] in
theorem actOn_eqOne_eq_symm (e : ι ≃ κ) (x : ι → A.M.W) : actOn A.M.W (eqOneZero ℚ e) x = fun k => x (e.symm k) :=
  actOn_eq_gt e.symm _ (fun k => by simp [eqOneZero]) (fun k i h => by simp [eqOneZero, ← Equiv.eq_symm_apply, h]) x

theorem mem_aux_one_iff_mem {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (aux21 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [actOn_eqOne_eq_symm] using hz
  · exact fun h => ⟨_, h, by simp [actOn_eqOne_eq_symm]⟩

theorem actOn_castMat_eqInl_eq_inl (x : ι ⊕ κ → A.M.W) : actOn A.M.W (castMat ℚ (eqInlOne ι κ)) x = fun i => x (.inl i) :=
  actOn_eq_gt Sum.inl _ (fun k => by simp [eqInlOne]) (fun k i h => by simp [eqInlOne, h]) x

omit [Fintype ι] in
theorem actOn_castMat_eqInr_eq_elim_eq (x : κ → A.M.W) : actOn A.M.W (castMat ℚ (eqInrOne ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [actOn_eq_sum_smul, eqInrOne]

omit [Fintype ι] [Fintype κ] in
theorem elim_eq_gt_inl_eq_gt_inr {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem botEq_eqInl_eq_aux_flat (X : A.M.Sub (ι ⊕ κ)) : botEq (eqInlOne ι κ) X = aux51 ⊥ (flat X) := eq213 fun x => by
  simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_castMat_eqInl_eq_inl, actOn_castMat_eqInr_eq_elim_eq]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, elim_eq_gt_inl_eq_gt_inr]

theorem aux_eqInr_eq_aux (X : A.M.Sub κ) : aux23 (eqInrOne ι κ) X = aux51 ⊥ X := eq213 fun y => by
  simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_bot_sub_one_iff_eq_zero, actOn_castMat_eqInr_eq_elim_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, elim_eq_gt_inl_eq_gt_inr]⟩

theorem aux_map_submatrix_symm (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (aux21 e S).map (t.submatrix f.symm e.symm) = aux21 f (S.map t) := by
  refine Subtype.ext ?_
  simp only [map_one_eq_one, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [actOn_eqOne_eq_symm, actOn_submatrix_eq_actOn, Function.comp_def]

theorem aux_pullback_submatrix_symm (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    aux21 e S ⊓ pullback (t.submatrix f.symm e.symm) ⊥ = aux21 e (S ⊓ pullback t ⊥) := eq213 fun x => by
  simp only [mem_one_iff_mem_one_and_mem, mem_aux_one_iff_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_submatrix_eq_actOn, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => actOn A.M.W t (fun i => x (e i)) k = 0)

theorem dimOf_aux_eq_dimOf3 (e : ι ≃ κ) (S : A.M.Sub ι) : FinSystem.dimOf (aux21 e S) = FinSystem.dimOf S := by
  have : S ⊓ pullback (eqOneZero ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx.2)
    rw [actOn_eqOne_eq_symm] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [FinSystem.dimOf_eq_dimOf_map (eqOneZero ℚ e) S, this, FinSystem.dimOf_bot_sub_eq, add_zero]

variable (d : DegreeFn A)

theorem deg_eq_deg (e : ι ≃ κ) (hS : A.Struct70 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (eq213 fun x => (h x).trans mem_aux_one_iff_mem.symm)

theorem deg_eq_zero [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.Struct70 S := eq250 ⊥ S ▸ struct_bot_sub2
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (struct_aux2 hS hS)
  rw [eq250 (aux21 _ _) S, d.oplus S S hS hS] at h
  linarith

theorem deg_piProd_sub_eq_sum_deg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.Struct70 (S j)) →
    d.deg (piProd S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.Struct70 (S j)) →
    d.deg (piProd S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_eq_deg d ((Equiv.refl ι).prodCongr e) (struct_piProd_sub fun j => hS (e j)) fun x => ?_
    rw [mem_piProd_one_iff_eq_gt, mem_piProd_one_iff_eq_gt]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_eq_zero d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.Struct70 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.oplus _ _ (hS none) (struct_piProd_sub hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_eq_deg d e (struct_aux2 (hS none) (struct_piProd_sub hS')) fun x => ?_
    rw [mem_piProd_one_iff_eq_gt, mem_oplus_one_iff_eq_gt_inl, mem_piProd_one_iff_eq_gt, Option.forall]
    rfl

theorem deg_boxProd_eq_sum_deg {U : ι → A.M.Sub Unit} (h : ∀ j, A.Struct70 (U j)) : d.deg (ProjLine.boxProd U) = ∑ j, d.deg (U j) := by
  rw [← deg_piProd_sub_eq_sum_deg d ι U h]
  refine deg_eq_deg d (Equiv.uniqueProd ι Unit) (struct_piProd_sub h) fun x => ?_
  rw [ProjLine.mem_boxProd_one_iff_eq_gt_mem, mem_piProd_one_iff_eq_gt]
  rfl

theorem deg_bot_sub_eq_zero : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ struct_bot_sub2) (by
    simpa [FinSystem.dimOf_bot_sub_eq] using d.step ⊥ A.bot_mem2)
  have e : (⊥ : A.M.Sub ι) = ProjLine.boxProd fun _ => ⊥ := eq213 fun x => by
    simp only [ProjLine.mem_boxProd_one_iff_eq_gt_mem, mem_bot_sub_one_iff_eq_zero, funext_iff, forall_const, Pi.zero_apply]
  rw [e, deg_boxProd_eq_sum_deg d fun _ => struct_bot_sub2, unit, Finset.sum_const_zero]

theorem deg_top_sub_eq_zero : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ struct_top_sub) (by
    simpa [FinSystem.dimOf_top_sub_eq, A.mass] using d.step ⊤ A.top_mem2)
  have e : (⊤ : A.M.Sub ι) = ProjLine.boxProd fun _ => ⊤ := eq213 fun x => by
    simp only [ProjLine.mem_boxProd_one_iff_eq_gt_mem, mem_top_sub_one, implies_true]
  rw [e, deg_boxProd_eq_sum_deg d fun _ => struct_top_sub, unit, Finset.sum_const_zero]

end CardMulCard
end CoreLib
