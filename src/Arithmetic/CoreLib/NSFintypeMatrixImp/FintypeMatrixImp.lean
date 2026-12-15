module

public import Arithmetic.CoreLib.CastMat
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

noncomputable section
namespace CoreLib
namespace NSFintypeMatrixImp
open LatticeSystem LatticeSystem.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ μ ι' κ' : Type}

theorem castMat_eq (t : Matrix κ ι ℤ) : castMat ℤ t = t := by ext; simp
theorem castMat_one_matrix_eq_one [DecidableEq ι] : castMat R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMat_zero_matrix_eq_zero : castMat R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem castMat_sub_eq_sub (t : Matrix κ ι ℤ) : castMat R (-t) = -castMat R t := by ext; simp
theorem castMat_selMat_eq_selMat (f : κ → ι) : castMat R (selMat ℤ f) = selMat R f := selMat_map_eq_selMat (Int.castRingHom R) f
theorem castMat_mul_eq_castMat_mul_castMat [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castMat R (s * t) = castMat R s * castMat R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem castMat_fromRows_eq_fromRows_castMat (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    castMat R (fromRows s t) = fromRows (castMat R s) (castMat R t) := fromRows_map ..
theorem castMat_fromCols_eq_fromCols_castMat (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    castMat R (fromCols s t) = fromCols (castMat R s) (castMat R t) := fromCols_map ..
theorem castMat_fromBlocks_zero_eq (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    castMat R (fromBlocks s 0 0 t) = fromBlocks (castMat R s) 0 0 (castMat R t) := by
  rw [castMat, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem isUnit_and_eq_smul_castMat [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • castMat ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem pullback_fromRows_bot_sub_eq_pullback_bot (s : Matrix κ ι R) (t : Matrix μ ι R) :
    pullback (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = pullback s ⊥ ⊓ pullback t ⊥ :=
  eq213 fun x => by simp [actOn_fromRows_eq_elim, funext_iff]

theorem le_pow17 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    fn46 v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (map_le_map2 _ ((h i).trans (pow_unit_eq2 V).ge)).trans (pow_map_le_pow _ V)

theorem fromCols_eq (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    fn46 (fromCols v v') (Sum.elim U U') = fn46 v U ⊔ fn46 v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [fn46, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem fromBlocks_zero_elim_eq (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    fn46 (fromBlocks v 0 0 v') (Sum.elim U U') = (fn46 v U).oplus (fn46 v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.map_one_matrix_eq (Sub.oplus _ _), e, oplus_map_fromCols_eq, map_eq_mul, map_eq_mul, ← fromCols_eq, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem piProd_eq_selMat (U : κ → M.Sub Unit) : Sub.piProd U = fn46 (selMat R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => selMat R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [selMat, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [eq_piProd_map_unit, e, Sub.map_one_matrix_eq]

theorem oplus_pullback_fromRows_fromBlocks (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.oplus X' ⊓ pullback (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ pullback k ⊥).map p ⊓ (X' ⊓ pullback k' ⊥).map p' := by
  refine eq213 fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [pullback_fromRows_bot_sub_eq_pullback_bot, mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromBlocks_eq_elim_actOn_eq, actOn_fromCols_eq_actOn, actOn_zero_eq_zero,
    actOn_sub_eq_sub_actOn, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure FintypeMatrixImp (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [arg47 : Fintype ρ]
  [arg72 : Fintype κ]
  [arg17 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] FintypeMatrixImp.arg47 FintypeMatrixImp.arg72 FintypeMatrixImp.arg17

namespace FintypeMatrixImp
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : LatticeSystem.{u} R}

def eval (d : FintypeMatrixImp A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (fn46 (castMat R d.v) (fun i => U (d.a i)) ⊓ pullback (castMat R d.k) ⊥).map (castMat R d.p)

def gen (a : A) : FintypeMatrixImp A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : FintypeMatrixImp A ι) : FintypeMatrixImp A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def aux41 (d d' : FintypeMatrixImp A ι) : FintypeMatrixImp A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem gen_eval_eq (a : A) : (gen a).eval U = U a := by
  change (fn46 (castMat R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ pullback (castMat R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (castMat R (1 : Matrix Unit Unit ℤ)) = U a
  rw [castMat_one_matrix_eq_one, castMat_zero_matrix_eq_zero, pullback_zero_matrix_eq, inf_top_eq, Sub.map_one_matrix_eq, fn46, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.map_one_matrix_eq _

theorem map_eval_eq_eval_map (t : Matrix κ ι ℤ) (d : FintypeMatrixImp A ι) : (d.map t).eval U = (d.eval U).map (castMat R t) := by
  rw [eval, eval, Sub.map_eq_map_mul, ← castMat_mul_eq_castMat_mul_castMat]; rfl

theorem eval_eq_eval (d d' : FintypeMatrixImp A ι) : (d.aux41 d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← oplus_pullback_fromRows_fromBlocks, ← fromBlocks_zero_elim_eq, ← e, ← castMat_fromBlocks_zero_eq, ← castMat_fromBlocks_zero_eq, ← castMat_sub_eq_sub,
    ← castMat_fromCols_eq_fromCols_castMat, ← castMat_fromRows_eq_fromRows_castMat, ← castMat_zero_matrix_eq_zero, ← castMat_fromCols_eq_fromCols_castMat]
  rfl

theorem eval_eq3 {M : LatticeSystem.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : Struct70 (Set.range U) ι S) : ∃ d : FintypeMatrixImp A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.eq_eq6
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := isUnit_and_eq_smul_castMat k
  obtain ⟨c', p', hc', rfl⟩ := isUnit_and_eq_smul_castMat p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selMat ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [map_smul_eq_map2 hc', pullback_smul_eq_pullback hc, piProd_eq_selMat, ← funext ha, ← castMat_selMat_eq_selMat (R := ℚ)]
  rfl

theorem dimOf_eq_eval_eq_dimOf_eq {M : FinSystem.{u} R} (U : A → M.Sub Unit) (d : FintypeMatrixImp A ι) : FinSystem.dimOf (M := M) (d.eval U) =
    FinSystem.dimOf (M := M) (fn46 (castMat R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FinSystem.dimOf (M := M) (fn46 (castMat R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := fn46 (castMat R d.v) fun i => U (d.a i)
  have h₁ := FinSystem.dimOf_eq_dimOf_map (castMat R d.k) X
  have h₂ := FinSystem.dimOf_eq_dimOf_map (castMat R (fromRows d.k d.p)) X
  have h₃ := FinSystem.dimOf_eq_dimOf_map (castMat R d.p) (X ⊓ pullback (castMat R d.k) ⊥)
  rw [inf_assoc, ← pullback_fromRows_bot_sub_eq_pullback_bot, ← castMat_fromRows_eq_fromRows_castMat] at h₃
  rw [castMat_mul_eq_castMat_mul_castMat, castMat_mul_eq_castMat_mul_castMat, ← map_eq_mul, ← map_eq_mul, eval]
  linarith
end FintypeMatrixImp

end NSFintypeMatrixImp
end CoreLib
