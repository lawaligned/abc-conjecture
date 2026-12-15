module

public import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
import Arithmetic.CoreLib.CardMulCard.SmulEqInrEqDimOf
import Arithmetic.CoreLib.ProjLine.MulEqAddEqSucc

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem zero_le_mulLog (m : ℕ) : 0 ≤ mulLogMul m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem monotone_mulLog : Monotone mulLogMul := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [mulLogMul] using zero_le_mulLog n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
theorem zero_lt_prodOne {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < prodOneDen t := CardMulCard.zero_lt_prodOne t
theorem castMat_prodOne_eq_prodOne_smul {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    castMat ℚ (prodOneMulNum t) = (prodOneDen t : ℚ) • t := CardMulCard.castMat_prodOne_eq_prodOne_smul t

namespace DegreeFn
open GlobalSystem CardMulCard
variable {A : GlobalSystem} (d : DegreeFn A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem deg_bot_sub_eq_zero : d.deg (⊥ : A.M.Sub ι) = 0 := CardMulCard.deg_bot_sub_eq_zero d
theorem deg_top_sub_eq_zero : d.deg (⊤ : A.M.Sub ι) = 0 := CardMulCard.deg_top_sub_eq_zero d
theorem deg_boxProd_eq_sum_deg {U : ι → A.M.Sub Unit} (h : ∀ j, A.Struct70 (U j)) : d.deg (ProjLine.boxProd U) = ∑ j, d.deg (U j) :=
  CardMulCard.deg_boxProd_eq_sum_deg d h
theorem deg_piProd_sub_eq_sum_deg {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Struct70 (S j)) :
    d.deg (LatticeSystem.Sub.piProd S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := CardMulCard.deg_piProd_sub_eq_sum_deg d J S h

theorem prodOne_eq_sub_dimOf (hS : A.Struct70 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : castMat ℚ t' = (q : ℚ) • t) :
    d.prodOneSubDimOf S t = d.fn269 S t' - FinSystem.dimOf (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (prodOneDen t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (zero_lt_prodOne t).ne'
  have common : (prodOneDen t : ℤ) • t' = q • prodOneMulNum t := injective_castMat_matrix_imp <| by
    rw [castMat_smul_eq_smul, castMat_smul_eq_smul, h, castMat_prodOne_eq_prodOne_smul, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := smul_eq_smul_eq d hS hd t'
  rw [common, smul_eq_smul_eq d hS hq, eq397 (Int.cast_ne_zero.2 hq) h,
    eq397 (Nat.cast_ne_zero.2 (zero_lt_prodOne t).ne') (castMat_prodOne_eq_prodOne_smul t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [prodOneSubDimOf]
  linarith
theorem prodOne_castMat_eq (hS : A.Struct70 S) (t : Matrix κ ι ℤ) : d.prodOneSubDimOf S (castMat ℚ t) = d.fn269 S t := by
  simpa using d.prodOne_eq_sub_dimOf hS (t := castMat ℚ t) (t' := t) one_ne_zero (by simp)
theorem prodOne_smul_eq_prodOne (hS : A.Struct70 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.prodOneSubDimOf S (q • t) = d.prodOneSubDimOf S t + FinSystem.dimOf (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := ne_zero_and_castMat_eq_smul t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : castMat ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [castMat_smul_eq_smul, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have h6 : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.prodOne_eq_sub_dimOf hS (mul_ne_zero ha hd) hu', d.prodOne_eq_sub_dimOf hS ha hu, smul_eq_smul_eq d hS hn,
    LatticeSystem.Sub.map_smul_eq_map2 hq.isUnit, eq397 (Int.cast_ne_zero.2 ha) hu, h6, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem prodOne_one_matrix_eq [DecidableEq ι] (hS : A.Struct70 S) : d.prodOneSubDimOf S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← castMat_one_matrix_eq_one2, d.prodOne_castMat_eq hS, eq441 d (one_mul 1), GlobalSystem.aux23, castMat_one_matrix_eq_one2, LatticeSystem.Sub.map_one_matrix_eq, sub_self]
theorem prodOne_eq_zero (hS : A.Struct70 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.prodOneSubDimOf S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := ne_zero_and_castMat_eq_smul t
  rw [d.prodOne_eq_sub_dimOf hS hq hu, eq_zero103 d ((eq397 (Int.cast_ne_zero.2 hq) hu S).trans h), h, FinSystem.dimOf_bot_sub_eq, zero_mul,
    sub_zero]
theorem prodOne_eq_prodOne2 (hS : A.Struct70 S) {t t' : Matrix κ ι ℚ} (h : S ≤ LatticeSystem.Sub.pullback (t - t') ⊥) :
    d.prodOneSubDimOf S t = d.prodOneSubDimOf S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := ne_zero_and_castMat t t'
  have h' : S ≤ LatticeSystem.Sub.pullback (castMat ℚ u - castMat ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, LatticeSystem.Sub.pullback_smul_eq_pullback (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.prodOne_eq_sub_dimOf hS hq hu, d.prodOne_eq_sub_dimOf hS hq hu', eq_eq8 d h', map_eq_map2 h]
theorem prodOne_aux_fromBlocks_zero {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.Struct70 S) (hS' : A.Struct70 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.prodOneSubDimOf (aux51 S S') (Matrix.fromBlocks t 0 0 t') = d.prodOneSubDimOf S t + d.prodOneSubDimOf S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := ne_zero_and_castMat t t'
  have h : castMat ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [castMat_fromBlocks_zero_eq_fromBlocks_castMat, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.prodOne_eq_sub_dimOf (struct_aux2 hS hS') hq h, d.prodOne_eq_sub_dimOf hS hq hu, d.prodOne_eq_sub_dimOf hS' hq hu', aux_fromBlocks_zero_eq d hS hS',
    LatticeSystem.Sub.oplus_map_fromBlocks_zero, FinSystem.dimOf_oplus_sub_eq]
  ring
theorem prodOne_aux_submatrix_symm {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Struct70 S)
    (t : Matrix κ ι ℚ) : d.prodOneSubDimOf (aux21 e S) (t.submatrix f.symm e.symm) = d.prodOneSubDimOf S t := by
  obtain ⟨q, u, hq, hu⟩ := ne_zero_and_castMat_eq_smul t
  have h : castMat ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.prodOne_eq_sub_dimOf (struct_map_sub _ hS) hq h, d.prodOne_eq_sub_dimOf hS hq hu, aux_submatrix_symm_eq2 d e f hS, aux_map_submatrix_symm, dimOf_aux_eq_dimOf3]
theorem prodOne_app_eq_prodOne (g : RenamingGroup CoordIdx) (hS : A.Struct70 S) (t : Matrix κ ι ℚ) :
    d.prodOneSubDimOf ((A.act.hom g).app ι S) t = d.prodOneSubDimOf S t := by
  rw [prodOneSubDimOf, prodOneSubDimOf, app_eq10 d g hS, ← (A.act.hom g).fintypeMatrix2, A.fintypeSubDimOf]
theorem prodOne_mul_eq_prodOne [DecidableEq κ] (hS : A.Struct70 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.prodOneSubDimOf S (p * t) = d.prodOneSubDimOf S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, fn94⟩ := ne_zero_and_castMat t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : castMat ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [castMat_mul_eq_castMat_mul_castMat2, hu, fn94, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have h8 : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← castMat, fn94, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (h8 ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) h8
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← LatticeSystem.Sub.map_eq_map_mul, ht]
    exact LatticeSystem.Sub.top_sub_map_eq (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.prodOne_eq_sub_dimOf hS (mul_ne_zero hq hq) h, d.prodOne_eq_sub_dimOf hS hq hu,
    mul_eq_add_log d hS ((eq397 (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FinSystem.dimOf_top_sub_eq, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem prodOne_mul_add_prodOne (hS : A.Struct70 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.prodOneSubDimOf S (s * t) + d.prodOneSubDimOf (S ⊓ LatticeSystem.Sub.pullback (s * t) ⊥) t = d.prodOneSubDimOf S t + d.prodOneSubDimOf (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, fn94⟩ := ne_zero_and_castMat t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : castMat ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [castMat_mul_eq_castMat_mul_castMat2, hu, fn94, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := mul_add_botEq_mul_eq_add_aux d hS v u
  rw [botEq_eq_bot (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, eq397 hq' hu] at hmul
  have hlg := FinSystem.dimOf_eq_dimOf_map s (S.map t : A.M.Sub κ)
  rw [← LatticeSystem.Sub.pullback_map_eq_map, LatticeSystem.Sub.pullback_eq_pullback_mul, LatticeSystem.Sub.map_eq_map_mul] at hlg
  rw [d.prodOne_eq_sub_dimOf hS (mul_ne_zero hq hq) h, d.prodOne_eq_sub_dimOf hS hq hu, d.prodOne_eq_sub_dimOf (struct_map_sub t hS) hq fn94,
    d.prodOne_eq_sub_dimOf (struct43 hS (struct_pullback_sub _ struct_bot_sub2)) hq hu, LatticeSystem.Sub.map_eq_map_mul, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem prodOne_aux_fromCols_eq [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.Struct70 S) (hS' : A.Struct70 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.prodOneSubDimOf (aux51 S S') (Matrix.fromCols t t') = d.prodOneSubDimOf S t -
      d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := ne_zero_and_castMat t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := struct_aux2 hS hS'
  have hcols : castMat ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [castMat_fromCols_eq_fromCols, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.prodOne_eq_sub_dimOf hX hq hcols, d.prodOne_eq_sub_dimOf hS hq hu, aux_fromCols_eq_sub d hS hS' (by rwa [eq397 hq' hu, eq397 hq' hu']),
    botEq_eq_bot hq' hcols, LatticeSystem.Sub.oplus_map_fromCols_eq, sup_eq_left.2 h, ← castMat_zero_matrix_eq, ← castMat_one_matrix_eq_one2, ← castMat_fromCols_eq_fromCols,
    d.prodOne_castMat_eq (struct43 hX (struct_pullback_sub _ struct_bot_sub2))]
  ring

theorem prodOne_le_dimOf_eq (hS : A.Struct70 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : AbsLeDef t N) :
    d.prodOneSubDimOf S t ≤ FinSystem.dimOf (M := A.M) (S.map t) * Real.log N + 2 * mulLogMul (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := ne_zero_and_castMat_eq_smul t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ supEqGtOneNatAbs u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : supEqGtOneNatAbs u = 0
  · have h8 : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← eq397 hq' hu, h8, GlobalSystem.aux23, castMat_zero_matrix_eq, LatticeSystem.Sub.map_zero_matrix_eq]
    rw [d.prodOne_eq_zero hS hbot, hbot, FinSystem.dimOf_bot_sub_eq, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (zero_le_mulLog _)
  have h9 : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (supEqGtOneNatAbs u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) h9.le
  have h6 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul h9.ne' hN.ne'] at h6
  have hK := le181 d hS h₀ entry
  rw [eq397 hq' hu] at hK
  have := mul_le_mul_of_nonneg_left h6 (FinSystem.zero_le_dimOf (M := A.M) (S.map t))
  rw [d.prodOne_eq_sub_dimOf hS hq hu]
  linarith
theorem aux214 (hS : A.Struct70 S) (hS' : A.Struct70 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [relIncl_eq_relIncl_fromCols]
  exact CardMulCard.aux214 d hS hS'
private theorem dimOf_mul_log_abs [DecidableEq ι] (hS : A.Struct70 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : AbsLeDef t (|(c : ℝ)| ^ e)) :
    FinSystem.dimOf S * Real.log |(c : ℝ)| - 2 * mulLogMul (Fintype.card κ + Fintype.card ι) ≤ d.prodOneSubDimOf S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.prodOne_mul_add_prodOne hS t l
  rw [h, LatticeSystem.Sub.pullback_smul_eq_pullback hu, LatticeSystem.Sub.pullback_one_matrix_eq, inf_bot_eq, d.prodOne_eq_zero struct_bot_sub2 (LatticeSystem.Sub.bot_sub_map_eq l),
    d.prodOne_smul_eq_prodOne hS _ (pow_ne_zero _ hc), d.prodOne_one_matrix_eq hS, LatticeSystem.Sub.map_one_matrix_eq, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.prodOne_le_dimOf_eq (struct_map_sub l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [LatticeSystem.Sub.map_eq_map_mul, h, LatticeSystem.Sub.map_smul_eq_map2 hu, LatticeSystem.Sub.map_one_matrix_eq, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem aux100 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem div_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Struct70 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    FinSystem.dimOf S * ht p - 2 * mulLogMul (2 * e + 1) ≤ d.prodOneSubDimOf S (ProjLine.eqAddOne (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [LatticeSystem.Sub.eq250 S ⊥, d.prodOne_eq_zero struct_bot_sub2 (LatticeSystem.Sub.bot_sub_map_eq _), FinSystem.dimOf_bot_sub_eq, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (zero_le_mulLog _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine dimOf_mul_log_abs d hS (Int.cast_ne_zero.2 h₂) (ProjLine.ltSub_mul_eqAdd_eq _ _ _) fun j m => ?_
    rw [ProjLine.ltSubPow]
    split_ifs with hjm
    · exact aux100 hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine dimOf_mul_log_abs d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (ProjLine.leSub_mul_eqAdd_eq _ _ _) fun j m => ?_
    rw [ProjLine.leSubPow]
    split_ifs with hjm
    · exact aux100 hle (by omega)
    · simp

end DegreeFn
end CoreLib
