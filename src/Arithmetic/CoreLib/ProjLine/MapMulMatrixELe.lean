module

public import Arithmetic.CoreLib.ProjLine.DimOfEqZero
public import Arithmetic.CoreLib.ProjLine.SumMulLinFactorZero
import Arithmetic.CoreLib.LatticeSystem.PullbackBotSubEqMapTop

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSAddOneAdd
open LatticeSystem.Sub FinSystem NSDegNatDegree
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem mulMatrix_add_eq_mulMatrix (p q : K[X]) (e e' : ℕ) : mulMatrix (p + q) e e' = mulMatrix p e e' + mulMatrix q e e' := by
  ext i j
  simp [mulMatrix, add_mul]

theorem mulMatrix_mul_eq_smul (c : K) (p : K[X]) (e e' : ℕ) : mulMatrix (C c * p) e e' = c • mulMatrix p e e' := by
  ext i j
  simp [mulMatrix, mul_assoc]

theorem pow_eq_one_pow (p : K × K) {d j : ℕ} (h : j ≤ d) : NSBinaryMonomialsMul.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [NSBinaryMonomialsMul.eq_sum_fin_add, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem binaryMonomials_mul_mulMatrix_eq_smul (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    binaryMonomials p e' * mulMatrix q e e' = NSBinaryMonomialsMul.val p m q • binaryMonomials p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := NSBinaryMonomialsMul.mul_eq_mul5 p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [NSBinaryMonomialsMul.eq_sum_fin_add, pow_eq_one_pow p hj] at h
  exact h

theorem pow_ne_zero3 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, NSBinaryMonomialsMul.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [pow_eq_one_pow p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [pow_eq_one_pow p le_rfl, h]⟩

theorem natDegree_le_and_eq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = linFactor g 0 * u + C c * linFactor g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := NSBinaryMonomialsMul.eq_linFactor_mul hg (NSBinaryMonomialsMul.fn181 (n + 2) p)
  rw [NSBinaryMonomialsMul.linFactor_mul_eq_sum] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (NSBinaryMonomialsMul.sum_mul_linFactor_zero g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [NSBinaryMonomialsMul.eq142 deg (NSBinaryMonomialsMul.sum_mul_linFactor_zero g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem pullback_truncMul_add_bot {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    pullback (truncMulInv g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (mulMatrix (linFactor g 0 ^ q) m (m + q)) := by
  refine pullback_bot_sub_eq_map_top ?_ fun x hx => ?_
  · ext i j
    exact congrFun (NSBinaryMonomialsMul.truncMul_add_mul_add hg q (NSBinaryMonomialsMul.pow_degree_lt2 j)) i
  · obtain ⟨f, hf, rfl⟩ := NSBinaryMonomialsMul.degree_lt_and_eq x
    obtain ⟨u, hu, rfl⟩ := NSBinaryMonomialsMul.degree_lt_and_eq_linFactor_zero_pow hg hf hx
    exact ⟨_, NSBinaryMonomialsMul.mulMatrix_mul_eq_mul _ hu _⟩

section CMFieldProperties
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem struct_iInf (h : ∀ j, LatticeSystem.Struct70 𝒰 ι (A j)) : LatticeSystem.Struct70 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ LatticeSystem.Struct70.struct_inf _ fun j _ => h j

theorem struct_iSup_sub (h : ∀ j, LatticeSystem.Struct70 𝒰 ι (A j)) : LatticeSystem.Struct70 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ LatticeSystem.Struct70.sup2 _ fun j _ => h j
end CMFieldProperties

variable {e e' e'' : ℕ}

def fn46 (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (mulMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem le150 (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (mulMatrix (X ^ i) e e') ≤ B) : fn46 A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem le176 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (mulMatrix p e e') ≤ fn46 A e' := by
  have sum : mulMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • mulMatrix (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [mulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, mulMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine map_sum_mem_le _ _ fun i hi => (map_smul_le_map _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem eq362 (A : M.Sub (Fin e)) : fn46 A e = A := by
  refine le_antisymm (le150 le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, mulMatrix_one_eq_one, LatticeSystem.Sub.map_one_matrix_eq]
  · simpa [mulMatrix_one_eq_one] using le176 (A := A) (p := 1) (e' := e) (by simp)

theorem bot_sub_fin_eq (e e' : ℕ) : fn46 (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [fn46]

theorem le230 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : fn46 A e' ≤ fn46 B e' :=
  iSup_mono fun _ => map_le_map2 _ h

theorem le200 {a : fn2 M} (ha : a.MapEqAddLe) (he : e ≤ e') : fn46 (a e) e' ≤ a e' :=
  le150 he fun i hi => map_mulMatrix_le ha fun j hj => by rw [natDegree_X_pow]; omega

theorem map_mulMatrix_e''_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (fn46 A e').map (mulMatrix q e' e'') ≤ fn46 A e'' := by
  refine map_le_iff_le_pullback.2 (le150 he fun i hi => map_le_iff_le_pullback.1 ?_)
  rw [map_eq_map_mul, mulMatrix_mul_mulMatrix_eq q (by simpa using hi)]
  exact le176 (by have := mul_pow_natDegree_le q i; omega)

theorem e''_le_e'' (he : e ≤ e') (h6 : e' ≤ e'') : fn46 A e'' ≤ fn46 (fn46 A e') e'' := by
  refine le150 (he.trans h6) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← mulMatrix_mul_mulMatrix_eq _ (e' := e') (by simpa using ha), ← map_eq_map_mul]
  exact (map_le_map2 _ (le176 (by simpa using ha))).trans (le176 (by simpa using hb))

theorem map_binaryMonomials_eq_map {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (fn46 A e').map (binaryMonomials p e') = A.map (binaryMonomials p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine map_le_iff_le_pullback.2 (le150 he fun i hi => map_le_iff_le_pullback.1 ?_)
    rw [map_eq_map_mul, binaryMonomials_mul_mulMatrix_eq_smul p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact map_smul_le_map _ _ _
  · obtain ⟨j, hj, val⟩ := pow_ne_zero3 hp m
    rw [← map_smul_eq_map2 val.isUnit, ← binaryMonomials_mul_mulMatrix_eq_smul p (by simpa using hj) rfl, ← map_eq_map_mul]
    exact map_le_map2 _ (le176 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem add_one_le_add (j : ℕ) : fn46 A (e + j + 1) ≤
    (fn46 A (e + j)).map (eqAddOne (g 0 0) (g 0 1) (e + j)) ⊔ A.map (mulMatrix (linFactor g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine le150 (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := natDegree_le_and_eq hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, mulMatrix_add_eq_mulMatrix, mulMatrix_mul_eq_smul]
  refine (map_add_le_map _ _ _).trans (sup_le_sup ?_ (map_smul_le_map _ _ _))
  rw [← mulMatrix_mul_mulMatrix_eq _ (e' := e + j) (by omega), ← map_eq_map_mul, eqAdd_eq_mulMatrix_mul]
  exact map_le_map2 _ (le176 (by omega))

theorem pullback_mulMatrix_linFactor_one (n : ℕ) :
    pullback (mulMatrix (linFactor g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (eqAddOne (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (eqAddOne (g 0 0) (g 0 1) e) := by
  have hp : subZeroOne g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (eqAddOne (g 0 0) (g 0 1) d) = pullback (binaryMonomials (subZeroOne g) (d + 1)) ⊥ := fun d => by
    rw [pullback_eq_tov747052_binaryMonomials hp, subZeroOne, neg_neg]
  have val : NSBinaryMonomialsMul.val (subZeroOne g) n (linFactor g 1 ^ n) ≠ 0 := by
    rw [NSBinaryMonomialsMul.linFactor_pow_eq_zero]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [subZeroOne] at h
    linear_combination h
  rw [ker, ker, pullback_eq_pullback_mul, binaryMonomials_mul_mulMatrix_eq_smul _ (NSBinaryMonomialsMul.linFactor_pow_natDegree_le g 1 n) (by omega),
    pullback_smul_eq_pullback val.isUnit]

theorem add_one_add_map {a : fn2 M} (ha : a.MapEqAddLe) (sat : DegNatDegreeLe a (linFactor g 1) 1) (e j : ℕ) :
    fn46 (a e) (e + j + 1) ⊓ (a (e + j)).map (eqAddOne (g 0 0) (g 0 1) (e + j)) ≤
      (fn46 (a e) (e + j)).map (eqAddOne (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := map_le_map2 (eqAddOne (g 0 0) (g 0 1) (e + j)) (le200 ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (add_one_le_add hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [eq250 (a 0) ⊥, LatticeSystem.Sub.bot_sub_map_eq, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := NSBinaryMonomialsMul.linFactor_pow_natDegree_le g 1
  have subERealTheorem := NSBinaryMonomialsMul.linFactor_natDegree_le_one g 0
  have x2 := NSBinaryMonomialsMul.linFactor_natDegree_le_one g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (eqAddOne (g 0 0) (g 0 1) d)).1 := by
    have := pullback_mulMatrix_linFactor_one (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (mem_pullback_one_iff_actOn_mem_one.2 ⟨f₁, mem_top_sub_one _, e₁⟩)
  have comm : mulMatrix (linFactor g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * eqAddOne (g 0 0) (g 0 1) d =
      eqAddOne (g 0 0) (g 0 1) (d + 1 + j) * mulMatrix (linFactor g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [eqAdd_eq_mulMatrix_mul, eqAdd_eq_mulMatrix_mul, mulMatrix_mul_mulMatrix_eq _ (by have := natDegree_le_one (g 0 0) (g 0 1); omega),
      mulMatrix_mul_mulMatrix_eq _ (by have := deg (j + 1); omega), mul_comm]
  rw [actOn_eq_actOn_mul, comm, ← actOn_eq_actOn_mul] at e₁ ⊢
  have e₂ : f₁ = actOn M.W (mulMatrix (linFactor g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (mem_bot_sub_one_iff_eq_zero.1 ((NSAbsOneZero.pullback_eqAdd_bot_sub hl _).le (mem_pullback_one_iff_actOn_mem_one.2 (mem_bot_sub_one_iff_eq_zero.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (mem_pullback_one_iff_actOn_mem_one.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← mulMatrix_mul_mulMatrix_eq _ (e' := d + 1) (by omega), ← actOn_eq_actOn_mul]
  exact le176 (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end NSAddOneAdd
end ProjLine
end CoreLib
