module

public import Arithmetic.CoreLib.ModP.StepLeStep
public import Arithmetic.CoreLib.ModP.MapEndLeSub
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace CoreLib.JetTheory.NSActOnBinary
open ProjLine FinSystem MetricCone CoreLib.ModP CoreLib.ModP.NSMapEndLe
variable {K : Type} [Field K] {M : FinSystem.{0} K} (G : ImpIdemMulEqNe M)

theorem aux_eq_gt_sum {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.aux43 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.aux43 (c j) := G.eq309 fun i => by
  simp only [G.aux_mul_eq_smul, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem aux_eq_gt_zero : G.aux43 (fun _ => 0) = 0 := G.eq309 fun i => by rw [G.aux_mul_eq_smul, zero_smul, zero_mul]

theorem mapEnd_aux_le_mapEnd {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : mapEndTopDef (G.aux43 c) ≤ mapEndTopDef (G.prOf s) := by
  rw [mapEnd_le_mapEnd_iff (G.prOf_mul_prOf_eq_prOf s), ImpIdemMulEqNe.prOf, ← G.aux_mul_eq_aux_mul_aux]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem aux_one_mem_oneComap {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.aux43 c).1 v ∈ oneComapEqGt (G.iSupGeDef i) := by
  rw [G.iSup_eq_mapEnd_prOf]
  exact mapEnd_aux_le_mapEnd G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem aux_one_mem_oneComap_ltLt {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.aux43 c).1 v ∈ oneComapEqGt (G.ltLt i) := by
  rw [G.ltLt_eq_mapEnd_prOf]
  exact mapEnd_aux_le_mapEnd G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem aux_one_eq_aux {s : Set ℤ} {v : M.W} (fn94 : (G.prOf s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.aux43 c).1 v = (G.aux43 c').1 v := by
  have : G.aux43 c * G.prOf s = G.aux43 c' * G.prOf s := by
    rw [ImpIdemMulEqNe.prOf, ← G.aux_mul_eq_aux_mul_aux, ← G.aux_mul_eq_aux_mul_aux]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.aux43 c).1 ((G.prOf s).1 v) = (G.aux43 c').1 ((G.prOf s).1 v) at this
  rwa [fn94] at this

theorem mulAdd_sub_one_add_one_add_one (b : ℤ) (n : ℕ) :
    mulAddModP K (-1) (b + 1) (n + 1) = mulAddModP K (-1) b n + mulAddModP K (-1) b (n + 1) := by
  funext i
  simp only [mulAddModP, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem mapEnd_aux_mulAdd_sub {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, MapEndLeSub P n (G.aux43 (mulAddModP K (-1) (-1) n))) (R n : ℕ) : MapEndLeSub P n (G.aux43 (mulAddModP K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact mapEnd_aux_mulAdd_sub_one_zero G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [mulAdd_zero_eq_one, G.aux_one_eq_one2]; exact MapEndLeSub.one_one
    | succ n =>
      rw [Nat.cast_succ, mulAdd_sub_one_add_one_add_one, G.aux_add_eq_aux2]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def fn261 : M.F := G.eqEq14.aux30 (-(1 / 2))
def auxOneDiv : M.F := G.w'.aux30 (1 / 2)

theorem step_eq_iSup (a : ℝ) : (fn261 G).step a = G.iSupGeDef ⌈a⌉ := by
  rw [fn261, RFiltration.aux_step_eq_step_sub, G.step_eq_iSup_sub]
  congr 2
  ring

theorem auxOne_step_eq_ltLt (a : ℝ) : (auxOneDiv G).step a = G.ltLt (1 - ⌈a⌉) := by
  rw [auxOneDiv, RFiltration.aux_step_eq_step_sub, G.step_eq_ltLt_sub, show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem average_add_auxOne_average : (fn261 G).average + (auxOneDiv G).average = 0 := by
  rw [fn261, auxOneDiv, RFiltration.aux_average_eq_average, RFiltration.aux_average_eq_average, G.opposite_eqEq.average]
  ring

theorem isCompl_step_step_one (R : ℕ) (m : ℤ) : IsCompl ((fn54 R (fn261 G)).step m) ((fn54 R (auxOneDiv G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, step_eq_step9, step_eq_step9]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), step_eq_iSup, auxOne_step_eq_ltLt,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.isCompl5 m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def fn225 (b : M.F) (R : ℕ) : Pred8 M :=
  ⟨fn54 R (fn261 G), fn54 R (auxOneDiv G), fn54 R b, R, integralIn10 _ _, integralIn10 _ _, integralIn10 _ _,
    isCompl_step_step_one G R⟩

theorem struct_le (T : Pred8 M) (e : ℕ) : Struct38 T.A T.A' T.P e T.R ≤ T.eq27.fn138 e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := mem_struct_one_iff.1 hf
  refine FinSystem.mem_iInf_one_iff.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => (h₀ j).1, ?_⟩
    change actOn M.W (linFactorZeroPow 1 e) f = f
    rw [linFactor_one_matrix_fin_eq_one, actOn_one_matrix_eq2]
  · refine ⟨fun j => f j.rev, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (Pred8.actOn_linFactor_one_eq e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨actOn M.W (defFieldMatrix K e) f, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [Pred8.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change actOn M.W (linFactorZeroPow (Pred8.fn6 K 2) e) _ = f
      rw [actOn_eq_actOn_mul, mul_eq_one_comm.1 (Pred8.defField_mul_linFactor_eq e), actOn_one_matrix_eq2]

def fn30 (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem eq_sub_one_pow (h : H ∈ Set.Icc (-R : ℤ) R) : fn30 K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem coeff_eq_zero7 {i : ℕ} (h : H < R - i) : (fn30 K R m H).coeff i = 0 := by
  rw [fn30]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem coeff_eq_zero5 {i : ℕ} (h : (R + m : ℤ) - i < H) : (fn30 K R m H).coeff i = 0 := by
  rw [fn30]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem degree_lt_mul_add : (fn30 K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeff_eq_zero5 (by have := hH.1; omega)
  · rw [fn30, ite_eq_right hH, coeff_zero]

theorem taylor_one_coeff_eq (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (fn30 K R m H)).coeff j =
    if m ≤ j then mulAddModP K (-1) R (j - m) H else 0 := by
  rw [eq_sub_one_pow h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, mulAddModP,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem eval_eq_sub_one (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (fn30 K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [eq_sub_one_pow h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def eq19 (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.aux43 fun H => (fn30 K R m H).coeff i).1 v

theorem sum_fin_mul_add_one_pow_coeff (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • eq19 G R m v i =
      (G.aux43 fun H => (T (fn30 K R m H)).coeff r).1 v := by
  simp only [← ExistsFinFintypeEq.sum_fin_pow_coeff T degree_lt_mul_add r]
  rw [aux_eq_gt_sum]
  simp [eq19]

variable {b : M.F} {v : M.W}

theorem mem_struct_mul_add (low : ∀ n, MapEndLeSub (fun l : ℤ => b.step l) n (G.aux43 (mulAddModP K (-1) (-1) n)))
    (fn94 : (G.prOf (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ oneComapEqGt (b.step (R - m : ℤ))) :
    eq19 G R m v ∈ (Struct38 (fn225 G b R).A (fn225 G b R).A' (fn225 G b R).P (2 * R + m + 1) R).1 := by
  refine mem_struct_one_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine oneComap_le_oneComap ?_ (aux_one_mem_oneComap G (i := R - (i : ℕ)) (fun H => coeff_eq_zero7) v)
    have := step_le_step5 (R := R) (fn261 G) (m := R - (i : ℕ)) (by omega)
    rwa [step_eq_iSup, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine oneComap_le_oneComap ?_ (aux_one_mem_oneComap_ltLt G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => coeff_eq_zero5 (by have := i.2; omega)) v)
    have := step_le_step5 (R := R) (auxOneDiv G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [auxOne_step_eq_ltLt, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have h6 := sum_fin_mul_add_one_pow_coeff G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at h6
    rw [co, h6, aux_one_eq_aux G fn94 fun H hH => taylor_one_coeff_eq hH j]
    refine oneComap_le_oneComap (step_le_step5 b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := mapEnd_aux_mulAdd_sub G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [aux_eq_gt_zero]
      exact zero_mem _

theorem actOn_binaryMonomials_one_eq (fn94 : (G.prOf (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    actOn M.W (binaryMonomials (t, 1) _) (eq19 G R m v) () = ((t - 1) ^ m * t ^ R) • (G.aux43 fun H => t⁻¹ ^ H).1 v := by
  have := sum_fin_mul_add_one_pow_coeff G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [actOn_eq_sum_smul, binaryMonomials, one_pow, mul_one]
  rw [this, aux_one_eq_aux G fn94 (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => eval_eq_sub_one hH ht,
    G.aux_smul_eq_smul]
  rfl

theorem aux_eq_gt_inv [Infinite K] (low : ∀ n, MapEndLeSub (fun l : ℤ => b.step l) n (G.aux43 (mulAddModP K (-1) (-1) n)))
    (fn94 : (G.prOf (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ oneComapEqGt (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.aux43 fun H => t⁻¹ ^ H).1 v ∈ oneComapEqGt (((fn225 G b R).eq27.eqGtTheoremPred.eq20 (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (fn225 G b R).eq27.Pred49 (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [Data2.mulSum, Pred8.eq27, Pred8.fn6, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (fn225 G b R).eq27.fn248 (R - m : ℤ) = 2 * R + m + 1 := by
    rw [Data2.fn248, Pred8.eqAdd_eq_mul2, Int.ceil_intCast, show (fn225 G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [Data2.eq502 _ off, Data2.step_eq_map_binaryMonomials _ off, idx, ← Submodule.smul_mem_iff _ unit, ← actOn_binaryMonomials_one_eq G fn94 h₀]
  exact ⟨_, struct_le (fn225 G b R) _ (mem_struct_mul_add G low fn94 hb), rfl⟩

end CoreLib.JetTheory.NSActOnBinary
