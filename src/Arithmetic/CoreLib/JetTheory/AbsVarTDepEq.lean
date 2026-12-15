module

public import Arithmetic.CoreLib.JetTheory.MulRealAbsZeroVarT

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAbsZeroZero
open FinSystem LatticeSystem

section LatticeSystemStrictFintypeSubRel
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem galoisConnection_oneMap_sub_imp (t : Matrix κ ι M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') :
    GaloisConnection (Sub.oneMapEqGt t : M.Sub ι → M.Sub κ) (Sub.oneComapEqGtDefCarrierEq t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem dimOf_mapEnd_sub_add (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') {A F : M.Sub ι} (h : F ≤ Sub.oneComapCompLeft f ⊥) :
    dimOf (A.mapEnd f : M.Sub ι) + dimOf F ≤ dimOf (A ⊔ F) := by
  rw [dimOf_eq_dimOf_mapEnd_sub_add_dimOf f (A ⊔ F)]
  exact add_le_add (strictMono_dimOf_sub_imp.monotone ((Sub.galoisConnection_mapEnd_eq_oneComap f).monotone_l le_sup_left))
    (strictMono_dimOf_sub_imp.monotone (le_inf le_sup_right h))

theorem dimOf_oneMap_sub_dimOf (t : Matrix κ ι M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) (B : M.Sub κ) :
    dimOf (A.oneMapEqGt t ⊔ B : M.Sub κ) - dimOf B = dimOf A - dimOf (A ⊓ B.oneComapEqGtDefCarrierEq t) := by
  have h := congrArg ENNReal.toReal (M.rel_oneMap_eq_rel_oneComap t A B)
  rw [rel_toReal_eq_rel, rel_toReal_eq_rel, ModularVal.rel, ModularVal.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem mapEnd_le_pow_oneMap (t : Matrix Unit ι M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (U : M.Sub Unit) (i : ι) :
    U.mapEnd (t () i) ≤ (U.pow ι).oneMapEqGt t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.mem_one_iff_eq_gt_mem.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [eqGt_eq_sum_one, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end LatticeSystemStrictFintypeSubRel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : Struct47 dep) (t : Jet.VarT dep → ℕ)

theorem mapEnd_eq_mapEnd_mul (f : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') :
    (S.fn237 t).mapEnd f = Sub.mapEnd (f * S.m.a.G.prOf (S.def6 t)) ⊤ := (Sub.mapEnd_mul_eq_mapEnd _ _ _).symm

theorem dimOf_sub_dimOf_botEq_le_dimOf_mapEnd {a : Jet.Mon dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.defVarTDep) :
    dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq) ≤
      dimOf (((S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))).mapEnd (S.m.a.G.prOf (S.def6 (t + a)))) := by
  rw [← Sub.mapEnd_mul_eq_mapEnd, mapEnd_eq_mapEnd_mul, S.prOf_def_add_mul_monomial_one_mul, ← mapEnd_eq_mapEnd_mul]
  have h₁ := dimOf_eq_dimOf_mapEnd_sub_add_dimOf (S.h.μ (MvPolynomial.monomial a 1)) (S.fn237 t)
  have h₂ := strictMono_dimOf_sub_imp.monotone (inf_le_inf_left (S.fn237 t) (S.oneComap_monomial_one_bot h))
  linarith

theorem card_mul_dimOf_sub (𝒜 : Finset (Jet.Mon dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.defVarTDep) :
    𝒜.card * (dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq)) ≤
      dimOf (𝒜.sup fun a => (S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (Jet.affineHeight2 (dep := dep) S.p) with
  | empty => simp [dimOf_bot_sub_eq]
  | insert a s struct3 h6 ih =>
    have kill : (s.sup fun a' => (S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.oneComapCompLeft (S.m.a.G.prOf (S.def6 (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.galoisConnection_mapEnd_eq_oneComap _ _ _).1 <| by
      rw [← Sub.mapEnd_mul_eq_mapEnd, mapEnd_eq_mapEnd_mul, S.prOf_def_add_mul (ne_of_mem_of_not_mem ha' struct3) (h6 a' ha'), Sub.mapEnd_zero_eq_bot]
    have h₁ := dimOf_mapEnd_sub_add (A := (S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := dimOf_sub_dimOf_botEq_le_dimOf_mapEnd S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem struct3, Nat.cast_succ]
    linarith

theorem mapEnd_monomial_one_le (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : Jet.Mon dep}
    (ha : Jet.weightEqGt S.p 1 a < S.P.N - 4 * Fintype.card (Jet.VarT dep) * S.P.Δ) :
    (S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.aux36 {d | ∑ β, S.relDim d β < S.P.N - 2 * Fintype.card (Jet.VarT dep)} := by
  refine (S.mapEnd_monomial_one_le_aux_abs_exists a t).trans (S.m.a.G.aux_le_aux ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.relDim d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.mem_def_iff_div.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (one_le_pow_one2 S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← weightEq_one_eq_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (Jet.VarT dep) : ℝ) * 8 ≤ Fintype.card (Jet.VarT dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.le235 (Nat.cast_nonneg _)
  have h6 : (0 : ℝ) ≤ Fintype.card (Jet.VarT dep) := Nat.cast_nonneg _
  show ∑ β, S.relDim d β < _
  linarith

theorem abs_varT_dep_eq (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (Jet.VarT dep) * S.P.Δ)).ncard *
        (dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq)) + dimOf (S.m.lift (S.X.Alg S.P)) ≤
      dimOf (((S.fn237 t).pow _).oneMapEqGt S.fn247 ⊔ S.m.lift (S.X.Alg S.P) : S.m.N.Sub Unit) := by
  have fin := abs_finite (one_le_pow_one2 S) 0 0 (S.P.N - 4 * Fintype.card (Jet.VarT dep) * S.P.Δ)
  have eqGt8 : 0 ≤ 4 * Fintype.card (Jet.VarT dep) * S.P.Δ := by have := S.le235; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.defVarTDep := fun a ha β => by
    have h₁ := (zero_le_and_le _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (one_le_pow_one2 S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (Jet.VarT dep) * S.P.Δ ≤ S.defVarTDep := (sub_le_self _ eqGt8).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (one_le_pow_one2 S β)))
  have lead := card_mul_dimOf_sub S t _ small
  set F := fin.toFinset.sup fun a => (S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.fn237 t).pow _).oneMapEqGt S.fn247 := Finset.sup_le fun a ha =>
    mapEnd_le_pow_oneMap S.fn247 _ ⟨a, (mem_abs_varT_dep_eq_gt_pow.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have imp2 := Finset.sup_le fun a ha => mapEnd_monomial_one_le S t ht (mem_abs_varT_dep_eq_gt_pow.1 (fin.mem_toFinset.1 ha))
  have field16 : F ⊓ S.m.lift (S.X.Alg S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf imp2 S.lift_alg_le_aux).trans ?_
    rw [← Eq6.aux_inter_eq_aux, ← S.m.a.G.aux_empty_eq_bot]
    exact S.m.a.G.aux_le_aux fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := dimOf_add_dimOf_eq_dimOf_add_dimOf F (S.m.lift (S.X.Alg S.P))
  have mono := strictMono_dimOf_sub_imp.monotone (sup_le_sup_right inside (S.m.lift (S.X.Alg S.P)))
  rw [field16, dimOf_bot_sub_eq] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end CoreLib.JetTheory.TransferProp.NSAbsZeroZero
