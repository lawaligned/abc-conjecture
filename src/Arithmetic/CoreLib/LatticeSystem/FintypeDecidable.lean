module

public import Arithmetic.CoreLib.Closed.AlongUnitEqGtOneEq
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_smul7 [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem mem_smul_one_iff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, mem_map_one_iff_exists_mem_one, smul_eq_smul40, actOn_one_matrix_eq2]
theorem smul_smul2 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := mem_smul_one_iff.1 hy
  e ▸ S.1.smul_mem q hx
theorem smul_eq_smul8 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := map3 _ S S'
theorem smul_one_eq2 (S : M.Sub ι) : S.smul 1 = S := by classical rw [smul_eq_smul7, one_smul, map_one_matrix_eq]
theorem smul_mul_eq_smul (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [smul_eq_smul7, map_eq_map_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem map_smul_eq_smul (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [smul_eq_smul7, map_eq_map_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem oplus_smul_eq_smul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.oplus B).smul q = (S.smul q).oplus (B.smul q) := by
  classical
  rw [smul_eq_smul7, smul_eq_smul7, smul_eq_smul7, ← oplus_map_fromBlocks_zero, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem pow_smul_eq_smul (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine eq213 fun y => ?_
  simp only [mem_smul_one_iff, mem_one_iff_eq_gt_mem]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem pullback_smul_eq_smul [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ pullback (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.pullback t).smul q = S.smul q ⊓ (B.smul q).pullback t := by
  refine eq213 fun y => ?_
  simp only [mem_smul_one_iff, mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : actOn M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ mem_one_iff_mem_one_and_mem.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, mem_pullback_one_iff_actOn_mem_one.2 (mem_bot_sub_one_iff_eq_zero.2 (by
        rw [smul_eq_smul40, actOn_one_matrix_eq2, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (mem_bot_sub_one_iff_eq_zero.1 this) ▸ hb⟩, rfl⟩
theorem le_smul {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => mem_one_iff_exists_mem_one_exists.2
    ⟨_, mem_smul_one_iff.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, mem_smul_one_iff.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end LatticeSystem.Sub

namespace Closed2
open LatticeSystem.Sub
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem smul_mem4 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.fintypeMatrixMemMapMem _ S hS
theorem powerOf_smul_eq_powerOf (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.powerOf t (S.smul q) = (T.powerOf t S).smul q := powerOf_map_eq_powerOf_map t _ hS

variable (T q t) in
structure Struct55 (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.powerOf t S

namespace Struct55
theorem powerOf (h : T.Struct55 q t S) (s : ℝ) : T.Struct55 q t (T.powerOf s S) :=
  ⟨T.fintypeMemPowerOf s S h.mem, by rw [← powerOf_smul_eq_powerOf s q h.mem, h.eq, ← powerOf_add_powerOf _ _ h.mem, ← powerOf_add_powerOf _ _ h.mem, add_comm]⟩
theorem aux20 (h : T.Struct55 q t S) (h' : T.Struct55 q t S') : T.Struct55 q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [smul_eq_smul8, h.eq, h'.eq, powerOf_eq_powerOf t h.mem h'.mem]⟩
theorem map (h : T.Struct55 q t S) (g : Matrix κ ι ℤ) : T.Struct55 q t (S.map g) :=
  ⟨T.fintypeMatrixMemMapMem g S h.mem, by rw [map_smul_eq_smul, h.eq, powerOf_map_eq_powerOf_map t g h.mem]⟩
theorem oplus (h : T.Struct55 q t S) {B : T.Sub κ} (h' : T.Struct55 q t B) : T.Struct55 q t (S.oplus B) :=
  ⟨T.fintypeMemOplus S h.mem B h'.mem, by rw [oplus_smul_eq_smul, h.eq, h'.eq, powerOf_oplus_eq_powerOf t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.Struct55 q t U) (ι : Type) [Fintype ι] : T.Struct55 q t (U.pow ι) :=
  ⟨pow_mem_pow2 h.mem, by rw [LatticeSystem.Sub.pow_smul_eq_smul, h.eq, powerOf_pow_eq_powerOf t h.mem]⟩

variable (ho : T.Struct55 q t T.o)
include ho
theorem pullback_smul_one_matrix_bot_eq_bot [DecidableEq ι] (h : T.Struct55 q t S) : S ⊓ pullback (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le272 (T.field52 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).powerOf φ
  have hS := h.aux20 hB
  have e := T.rel_eq_rel_map (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.powerOf φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_smul7, ← smul_eq_smul7, hB.eq, hS.eq, rel_powerOf_eq t hS.mem hB.mem] at e
  have fin := rel_ne3 (window_mem3 φ h.mem) (powerOf_mem φ (T.mem_unit ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem field52 (h : T.Struct55 q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.Struct55 q t B) :
    T.Struct55 q t (S ⊓ B.pullback g) := by
  classical
  exact ⟨T.field52 g S h.mem B h'.mem, by
    rw [pullback_smul_eq_smul g (ho.pullback_smul_one_matrix_bot_eq_bot ((h.map g).aux20 h')), h.eq, h'.eq, powerOf_pullback_eq_powerOf t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.Struct55 q t (U a)) (e : AbsGenUnit ℤ A ι) :
    T.Struct55 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | oplus _ _ ih ih' => exact ih.oplus ih'
  | map g _ _ ih => exact ih.map g
  | fn60 g _ _ ih ih' => exact ho.field52 ih g ih'
theorem struct10 {A : Type} {U : A → T.Sub Unit} (gen : T.toSubUnitFintype.GeneralPosition U) (hU : ∀ a, T.Struct55 q t (U a))
    (hS : S ∈ T.L ι) : T.Struct55 q t S := by
  have hC := T.fintypeLe ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.le127 fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.rel_le_rel_add_rel _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.rel_le_rel6 _ _ _
  · rw [hE.eq, rel_powerOf_eq t hE.mem hC]
  · rw [hE.eq, rel_powerOf_eq t hC hE.mem]
  · exact T.rel_le_rel6 _ _ _
theorem struct32 {A : Type} {U : A → T.Sub Unit} (gen : T.toSubUnitFintype.GeneralPosition U) (hU : ∀ a, T.Struct55 q t (U a))
    (hS : S ∈ T.C ι) : T.Struct55 q t S := by
  have hw : ∀ φ, (T.window φ S).smul q = T.powerOf t (T.window φ S) := fun φ => (ho.struct10 gen hU (window_mem3 φ hS)).eq
  have hq := smul_mem4 q hS
  have ht := T.fintypeMemPowerOf t S hS
  refine ⟨hS, le_antisymm (le272 hq ht fun φ => ?_) (le272 ht hq fun φ => ?_)⟩
  · rw [window, T.powerOfEq t φ S hS, ← window, ← hw]
    exact map_le_map2 _ (le_window _ S)
  · refine ((powerOf_le_powerOf_iff t hS (window_mem2 φ hS)).2 (le_window φ S)).trans ?_
    rw [← hw, window, smul_eq_smul8]
    exact sup_le_sup_left (smul_smul2 _ _) _
end Struct55

theorem tendsto_eq_gt_rel_powerOf_pow_atTop (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.powerOf k S) (T.powerOf φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (window_mem3 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, powerOf_add_powerOf _ _ mem54, rel_powerOf_eq _ hS (T.fintypeMemPowerOf _ _ mem54)]
  simpa using T.rel_le_rel7 (le_window 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.powerOf 1 S)
include h
theorem smul_pow_eq_powerOf (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.powerOf k S := by
  induction k with
  | zero => rw [pow_zero, LatticeSystem.Sub.smul_one_eq2, Nat.cast_zero, powerOf_zero_eq2 hS]
  | succ k ih => rw [pow_succ', LatticeSystem.Sub.smul_mul_eq_smul, ih, h _ (T.fintypeMemPowerOf _ S hS), ← powerOf_add_powerOf _ _ hS, Nat.cast_succ, add_comm]
theorem smul_eq3 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_smul2 q S) (le272 hS (smul_mem4 q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_eq_gt_rel_powerOf_pow_atTop hS φ) fun k => ?_
  have e := le_smul (hq.pow_right (n := k)) S
  rw [smul_pow_eq_powerOf h hS] at e
  refine (T.rel_le_rel7 e _).trans ((T.rel_le_rel_add_rel2 _ _ _ _).trans ?_)
  rw [T.rel_eq_zero2, zero_add]
theorem fintypeDecidable8 (hℓ : ℓ.Prime) : T.FintypeDecidableEqMem ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← smul_eq_smul7, ← smul_pow_eq_powerOf h hS]
  nth_rw 1 [e]
  rw [LatticeSystem.Sub.smul_mul_eq_smul, smul_eq3 h hq' hS]
end Prime
end Closed2

end CoreLib
