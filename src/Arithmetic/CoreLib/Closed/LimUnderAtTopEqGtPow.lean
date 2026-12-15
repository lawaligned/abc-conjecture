module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
import Arithmetic.CoreLib.NSAddLeAdd.BaseUnitOneEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity NSAddLeAdd2
namespace Closed2
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

def limUnderAtTopEqGtPow (S : T.toLatticeSystem.Sub ι) (n : T.toLatticeSystem.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S

def Bounded2 (n : T.toLatticeSystem.Sub Unit) (φ : ℝ) : Prop := T.powerOf φ T.o ≤ n ∧ n ≤ T.powerOf (-φ) T.o

variable {T} {S S' : T.toLatticeSystem.Sub ι} {n n' : T.toLatticeSystem.Sub Unit}

theorem monotone_eq_gt_pow_powerOf_sub (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S := fun _ _ h =>
  le198 (inf_le_inf_left _ (powerOf_le_powerOf2 (neg_le_neg h) hS.1)) (rel_pow_powerOf_ne hS hn _)
    (rel_ne7 hS inf_le_right)

theorem tendsto_eq_gt_pow_powerOf_sub_atTop (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S) atTop (𝓝 (T.limUnderAtTopEqGtPow S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (monotone_eq_gt_pow_powerOf_sub hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (monotone_eq_gt_pow_powerOf_sub hS hn (le_max_left φ 0)).trans (pow_powerOf_sub_le hS hn (le_max_right φ 0))

private theorem tendsto_eq_gt_mul_sub_rel_powerOf (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.fn262 S - (T.rel (T.powerOf (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.limUnderAtTopEqGtPow S n)) :=
  (tendsto_eq_gt_pow_powerOf_sub_atTop hS hn).congr (pow_powerOf_sub_eq hS hn)

theorem pow_powerOf_sub_mem (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.powerOf (-φ) S ∈ T.L ι ∧ T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S =
      T.toSubUnitFintype.fn269 (n.pow ι) - T.toSubUnitFintype.fn269 (n.pow ι ⊔ T.powerOf (-φ) S) + φ * T.fn262 S := by
  have hL : n.pow ι ⊔ T.powerOf (-φ) S ∈ T.L ι :=
    (mem_iff_rel_pow ((T.C ι).sup_mem (pow_mem_pow2 (T.fintypeLe _ hn)) (T.fintypeMemPowerOf _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (pow_mem5 hn)).2 (T.rel_le_rel3 _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← eq_sub4 (pow_mem5 hn) hL, eq_sub_rel_toReal le_sup_left, T.rel_eq_rel11, pow_powerOf_sub_eq hS hn]
  ring

theorem limUnder_eq_pow_powerOf (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.powerOf (-φ) T.o) :
    T.limUnderAtTopEqGtPow S n = T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S :=
  tendsto_nhds_unique (tendsto_eq_gt_pow_powerOf_sub_atTop hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [zero_eq_zero11 hS h hψ]

theorem le_limUnder (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toLatticeSystem.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.powerOf (-φ) S) (hX : T.rel S X ≠ ∞) : T.fn248 X S ≤ T.limUnderAtTopEqGtPow S n :=
  (le198 (le_inf h₁ h₂) hX (rel_ne7 hS inf_le_right)).trans
    ((monotone_eq_gt_pow_powerOf_sub hS hn).ge_of_tendsto (tendsto_eq_gt_pow_powerOf_sub_atTop hS hn) φ)

theorem limUnder_eq_zero2 (hS : T.MemAndLe S) : T.limUnderAtTopEqGtPow S T.o = 0 := by
  rw [limUnder_eq_pow_powerOf hS mem_unit7 (φ := 0) (by rw [neg_zero, powerOf_zero_eq2 (T.fintypeLe _ mem_unit7)]), neg_zero, powerOf_zero_eq2 hS.1,
    inf_eq_right.2 hS.2.1, eq_zero89]

theorem limUnder_bot_sub_eq (hn : n ∈ T.L Unit) : T.limUnderAtTopEqGtPow (⊥ : T.toLatticeSystem.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_eq_gt_pow_powerOf_sub_atTop memAnd_bot_sub_bot_sub.1 hn) <| by
    simpa only [powerOf_bot_sub_eq_bot, inf_bot_eq, eq_zero89] using tendsto_const_nhds

theorem limUnder_pow_eq_card (hn : n ∈ T.L Unit) : T.limUnderAtTopEqGtPow (T.o.pow ι) n = Fintype.card ι * T.toSubUnitFintype.fn269 n := by
  have hN : n.pow ι ∈ T.L ι := pow_mem5 hn
  have hvol : T.toSubUnitFintype.fn269 (n.pow ι) = Fintype.card ι * T.toSubUnitFintype.fn269 n := by
    simp only [SubUnitFintype.fn269, T.rel_pow_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast, LatticeSystem.Sub.pow_unit_eq2]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.powerOf (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toSubUnitFintype.fn269 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendsto_eq_gt_pow_powerOf_sub_atTop memAnd_pow_pow.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have h8 : n.pow ι ⊓ T.powerOf (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (powerOf_mem _ (T.mem_unit ι))
  rw [eq_sub4 h8 (T.mem_unit ι), SubUnitFintype.eq_zero109, Function.comp, ← T.fintypeSubRelEqRel, ← eq_rel_toReal inf_le_left,
    eq_sub4 hN h8]
  ring

theorem limUnder_powerOf_sub_eq (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.limUnderAtTopEqGtPow S (T.powerOf (-ϑ) n) = T.limUnderAtTopEqGtPow S n + ϑ * T.fn262 S := by
  have h := ((tendsto_eq_gt_mul_sub_rel_powerOf hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.fn262 S)
  refine tendsto_nhds_unique (tendsto_eq_gt_mul_sub_rel_powerOf hS (powerOf_mem _ hn)) (h.congr fun φ => ?_)
  rw [← powerOf_pow_eq_powerOf _ (T.fintypeLe _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, powerOf_add_powerOf _ _ hS.1,
    rel_powerOf_eq _ (T.fintypeMemPowerOf _ _ hS.1) (pow_mem_pow2 (T.fintypeLe _ hn))]
  simp only [Function.comp, id]
  ring

theorem limUnder_oplus_eq_limUnder {S' : T.toLatticeSystem.Sub κ} (hS : T.MemAndLe S) (hS' : T.MemAndLe S') (hn : n ∈ T.L Unit) :
    T.limUnderAtTopEqGtPow (S.oplus S') n = T.limUnderAtTopEqGtPow S n + T.limUnderAtTopEqGtPow S' n := by
  refine tendsto_nhds_unique (tendsto_eq_gt_mul_sub_rel_powerOf (hS.oplus hS').1 hn)
    (((tendsto_eq_gt_mul_sub_rel_powerOf hS hn).add (tendsto_eq_gt_mul_sub_rel_powerOf hS' hn)).congr fun φ => ?_)
  rw [(hS.oplus hS').2, powerOf_oplus_eq_powerOf _ hS.1 hS'.1, LatticeSystem.Sub.pow_eq_pow_oplus_pow, T.rel_oplus_eq_rel,
    ENNReal.toReal_add (rel_powerOf_pow_ne3 hS hn _) (rel_powerOf_pow_ne3 hS' hn _)]
  ring

theorem limUnder_sub_limUnder_le (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.limUnderAtTopEqGtPow S n - T.limUnderAtTopEqGtPow S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_eq_gt_mul_sub_rel_powerOf hS hn).sub (tendsto_eq_gt_mul_sub_rel_powerOf hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.rel_le_rel_add_rel (T.powerOf (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (rel_powerOf_pow_ne3 hS hn _))
    (fun e => absurd e (rel_ne6 (pow_mem_pow2 (T.fintypeLe _ hn)) (pow_mem5 hn')))
  rw [T.rel_pow_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem abs_limUnder_sub_limUnder (hS : T.MemAndLe S) (hS' : T.MemAndLe S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.Bounded2 n φ) : |T.limUnderAtTopEqGtPow S' n - T.limUnderAtTopEqGtPow S n| ≤ φ * (T.fn262 S' - T.fn262 S) := by
  have hφ := zero_le49 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.powerOf (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.powerOf (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (rel_powerOf_pow_ne3 hS' hn _) (T.rel_le_rel7 ((powerOf_le_powerOf_iff _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (rel_powerOf_sub_pow hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (rel_powerOf_pow_ne3 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (le234 hS' h)))] at h₂
  rw [limUnder_eq_pow_powerOf hS hn hb.2, limUnder_eq_pow_powerOf hS' hn hb.2, pow_powerOf_sub_eq hS hn, pow_powerOf_sub_eq hS' hn, abs_le]
  constructor <;> linarith

theorem limUnder_add_limUnder_sub {S'' : T.toLatticeSystem.Sub ι} (hS : T.MemAndLe S) (hS' : T.MemAndLe S') (hS'' : T.MemAndLe S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTopEqGtPow S n + T.limUnderAtTopEqGtPow S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.limUnderAtTopEqGtPow S'' n + T.limUnderAtTopEqGtPow (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_eq_gt_mul_sub_rel_powerOf hS hn).add (tendsto_eq_gt_mul_sub_rel_powerOf hS' hn)).sub_const _)
    ((tendsto_eq_gt_mul_sub_rel_powerOf hS'' hn).add (tendsto_eq_gt_mul_sub_rel_powerOf (hS.aux41 hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have h6 := rel_ne6 (T.fintypeMemPowerOf (-φ) _ hsup) (pow_mem5 (ι := ι) hn)
  have h₁ := T.rel_le_rel_add_rel (T.powerOf (-φ) S'') (T.powerOf (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_powerOf_eq _ hS''.1 hsup] at h₁
  have h₂ := T.rel_add_rel_le_rel_add_rel (T.powerOf (-φ) S) (T.powerOf (-φ) S') (n.pow ι)
  rw [← powerOf_eq_powerOf _ hS.1 hS'.1, ← powerOf_eq_powerOf2 _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (rel_powerOf_pow_ne3 hS hn _) (rel_powerOf_pow_ne3 hS' hn _)
  rw [ENNReal.toReal_add h6 (rel_powerOf_pow_ne3 (hS.aux41 hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add14 hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin h6
  simp only
  linarith

theorem limUnder_le_limUnder_pullback (t : Matrix κ ι ℤ) {S' : T.toLatticeSystem.Sub κ} (hS : T.MemAndLe S) (hK : T.MemAndLe (S ⊓ LatticeSystem.Sub.pullback t ⊥))
    (hS' : T.MemAndLe S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTopEqGtPow S n ≤ T.limUnderAtTopEqGtPow (S ⊓ LatticeSystem.Sub.pullback t ⊥) n + T.limUnderAtTopEqGtPow S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_eq_gt_mul_sub_rel_powerOf hS hn)
    (((tendsto_eq_gt_mul_sub_rel_powerOf hK hn).add (tendsto_eq_gt_mul_sub_rel_powerOf hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have h8 : S.map t ∈ T.C κ := T.fintypeMatrixMemMapMem t S hS.1
  have h6 := rel_ne6 (T.fintypeMemPowerOf (-φ) _ h8) (pow_mem5 (ι := κ) hn)
  have h₁ := T.rel_le_rel_add_rel (T.powerOf (-φ) S') (T.powerOf (-φ) (S.map t)) (n.pow κ)
  rw [rel_powerOf_eq _ hS'.1 h8] at h₁
  have h₂ := T.rel_map_add_rel t (T.powerOf (-φ) S) (LatticeSystem.Sub.pow_map_le_pow t n)
  rw [← powerOf_map_eq_powerOf_map _ _ hS.1, ← powerOf_bot_sub_eq_bot (-φ), ← powerOf_pullback_eq_powerOf _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (rel_powerOf_pow_ne3 hS hn _) h₂
  rw [ENNReal.toReal_add h6 (rel_powerOf_pow_ne3 hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (le_pullback_bot_add t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin h6
  simp only
  linarith

theorem limUnder_map_eq_limUnder [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.MemAndLe S)
    (hn : n ∈ T.L Unit) : T.limUnderAtTopEqGtPow (S.map t) n = T.limUnderAtTopEqGtPow S n := by
  refine ((tendsto_eq_gt_pow_powerOf_sub_atTop hS hn).congr fun φ => ?_).limUnder_eq
  rw [powerOf_map_eq_powerOf_map _ _ hS.1, inf_comm (n.pow κ), ← LatticeSystem.Sub.pullback_map_eq_map, LatticeSystem.Sub.pow_pullback_eq_pow h, fn248, fn248,
    T.rel_map_eq_rel3 h, T.rel_map_eq_rel3 h, inf_comm]

theorem eq506 (x : T.toSubUnitFintype.X) : ∃ tr : ℕ → T.toSubUnitFintype.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.powerOf (-(φ : ℝ)) T.o ⊔ T.powerOf φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, trunc_one_eq_one x, tendsto_trunc_atTop x, tendsto_eq_gt_rel x⟩

theorem eq303 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.Bounded2 n φ) : ∃ x : T.toSubUnitFintype.X, x.pt.1 = n :=
  ⟨eqEq4 hn hb.1 hb.2, rfl⟩

theorem rel_one_toReal_le_dist (x x' : T.toSubUnitFintype.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := NSAddLeAdd2.rel_one_toReal_le_dist x x'

theorem dist_pow_le_mul (x x' : T.toSubUnitFintype.X) {φ : ℝ} (h : T.Bounded2 x.pt.1 φ) (h' : T.Bounded2 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  dist_pow_le_pow x x' h.1 h.2 h'.1 h'.2

end Closed2
end CoreLib
