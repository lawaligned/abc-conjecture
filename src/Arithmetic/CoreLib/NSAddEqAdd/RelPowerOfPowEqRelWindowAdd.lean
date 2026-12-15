module

public import Arithmetic.CoreLib.Closed.PowerOfZeroEq
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRelAdd
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel
import Arithmetic.CoreLib.TendstoEqGtDiv

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAddEqAdd2
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem powerOf_pow_mem3 (φ : ℝ) : T.powerOf φ (T.o.pow ι) ∈ T.C ι := T.fintypeMemPowerOf φ _ mem54

theorem powerOf_pow_eq_powerOf_pow (s t : ℝ) : T.powerOf s (T.powerOf t (T.o.pow ι)) = T.powerOf (s + t) (T.o.pow ι) := (powerOf_add_powerOf s t mem54).symm

theorem rel_pow_powerOf_pow {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.powerOf φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_powerOf_eq (-φ) mem54 (powerOf_pow_mem3 φ), powerOf_pow_eq_powerOf_pow, neg_add_cancel, powerOf_zero_eq2 mem54,
    T.fintypePowerOfOne (-φ) ⟨_, T.mem_unit ι⟩, neg_neg]
  exact (T.fintypeZeroLe φ ι h).2

theorem rel_powerOf_pow_le (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.powerOf φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_le_rel7 ho _).trans (rel_pow_powerOf_pow h).le

theorem rel_powerOf_pow_ne (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.powerOf φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_powerOf_pow_le ho h)

theorem ofReal_eq_rel (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.fn87 S φ) = T.rel S (T.powerOf φ (T.o.pow ι)) := ENNReal.ofReal_toReal (rel_powerOf_pow_ne ho h)

theorem zero_le63 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.fn87 S φ := ENNReal.toReal_nonneg

theorem le258 (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.fn87 S φ ≤ T.fn87 S' φ :=
  ENNReal.toReal_mono (rel_powerOf_pow_ne ho h) (T.rel_le_rel7 le _)

theorem rel_powerOf_pow_eq_rel_window_add (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.powerOf φ (T.o.pow ι)) = T.rel S (T.window φ B) + T.rel B (T.powerOf φ (T.o.pow ι)) := by
  rw [← T.rel_eq_rel8 S, T.rel_add (le_sup_right : _ ≤ T.window φ B) (sup_le_sup_right le _), window, T.rel_eq_rel8,
    sup_comm S, T.rel_eq_rel6 le_sup_right]

def fn271 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.powerOf φ (T.o.pow ι)) (T.powerOf (φ + ϑ) (T.o.pow ι))

theorem rel_powerOf_add_pow (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.powerOf (φ + ϑ) (T.o.pow ι)) = T.rel S (T.powerOf φ (T.o.pow ι)) + fn271 S φ ϑ := by
  have le : T.powerOf (φ + ϑ) (T.o.pow ι) ≤ T.powerOf φ (T.o.pow ι) := powerOf_le_powerOf2 (le_add_of_nonneg_right h) mem54
  rw [← T.fintypeSubRelEqRel, T.rel_add (inf_le_inf_left S le) inf_le_left, T.fintypeSubRelEqRel, fn271]
  congr 1
  exact T.rel_eq_rel9 (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem le_ofReal_mul_card (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : fn271 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.rel_le_rel7 inf_le_right _).trans_eq ?_
  rw [← powerOf_pow_eq_powerOf_pow, rel_powerOf_eq φ mem54 (powerOf_pow_mem3 ϑ), rel_pow_powerOf_pow h]

theorem ne11 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : fn271 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_ofReal_mul_card S φ h)

theorem add_sub_eq_toReal (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (h6 : 0 ≤ ϑ) :
    T.fn87 S (φ + ϑ) - T.fn87 S φ = (fn271 S φ ϑ).toReal := by
  rw [fn87, rel_powerOf_add_pow S φ h6, ENNReal.toReal_add (rel_powerOf_pow_ne ho hφ) (ne11 S φ h6), fn87,
    add_sub_cancel_left]

theorem le_add19 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : fn271 S φ ϑ ≤ fn271 S (δ + φ) ϑ := by
  rw [fn271, fn271, ← rel_powerOf_eq δ ((T.C ι).inf_mem hS (powerOf_pow_mem3 φ)) (powerOf_pow_mem3 _), powerOf_eq_powerOf2 δ hS (powerOf_pow_mem3 φ),
    powerOf_pow_eq_powerOf_pow, powerOf_pow_eq_powerOf_pow, add_assoc]
  exact T.rel_le_rel7 (inf_le_inf_right _ (T.zeroLeImpFintypeMem δ hδ S hS)) _

theorem eq_rel_pow_powerOf (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    fn271 S φ ϑ = T.rel (T.o.pow ι ⊓ T.powerOf (-φ) S) (T.powerOf ϑ (T.o.pow ι)) := by
  have hφ := T.fintypeMemPowerOf (-φ) S hS
  rw [← rel_powerOf_eq φ ((T.C ι).inf_mem mem54 hφ) (powerOf_pow_mem3 _), powerOf_eq_powerOf2 φ mem54 hφ, ← powerOf_add_powerOf _ _ hS,
    add_neg_cancel, powerOf_zero_eq2 hS, powerOf_pow_eq_powerOf_pow, inf_comm, fn271]

theorem continuousOn_ici_zero (ho : S ≤ T.o.pow ι) : ContinuousOn (T.fn87 S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := add_sub_eq_toReal ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := fn271 S x (y - x))]
  · have := add_sub_eq_toReal ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (le_ofReal_mul_card S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convexOn (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.fn87 S) := by
  refine convexOn_ici_zero (continuousOn_ici_zero ho) fun c h h₀ hc => ?_
  have h₁ := add_sub_eq_toReal ho hc h₀
  have h₂ := add_sub_eq_toReal ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (ne11 S _ h₀) (le_add19 hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendsto_eq_gt_atTop_rel_powerOf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => fn271 S φ t) atTop (𝓝 (T.rel S (T.powerOf t S))) := by
  have lim := (tendsto_eq_gt_rel3 hS (T.fintypeMemPowerOf t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := rel_powerOf_pow_eq_rel_window_add (T.zeroLeImpFintypeMem t ht S hS) (φ + t)
  rw [rel_powerOf_add_pow S φ ht, add_comm φ t, ← powerOf_pow_eq_powerOf_pow, rel_powerOf_eq t hS (powerOf_pow_mem3 φ), add_comm] at e
  change T.rel (T.window (φ + t) S) (T.window (φ + t) (T.powerOf t S)) = fn271 S φ t
  rw [(ENNReal.add_left_inj (rel_powerOf_pow_ne ho hφ)).1 e, add_comm φ t, window, sup_comm, window,
    T.rel_eq_rel6 le_sup_right]

theorem rel_powerOf_ne (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.powerOf t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_eq_gt_atTop_rel_powerOf hS ho ht) fun φ => le_ofReal_mul_card S φ ht)

variable (T) in
def fn258 (S : T.Sub ι) : ℝ := (T.rel S (T.powerOf 1 S)).toReal

theorem zero_le32 (S : T.Sub ι) : 0 ≤ fn258 T S := ENNReal.toReal_nonneg

theorem rel_powerOf_eq_ofReal (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.powerOf t S) = ENNReal.ofReal (t * fn258 T S) := by
  have lin := eq_mul_one (l := fun a => (T.rel S (T.powerOf a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [fn258, ← lin, ENNReal.ofReal_toReal (rel_powerOf_ne hS ho ht)]
  · rw [← ENNReal.toReal_add (rel_powerOf_ne hS ho ha) (rel_powerOf_ne hS ho hb),
      T.rel_add (powerOf_le_powerOf2 (le_add_of_nonneg_right hb) hS) (T.zeroLeImpFintypeMem a ha S hS), powerOf_add_powerOf a b hS,
      rel_powerOf_eq a hS (T.fintypeMemPowerOf b S hS)]

theorem tendsto_eq_gt_add_sub_atTop_mul (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.fn87 S (φ + t) - T.fn87 S φ) atTop (𝓝 (t * fn258 T S)) := by
  have lim := (ENNReal.tendsto_toReal (rel_powerOf_ne hS ho ht)).comp (tendsto_eq_gt_atTop_rel_powerOf hS ho ht)
  rw [rel_powerOf_eq_ofReal hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (zero_le32 S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (add_sub_eq_toReal ho hφ ht).symm)

theorem tendsto_eq_gt_div11 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.fn87 S φ / φ) atTop (𝓝 (fn258 T S)) := by
  refine tendsto_eq_gt_div (convexOn hS ho) (zero_le63 S) (fun φ hφ => ?_)
    (by simpa using tendsto_eq_gt_add_sub_atTop_mul hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (zero_le32 S)) ?_
  rw [← rel_powerOf_eq_ofReal hS ho hφ]
  exact T.rel_le_rel3 S ((powerOf_le_powerOf_iff φ hS mem54).2 ho)

theorem le188 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : fn258 T S ≤ fn258 T S' :=
  le_of_tendsto_of_tendsto (tendsto_eq_gt_div11 hS (le.trans ho)) (tendsto_eq_gt_div11 hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (le258 ho le hφ) hφ)

theorem add_eq_add20 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    fn258 T (S ⊔ S') + fn258 T (S ⊓ S') = fn258 T S + fn258 T S' := by
  have e := T.rel_add_rel_eq_rel_add_rel (T.zeroLeImpFintypeMem 1 zero_le_one S hS) (T.zeroLeImpFintypeMem 1 zero_le_one S' hS')
  rw [← powerOf_eq_powerOf 1 hS hS', ← powerOf_eq_powerOf2 1 hS hS'] at e
  rw [fn258, fn258, fn258, fn258, ← ENNReal.toReal_add (rel_powerOf_ne hS ho zero_le_one)
    (rel_powerOf_ne hS' ho' zero_le_one), e, ENNReal.toReal_add
    (rel_powerOf_ne ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_powerOf_ne ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem map_le_pow (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (LatticeSystem.Sub.map_le_map2 g ho).trans (LatticeSystem.Sub.pow_map_le_pow g _)

theorem pullback_bot_mem (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ LatticeSystem.Sub.pullback g ⊥ ∈ T.C ι :=
  T.field52 g S hS ⊥ (T.bot_mem' κ)

theorem eq_map_add_pullback (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    fn258 T S = fn258 T (S.map g) + fn258 T (S ⊓ LatticeSystem.Sub.pullback g ⊥) := by
  have e : T.rel (S ⊓ LatticeSystem.Sub.pullback g ⊥) (T.powerOf 1 S) =
      T.rel (S ⊓ LatticeSystem.Sub.pullback g ⊥) (T.powerOf 1 (S ⊓ LatticeSystem.Sub.pullback g ⊥)) := by
    rw [powerOf_pullback_eq_powerOf 1 g hS (T.bot_mem' κ), powerOf_bot_sub_eq_bot]
    exact T.rel_eq_rel9 (by rw [inf_comm (T.powerOf 1 S), ← inf_assoc, inf_right_idem])
  rw [fn258, T.rel_eq_rel_map g (T.zeroLeImpFintypeMem 1 zero_le_one S hS), e, ← powerOf_map_eq_powerOf_map 1 g hS, ENNReal.toReal_add
    (rel_powerOf_ne (T.fintypeMatrixMemMapMem g S hS) (map_le_pow g ho) zero_le_one)
    (rel_powerOf_ne (pullback_bot_mem g hS) (inf_le_left.trans ho) zero_le_one), fn258, fn258]

theorem rel_powerOf_pow_eq_rel_powerOf (h : T.MemAndLe S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.powerOf t (T.o.pow ι)) = T.rel S (T.powerOf t S) := by rw [← h.2.2 t ht, T.fintypeSubRelEqRel]

theorem eq457 (h : T.MemAndLe S) : T.fn262 S = fn258 T S := by rw [fn262, rel_powerOf_pow_eq_rel_powerOf h zero_le_one, fn258]

theorem rel_powerOf_eq_ofReal_mul (h : T.MemAndLe S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.powerOf t S) = ENNReal.ofReal (t * T.fn262 S) := by rw [rel_powerOf_eq_ofReal h.1 h.2.1 ht, eq457 h]

end CoreLib.NSAddEqAdd2
