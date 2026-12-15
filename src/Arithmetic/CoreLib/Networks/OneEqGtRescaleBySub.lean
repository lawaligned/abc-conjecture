module

public import Arithmetic.CoreLib.Networks.Paired
import Arithmetic.CoreLib.Networks.FintypeImp
import Arithmetic.CoreLib.Networks.RescaleByEqRescaleByMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEqGtEq2

theorem tendsto_gt_zero {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → LabelledNetwork A) (β : κ → ℝ) (a : ι → LabelledNetwork A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def oneEqGtRescaleBySub (η : ℝ) : Network := eqGt20 1 (fun k => ((b k).rescaleBy η).up (-β k)) (fun i => ((a i).rescaleBy η).up (α i)) m

def oneEqDefOneEq (η : ℝ) : (eqGt20 1 b a m).V → Plane := (oneEqGtRescaleBySub b β a α m η).y

def oneEqTheoremOneEq (η : ℝ) : ∀ v, (eqGt20 1 b a m).X v → ℝ := (oneEqGtRescaleBySub b β a α m η).wt

theorem oneEq_eq_eqGt_one (η : ℝ) :
    oneEqGtRescaleBySub b β a α m η = (eqGt20 1 b a m).eqFieldEq (oneEqDefOneEq b β a α m η) (oneEqTheoremOneEq b β a α m η) (eqGt20 1 b a m).field7 := rfl

theorem oneEq_one_sub_mul_add_mul_eq (x y θ : ℝ) :
    oneEqDefOneEq b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • oneEqDefOneEq b β a α m x + θ • oneEqDefOneEq b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : Plane) + !₂[0, 1] = (1 - θ) • ((0 : Plane) + !₂[0, 1]) + θ • ((0 : Plane) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : Plane) = (1 - θ) • (0 : Plane) + θ • (0 : Plane)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem oneEq_one_sub_mul (x y θ : ℝ) :
    oneEqTheoremOneEq b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • oneEqTheoremOneEq b β a α m x + θ • oneEqTheoremOneEq b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem oneEq_one_sub_mul_add_mul_one (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (oneEqGtRescaleBySub b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (oneEqGtRescaleBySub b β a α m x).ex F 1 + θ * (oneEqGtRescaleBySub b β a α m y).ex F 1 := by
  have h := Network.eqField_one_sub_smul F (eqGt20 1 b a m) (oneEqDefOneEq b β a α m x) (oneEqDefOneEq b β a α m y) (oneEqTheoremOneEq b β a α m x)
    (oneEqTheoremOneEq b β a α m y) (eqGt20 1 b a m).field7 (eqGt20 1 b a m).field7 hθ one_pos
  rw [← oneEq_one_sub_mul_add_mul_eq, ← oneEq_one_sub_mul, ← add_mul, sub_add_cancel, one_mul, ← oneEq_eq_eqGt_one, ← oneEq_eq_eqGt_one, ← oneEq_eq_eqGt_one] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (Network.zero_le14 ..)
    (Network.zero_le14 ..) (sub_add_cancel ..))

theorem eqGt_eq_gt_rescaleBy (hF : F.Pred35) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (eqGt20 s (fun k => ((b k).rescaleBy δ).up (-(s * β k))) (fun i => ((a i).rescaleBy δ).up (s * α i)) m).ex F s =
      (oneEqGtRescaleBySub b β a α m (δ / s)).ex F 1 := by
  rw [oneEqGtRescaleBySub, ← eqGt_mul_eq_gt F hF hs 1 1]
  simp only [NSAuxEq.rescaleBy_eq_rescaleBy_mul2, NSAuxEq.rescaleBy_eq_rescaleBy_mul, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem paired_eq_exp_add_div_mul_paired (s G c d : ℝ) (t u : LabelledNetwork A) :
    (paired s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (paired s t u).ex F G := by
  rw [← eqGt_unit_eq_gt, ← eqGt_unit_eq_gt, eqGt_eq_gt_eq_gt_eq_exp]

theorem oneEq_one_le_sum {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).field23 ≤ R)
    (ha : ∀ i, (a i).field23 ≤ R) (hB : ∀ k i, (paired 1 ((b k).rescaleBy η) ((a i).rescaleBy η)).ex F 1 ≤ B) :
    (oneEqGtRescaleBySub b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have x2 (e : LabelledNetwork A) (he : e.field23 ≤ R) (c : ℝ) : ((e.rescaleBy η).up c).field23 ≤ R :=
    (e.rescaleBy_field_eq_mul hη.1.le).trans_le ((mul_le_of_le_one_left e.zero_le_field2 hη.2).trans he)
  rw [Network.eq_pow_div F hG one_pos, div_one]
  refine Real.rpow_le_rpow (Network.zero_le14 ..) ?_ hG.le
  refine (eqGt_le_sum_paired2 F zero_le_one _ _ m (fun k => x2 _ (hb k) _) (fun i => x2 _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [paired_eq_exp_add_div_mul_paired, Network.eq_pow_div F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Network.zero_le14 ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end CoreLib.Networks.NSEqGtEq2
