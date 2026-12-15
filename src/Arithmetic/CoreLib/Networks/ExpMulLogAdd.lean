module

public import Arithmetic.CoreLib.Networks.Lemmas2
public import Arithmetic.CoreLib.Networks.EqUnitEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NS

def bound (h s L p : ℝ) (n : ℕ) (R G bs r3 : ℝ) : ℝ :=
  (Struct50.mulDiv R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (r3 ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem exp_mul_log_add (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → LabelledNetwork A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).field23 ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → LabelledNetwork A} (ha' : ∀ j, (elimZeroDef ρ a j).Eq16 (a' j))
    (hY : (eqGt20 h (fn207 ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (eqGt20 h (fn207 ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((eqGt20 s (fn207 ρ A c') a v).ex F s)
        ((eqGt20 h (fn207 ρ A c) a v).ex F h) := by
  have h9 : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (eqUnitEqElimEqUnit a v).ex F h h h ≤ (eqUnitEq a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((eqGt38 (fun _ => LabelledNetwork.Eq16.aux37 _) ha' _).le257 F hh).trans hY
    rw [eqGt_eq_exp_sub _ _ _ F hc hh, eqGt_eq_exp_sub _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((eqUnit_eqRec_eqUnit_elimZero h a v h).le257 F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := Struct50.eq9 (Y := eqUnitEqElimEqUnit a v) (J := Sum.inl) (eqOption_existsImp_eqUnit a v) hg hh hs hR
    (fun l => ((a l.1).norm_le_field l.2).trans (ha l.1)) hG n
  rw [eqUnit_aux_inl_eq, hK] at key
  have e1 := eqGt_eq_exp_sub s a v F hc' h9
  have e2 := eqGt_eq_exp_sub h a v F hc h9
  rw [Network.eq_pow_div F (hh.trans_le hs) h9, ← hΛ] at e1
  rw [Network.eq_pow_div F hh h9, ← hΛ] at e2
  have h6 := Struct50.le128 F (eqUnitEq a v) h s s h9
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h10 : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← h10, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have x2 := mul_le_mul_of_nonneg_left h6
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination x2 + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (eqUnitEq a v).ex F h h G) * f2

theorem tendsto_eq_gt12 {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs r3 : S → ℝ} {h8 arg14 : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 h8))
    (h9 : Tendsto r3 𝒰 (𝓝 arg14)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (r3 σ)) 𝒰 (𝓝 (bound h s L p n 0 s h8 arg14)) := by
  have h10 : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have h11 : Tendsto (fun σ => Struct50.mulDiv (R σ) (G σ)) 𝒰 (𝓝 (Struct50.mulDiv 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := h9.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((h11.pow 2).pow _).mul
    (((h10 _).mul (h1.add ((h10 _).mul (h10 _)))).add ((h2.mul (h10 _)).const_mul 2))

theorem le_add_pow_one {h s ϱ p h8 arg14 : ℝ} (hh : 0 < h) (hs : 0 < s) (h9 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s h8 arg14) : ϱ ≤ h8 + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log h9]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have h6 : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos h9]; congr 1; field_simp
  have x2 : Struct50.mulDiv 0 s = 1 := by simp [Struct50.mulDiv]
  simp only [bound, e1, e2, h6, x2, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (arg14 ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem le_add_mul_pow {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end CoreLib.Networks.NS
