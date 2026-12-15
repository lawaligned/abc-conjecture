import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.FieldCharImpFieldPowerImpFieldPower

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NS393.NSAddLePow

namespace FieldCharImpFieldPower

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem eq_one (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have h6 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact h6
  exact absurd hmax (not_le.mpr (max_lt ha hb'))

theorem le_one10 [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, eq_one w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem factorial_eq_one2 (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  eq_one w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

end Values

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem coeff_mem2 {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ NSAddLePow.fn111 (n + 1) g :=
    by
  rw [NSAddLePow.fn111]
  exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))

theorem mem_add_one5 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ NSAddLePow.fn111 n (addOneInv n g)) :
    s ∈ NSAddLePow.fn111 (n + 1) g := by
  rw [NSAddLePow.fn111]
  exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem mem_add_one {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ NSAddLePow.fn111 n (aevalEqGtAddOne n k g)) : s ∈ NSAddLePow.fn111 (n + 1) g := by
  rw [NSAddLePow.fn111]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)

theorem addOne_monic_and_addOne_natDegree_eq [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (addOneInv n g).Monic ∧ (addOneInv n g).natDegree = n := by
  have hcoeff : ∀ m, (addOneInv n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [addOneInv, coeff_smul, coeff_derivative]
  have htop : (addOneInv n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by
        simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (addOneInv n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
        zero_mul, smul_zero]
  have h10 : (addOneInv n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, h10, htop], h10⟩

theorem aevalEq_monic_and_aevalEq_natDegree_eq [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalEqGtAddOne n k g).Monic ∧ (aevalEqGtAddOne n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalEqGtAddOne, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end Symbols

section Hasse
variable {R : Type} [CommRing R]

theorem hasseDeriv_add_one_eq_one {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem hasseDeriv_eval_zero_eq_coeff (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

end Hasse

section Sec11
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem mul_lt_one {u v : L} (hu : w u ≤ 1) (fn94 : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact fn94

theorem derivative_eval_one_eq_sum_mem_range {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring

theorem not_dvd_den_and [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {fieldMulEqProdFinPow f : ℚ} (h10 : ¬ q ∣ fieldMulEqProdFinPow.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(fieldMulEqProdFinPow : ℝ)))
    (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (h11 : w (a₁ / a₀ - ρ * fieldMulEqProdFinPow) < 1) (h8 : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have h9 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h6 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos h9 _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos h9 _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * fieldMulEqProdFinPow) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (fieldMulEqProdFinPow - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have fn94 : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (le_one10 w hw hq hwq hr)
        (by rw [w.map_neg]; exact le_one10 w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have h14 : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← h14]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (mul_lt_one w hu h11) (mul_lt_one w fn94 h8) (mul_lt_one w hρ ?_)
    rw [mul_comm]
    exact mul_lt_one w (hdiff fieldMulEqProdFinPow f h10 hf) hu'
  · refine ⟨fieldMulEqProdFinPow, h10, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (mul_lt_one w hu h11) (mul_lt_one w fn94 h8) (mul_lt_one w hρ ?_)
    rcases hyx.lt_or_eq with hylt | h14
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact mul_lt_one w (hdiff f fieldMulEqProdFinPow hf h10) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(fieldMulEqProdFinPow : ℝ)) := by rw [← hy, ← ha, h14, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow h9 h6.ne', Real.logb_rpow h9 h6.ne', neg_inj] at h
      have h' : f = fieldMulEqProdFinPow := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end Sec11

end FieldCharImpFieldPower

open FieldCharImpFieldPower in
theorem fieldChar12 : FieldCharImpFieldPower := by
  intro hB hU hT hN hP h2 tendstoAtTop L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd x2 x3 x hx hx0
  have h9 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h10 : ∀ s ∈ NSAddLePow.fn111 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (x2 s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, x4⟩ := hP L w n g x hg hd h10 hx
  have h11 := addOne_monic_and_addOne_natDegree_eq hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (coeffOneDiv a - ρ * e) < 1 := fun ha0 =>
    ih _ h11.1 h11.2 (fun s hs => x2 s (mem_add_one5 hs))
      (fun s hs => x3 s (mem_add_one5 hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (coeffOneDiv ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDeriv_eval_zero_eq_coeff] at hc0 ⊢
        obtain ⟨e, he1, x5⟩ := x3 _ (coeff_mem2 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using x5⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have h14 := aevalEq_monic_and_aevalEq_natDegree_eq n k g
        exact ih _ h14.1 h14.2 (fun s hs => x2 s (mem_add_one (by omega) hs))
          (fun s hs => x3 s (mem_add_one (by omega) hs)) _
              (x4 ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDeriv_add_one_eq_one hg hd, coeffOneDiv]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with h15
  have h16 : x = a + y := by rw [h15]; ring
  obtain ⟨hsum, h17⟩ := hT L g a y (by rw [← h16]; exact hx) hy1 hcz
  rw [hd] at hsum h17
  have h18 : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map, eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨x6, h19, hgx, x7, h20⟩ := hN L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [h18, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have h22 : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have h24 : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [h20 k, hasseDeriv_map, h18, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivative_eval_one_eq_sum_mem_range h22]
    simp_rw [h24]
  have h25 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', h19]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have h26 : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤ w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k h22 x6 x7).2 hw
    rwa [factorial_eq_one2 w hw hq hwq hnq, inv_one, one_mul, h24, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (coeffOneDiv ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasseDeriv_add_one_eq_one hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1)
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk x8 => ⟨(he k hk x8).1, (he k hk x8).2.1⟩)
  have h27 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 → ¬ q ∣ (e k).den ∧
        w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
            (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
                w (coeffOneDiv ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk x9
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul x9)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul h9.le, ← Real.rpow_add h9]
    congr 1
    push_cast
    ring
  have h8 := tendstoAtTop L w q (n + 1) ρ (coeffOneDiv y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => coeffOneDiv ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum h25 h26 h27 h17
  by_cases ha0 : a = 0
  · rw [h16, ha0, zero_add]
    exact ⟨f, hf1, hf2, h8⟩
  obtain ⟨fieldMulEqProdFinPow, x10, x11, x12⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← h16]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := not_dvd_den_and w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) x10 hf1 hyx' x11 hf2 x12 h8
  refine ⟨ex, h1, by rw [h16, map_add]; exact h2, ?_⟩
  rw [coeffOneDiv, h16, map_add, map_add]
  exact h3

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
