module

public import Arithmetic.CoreLib.ImpSubFin.TendstoEqGtSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)
  {𝔏 : Type} [ValLattice 𝔏] (𝔘 : ValLattice.Struct29 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_eq_gt_div_lam_mul (hl : Struct11 σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.RangeStepFinite (y J) ∧ A.RangeStepFinite (z J) ∧ ProjLine.IntegralIn (y J) (r' J) ∧ ProjLine.IntegralIn (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.fn229 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((fam R 𝔘).b (eqEq6 𝔘 lam y) ((fam R 𝔘).eq55 (ξ • eqEq6 𝔘 lam z)))) := by
  obtain ⟨l, existsSub, hU, hb⟩ := aux475 (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have fn269 : R.C.toSubUnitFintype.fn269 (R.U l) = (ξ • eqEq6 𝔘 lam z).average := hU ▸ (fam R 𝔘).rFiltration_eq_average _
  have hz : A.Mul2 lam c z := mul_lam fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendsto_eq_gt_sum2 R 𝔘 hl existsSub (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [fn269, hU]; exact (fam R 𝔘).one_eq_powerOf_average _) (fn269 ▸ tendsto_eq_gt_average 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), DegreeFn.fn229]

theorem sum_mem_ioc_sub_prodOne_step_add {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.Struct70 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z)
    (hy : ProjLine.IntegralIn y r) (hz : ProjLine.IntegralIn z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.prodOnePullbackDef S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.prodOnePullbackDef S₀ t (z.step i) -
        d.addSubSum y z - 24 * mulLogMul r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.prodOnePullbackDef S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.fn25 one_pos (Nat.one_le_cast.2 hr) r3 r4 (stepEq_one_iff_integralIn.2 hy) (stepEq_one_iff_integralIn.2 hz)
    (fun U => d.prodOnePullbackDef S₀ t U + d.deg U) (by rw [d.prodOne_bot_eq_zero h₀, d.deg_bot_sub_eq_zero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.prodOne_add_deg_add_prodOne_add_deg h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, ProjLine.IntegralIn w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [DegreeFn.D, hw.integral_eq _ d.deg_bot_sub_eq_zero d.deg_top_sub_eq_zero]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [DegreeFn.addSubSum, D hy, D hz, D (hy.integralIn_add hz), mulLogMul, Nat.cast_add, ← two_mul]
  linarith

theorem fam_eqEq_lam_add (hl : Struct11 σ lam) (hc : 1 ≤ c) (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.addSubSum (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points2 R) (h0 : R.C.toSubUnitFintype.fn269 n.pt.1 = 0) :
    (fam R 𝔘).b (eqEq6 𝔘 lam y) n + (fam R 𝔘).b (eqEq6 𝔘 lam z) n - κ ≤
      (fam R 𝔘).b (eqEq6 𝔘 lam y ⊞₂ eqEq6 𝔘 lam z) n := by
  obtain ⟨l, existsSub, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.Mul2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.prodOnePullbackDef (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((fam R 𝔘).b (eqEq6 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendsto_eq_gt_sum3 R 𝔘 hl existsSub
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, Closed2.powerOf_zero_eq2 (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (UltrafilterFilterLe.ExistsFilterPow.add l.rank (UltrafilterFilterLe.ExistsFilterPow.eq_gt_mul2 hl.le c)).tendsto_eq_gt_div_zero (C := 96 * c) ?_
    filter_upwards [hl.ne_zero14] with J tendstoAtTop
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero tendstoAtTop))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), mulLogMul, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← lamLam2 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.ne_zero14, existsSub.map_sub_unit_eq, σ.zero_lt2] with J hκ tendstoAtTop top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := sum_mem_ioc_sub_prodOne_step_add (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero tendstoAtTop)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * mulLogMul (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [mulLogMul, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem fam_eqEq_lam_add_fam_eqEq_lam (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.addSubSum (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (fam R 𝔘).B) (h0 : (fam R 𝔘).fn269 n = 0) :
    (fam R 𝔘).b (eqEq6 𝔘 lam y) n + (fam R 𝔘).b (eqEq6 𝔘 lam z) n - κ ≤
      (fam R 𝔘).b (eqEq6 𝔘 lam y ⊞₂ eqEq6 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_mem_abs_one_mem_abs R hn h0)
  have cont : ∀ w, Tendsto (fun i => (fam R 𝔘).b w (a i)) atTop (𝓝 ((fam R 𝔘).b w n)) := fun w => by
    have imp2 := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * nrm w)
    rw [mul_zero] at imp2
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (fam R 𝔘).aux235 w (ha i).2 h0) imp2)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => fam_eqEq_lam_add R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.aux217 (Nat.le_add_right c 1)) (hz.aux217 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end ImpSubFin
end CoreLib
