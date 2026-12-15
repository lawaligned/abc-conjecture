module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoMulSqrtAtTopZero
public import Arithmetic.CoreLib.NSAbsFinEq.FilterLeEqGtAdd

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux10
variable {R : UltrafilterFilterLeAtTopImp}

theorem aux131 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem mul_lt_and_le {t v : ℝ} (ht : 0 < t) (fn94 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht fn94))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ fn94] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ fn94).1 h₁, by linarith⟩

theorem exists4 {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.Exists2 (fn274 u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_gt_atTop 0] with i hi tendstoAtTop
  rw [div_lt_iff₀ tendstoAtTop] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem le47 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem fin_isValid {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (fn3.fin u).IsValid R :=
  ⟨le47 hw h, exists4 h, fun _ e => nomatch e⟩

theorem tendsto_eq_gt_log {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem struct11 {Q Q' : ℕ → ℕ} {Z Z' : impOmegaImp} (h : R.Struct Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.Struct Q' Z Z' :=
  UltrafilterFilterLeAtTopImp.EqFilterEq.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem aux464 (d : FintypeDecidableEqImp.FintypeDecidableEqImpZeroLt R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarieties, UltrafilterFilterLeAtTopImp.ExistsProjectiveVarietiesImp H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.fn170 α = c b → R.Struct (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine UltrafilterFilterLeAtTopImp.struct_smul_of_exists (fun α => (d.locAnd (d.fn170 α)).1 ⟨α, rfl⟩) d.fn170 c (fun b i => u b i ^ r) ?_
    (d.isUniform (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => le47 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have mulSubOne2 := tendsto_eq_gt_log (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨exists4 mulSubOne2, (UltrafilterFilterLeAtTopImp.eq521 mulSubOne2).trans_lt (ht k)⟩

theorem eq303 (W : ConeActMulAction R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h6 : ∀ i, Ps i ⊆ R.window i)
    (h8 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.And3 𝔖 P)
    (ok : (fn3.fin fun i => ∏ P ∈ Ps i, P).IsValid R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, ConeActMulAction.TowerConstants2 R 𝔖 (z α) ∧ 0 < R.fn65 (z α)) {Z : σ → impOmegaImp} (h : R.LocAndFilterLe Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarieties)
    (hG : ∀ g ∈ G, ∀ α, R.Struct (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ mulSqrtMul R.n r * r * √W.mulDefEqFieldSub := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarieties)⟩
  obtain ⟨p, fix, imp2⟩ := Convexity.smul_eq_and_dist_le2 (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (mulSqrtMul R.n r * r * √W.mulDefEqFieldSub)
    fun g => by
      rw [Subgroup.smul_def, ← W.smulEqSmul2 _ _ _ ok, W.projectiveVarietiesGeZero, W.field162 _ _ _ fun α => ⟨_, h.pred16 α⟩, dist_comm]
      refine W.mem8 Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h6 i hP)).2) ok fun P hP => ?_
      refine W.dist_fin_ge_zero (hP.mono fun i hi => h6 i hi) (h8 P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact struct11 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, imp2⟩

end CoreLib.NSAbsFinEq.NSAux10
