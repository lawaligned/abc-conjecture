module

public import Arithmetic.CoreLib.ProjLine.TopSubUnitEq
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSGenEqAnd
open ModularVal Pred36
variable {K : Type} [Field K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem add_one_eq_mul (Λ : Struct34 K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Struct34.Q, pow_succ']

theorem zero_lt23 (Λ : Struct34 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.zero_lt26 f

theorem aux213 (s : OnePoint K) : (ptMatrix s).det ≠ 0 := by rw [ptMatrix_det_eq_one]; exact one_ne_zero

theorem pull_div_add_one (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) : (𝔟.pull Λ).fn179 / Λ.Q (f + 1) = 𝔟.fn179 / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pull_eq3 Λ).2.2, add_one_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem pull_eqEq_eq_eqEq (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).eqEqPtMatrixSmul Λ (f + 1) s z = 𝔟.eqEqPtMatrixSmul Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [SatIsSaturatedNamespace.eqEqPtMatrixSmul, SatIsSaturatedNamespace.eqEqPtMatrixSmul, add_one_eq_mul, mul_smul, SatIsSaturatedNamespace.pull_eqEq_ptMatrix_ge, Struct34.one_add_one_eq, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem aux345 {f g : ℕ} {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.fn179 / Λ.Q g = 𝔟.fn179 / Λ.Q f ∧ ∀ s z, 𝔠.eqEqPtMatrixSmul Λ g s z = 𝔟.eqEqPtMatrixSmul Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (gen_add_one_pull _ hc).trans e, (pull_div_add_one 𝔠 _).trans deg,
      fun s z => (pull_eqEq_eq_eqEq 𝔠 _ s z).trans (con s z)⟩

theorem iff3 {x : Pred36 Λ M} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) {ε : ℝ} :
    Eq7 Λ x.1 f 𝔟 ε ↔ spread x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (spread_le_iff_spread x (gen Λ f 𝔟 h) ε).symm

theorem eq_gen_const_constBdd_one (S : M.Sub Unit) : fn274 Λ S = gen Λ 0 (SatIsSaturatedNamespace.const S) (SatIsSaturatedNamespace.const_bddAbove_and_const S).1 :=
  Pred36.ext fun _ => (SatIsSaturatedNamespace.const_eq S _).symm

def iInfSatIsOne (x : Pred36 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (_ : Eq7 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.fn179 / Λ.Q f)

omit [Infinite K] in
theorem eq_iSup_mem_ioi (x : Pred36 Λ M) : fn179 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), iInfSatIsOne x ε := rfl

theorem iInf_le_ofReal_div {x : Pred36 Λ M} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {h : 𝔟.BddAboveRangeEq} {ε : ℝ} (imp2 : spread x (gen Λ f 𝔟 h) ≤ ε) :
    iInfSatIsOne x ε ≤ ENNReal.ofReal (𝔟.fn179 / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((iff3 h).2 imp2) le_rfl))

theorem gen_le_ofReal_div (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : fn179 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.fn179 / Λ.Q f) :=
  iSup₂_le fun _ hε => iInf_le_ofReal_div (h := h) ((spread_eq_zero _).trans_le hε.le)

theorem aux85 (x : Pred36 Λ M) (hx : fn179 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, spread x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.fn179 / Λ.Q g ≤ (fn179 x).toReal + ε := by
  have lt : iInfSatIsOne x ε < ENNReal.ofReal ((fn179 x).toReal + ε) :=
    calc iInfSatIsOne x ε ≤ fn179 x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (fn179 x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [iInfSatIsOne, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, imp2, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, x2, -⟩ := aux345 (Λ := Λ) imp2.1 hg
  exact ⟨𝔠, hc, e ▸ (iff3 imp2.1).1 imp2,
    x2 ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem le_ofReal {x : Pred36 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, spread x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.fn179 / Λ.Q f ≤ c + ε) : fn179 x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, imp2, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc iInfSatIsOne x ε ≤ ENNReal.ofReal (𝔟.fn179 / Λ.Q f) := iInf_le_ofReal_div (imp2.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem aux66 (x : ℕ → Pred36 Λ M) (y : Pred36 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => spread (x i) y) atTop (𝓝 0))
    (hc : ∀ i, fn179 (x i) ≤ c) : fn179 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (le_ofReal fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, imp2, deg⟩ := (aux85 (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [le_add18 y (x i) (gen Λ f 𝔟 hb), spread_eq_spread2 y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem add_ofReal_le_ofReal {u v : Pred36 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, spread u (gen Λ f 𝔞 ha) ≤ ε ∧ spread v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.fn179 / Λ.Q f + 𝔟.fn179 / Λ.Q f + r ≤ c + ε) : fn179 u + fn179 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [eq_iSup_mem_ioi, eq_iSup_mem_ioi, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, encode, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have finDepthMul := div_nonneg 𝔞.zero_le60 (zero_lt23 Λ f).le
  have h9 := div_nonneg 𝔟.zero_le60 (zero_lt23 Λ f).le
  calc iInfSatIsOne v ε' + (iInfSatIsOne u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.fn179 / Λ.Q f) + (ENNReal.ofReal (𝔞.fn179 / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (iInf_le_ofReal_div (encode.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (iInf_le_ofReal_div (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.fn179 / Λ.Q f + (𝔞.fn179 / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add h9 (add_nonneg finDepthMul hr), ENNReal.ofReal_add finDepthMul hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem spread_gen_le_mul {x y : Pred36 Λ M} {f : ℕ} {𝔞 𝔟 : SatIsSaturatedNamespace M} {ha : 𝔞.BddAboveRangeEq} {hb : 𝔟.BddAboveRangeEq} {η : ℝ}
    (h6 : spread x (gen Λ f 𝔞 ha) ≤ η) (ny : spread y (gen Λ f 𝔟 hb) ≤ η) :
    spread (x ⊔ y) (gen Λ f _ (ha.fn251 hb)) ≤ 2 * η ∧ spread (x ⊓ y) (gen Λ f _ (ha.aux41 hb)) ≤ 2 * η := by
  have := spread_add_spread_le_spread_add_spread x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen_eq_gen, ← gen_aux_eq_gen] at this
  constructor <;> linarith [zero_le_spread2 (x ⊔ y) (gen Λ f _ (ha.fn251 hb)), zero_le_spread2 (x ⊓ y) (gen Λ f _ (ha.aux41 hb))]

omit [Infinite K] in
private theorem ofReal_toReal_add_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem add_le_add12 (x y : Pred36 Λ M) : fn179 (x ⊔ y) + fn179 (x ⊓ y) ≤ fn179 x + fn179 y := by
  rcases eq_or_ne (fn179 x + fn179 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← ofReal_toReal_add_toReal hx hy, ← add_zero (fn179 (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine add_ofReal_le_ofReal le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, h6, natDegreeLe⟩, 𝔟, hb, ny, natDegreeLe2⟩ :=
    ((aux85 x hx (half_pos hε)).and (aux85 y hy (half_pos hε))).exists
  obtain ⟨h8, field85⟩ := spread_gen_le_mul h6 ny
  have drop := div_le_div_of_nonneg_right (SatIsSaturatedNamespace.drop ha hb ∅) (zero_lt23 Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem le157 (x y : Pred36 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (eq66 s _).ge.trans (le79 ((ev s).monotone.map_inf_le x y))

theorem drop (x y : Pred36 (Struct34.one_one K) M) (T : Finset (OnePoint K)) :
    fn179 (x ⊔ y) + fn179 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ fn179 x + fn179 y := by
  rcases eq_or_ne (fn179 x + fn179 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (le157 x y s)
  rw [← ofReal_toReal_add_toReal hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine add_ofReal_le_ofReal (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, h6, natDegreeLe⟩, 𝔟, hb, ny, natDegreeLe2⟩ := ((aux85 x hx hη).and (aux85 y hy hη)).exists
  obtain ⟨h8, field85⟩ := spread_gen_le_mul h6 ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FinSystem.dimOf (M := M) (𝔞.eq20 (pointOf s) ⊓ 𝔟.eq20 (pointOf s)) - (𝔞.aux41 𝔟).fn262) + 4 * η := fun s _ => by
    have h₁ := (spread_le_iff_spread ..).1 h6 s
    have h₂ := (spread_le_iff_spread ..).1 ny s
    simp only [gen, SatIsSaturatedNamespace.at, Struct34.oneOne_eq3] at h₁ h₂
    have h₃ := spread_add_spread_le_spread_add_spread (x.1 s) (𝔞.eq20 (pointOf s)) (y.1 s) (𝔟.eq20 (pointOf s))
    have h₄ := (abs_le.1 (abs_sub_abs_le3 (x.1 s ⊓ y.1 s) (𝔞.eq20 (pointOf s) ⊓ 𝔟.eq20 (pointOf s)))).2
    have h₅ := (abs_le.1 ((abs_sub_abs_le3 _ _).trans field85)).1
    rw [gen_eq3] at h₅
    rw [← FinSystem.eq_dimOf]
    linarith [zero_le_spread2 (x.1 s ⊔ y.1 s) (𝔞.eq20 (pointOf s) ⊔ 𝔟.eq20 (pointOf s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, h8.trans (by linarith), field85.trans (by linarith), ?_⟩
  simp only [Struct34.oneOne_eq_one, NNReal.coe_one, div_one] at natDegreeLe natDegreeLe2 ⊢
  linarith [SatIsSaturatedNamespace.drop ha hb T]

end NSGenEqAnd
end ProjLine
end CoreLib
