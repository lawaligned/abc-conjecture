module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoFilterAtTop
import Arithmetic.CoreLib.TendstoAtTopAndFilter
import Arithmetic.CoreLib.ModP.IocMulFilter
import Arithmetic.CoreLib.NSAbsFinEq.OneDivLeLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

namespace UltrafilterFilterLeAtTopImp
variable (R : UltrafilterFilterLeAtTopImp)

theorem pow_div_le_window : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.window i).card := by
  filter_upwards [R.tendstoAtTop.eventually_ge_atTop (361 ^ 2)] with i hi
  have tendstoAtTop : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ tendstoAtTop
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : ModP.ZeroZero2.iocMulFilter ⌊R.J i ^ 10⌋₊ ⊆ R.window i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.window i).card :=
    (ModP.ZeroZero2.pow_le_iocMul_card hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) tendstoAtTop]

private theorem one_le_and_pow : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.window i).card :=
  (tendsto_filter_atTop.eventually_ge_atTop 1).and (R.pow_div_le_window.filter_mono R.hU)

private theorem zero_lt_window_card : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.window i).card := by
  filter_upwards [R.one_le_and_pow] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem prime2 {i P : ℕ} (h : P ∈ R.window i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem mem_setsEq_iff_tendsto {A : Set (ℕ × ℕ)} : A ∈ R.setsEqAbs ↔ Tendsto (R.fn71 A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def windowFilterEq (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.window i).filter fun P => (i, P) ∉ A

private theorem mem_windowFilter_iff_mem {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.windowFilterEq A i ↔ P ∈ R.window i ∧ (i, P) ∉ A := by
  simp [windowFilterEq]

private theorem eq_windowFilter_card_div (A : Set (ℕ × ℕ)) (i : ℕ) : R.fn71 A i = ((R.windowFilterEq A i).card : ℝ) / (R.window i).card := by
  rw [fn71, ← Set.ncard_coe_finset (R.windowFilterEq A i)]
  simp only [← R.mem_windowFilter_iff_mem, Finset.setOfPred_mem]

private theorem zero_le48 (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.fn71 A i := by
  unfold fn71
  positivity

private theorem mem_setsEq {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.window i, (i, P) ∈ A) :
    A ∈ R.setsEqAbs := by
  refine R.mem_setsEq_iff_tendsto.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have h6 : R.windowFilterEq A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.mem_windowFilter_iff_mem.1 hP).2 (hi P (R.mem_windowFilter_iff_mem.1 hP).1)
  simp [eq_windowFilter_card_div, h6]

instance : R.setsEqAbs.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.fn71 ∅) (R.U : Filter ℕ) (𝓝 0) := R.mem_setsEq_iff_tendsto.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.fn71 ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.zero_lt_window_card.mono fun i hi => ?_)
    have h6 : R.windowFilterEq ∅ i = R.window i := Finset.ext fun P => by simp [mem_windowFilter_iff_mem]
    rw [eq_windowFilter_card_div, h6, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.comapEqGtOneDef.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.setsEqAbs :=
    R.mem_setsEq (Eventually.of_forall fun _ _ hP => R.prime2 hP)
  obtain ⟨p, h10, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), h10⟩

theorem tendsto_setsEq_filter : Tendsto Prod.fst R.setsEqAbs (R.U : Filter ℕ) := fun _ hS =>
  R.mem_setsEq (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendsto_comapEq_filter : Tendsto Prod.fst R.comapEqGtOneDef (R.U : Filter ℕ) := R.tendsto_setsEq_filter.comp tendsto_comap

theorem mem_window_one : ∀ᶠ p in R.setsEqAbs, p.2 ∈ R.window p.1 := R.mem_setsEq (Eventually.of_forall fun _ _ hP => hP)

theorem aux384 {i P : ℕ} (h : P ∈ R.window i) (tendstoAtTop : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have h10 : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.prime2 h, Nat.ceil_le.1 h1, h10, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := h10.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem comapEq_iff_setsEq_prime {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.comapEqGtOneDef, q p) ↔ ∀ᶠ p in R.setsEqAbs, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [comapEqGtOneDef, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem not_mem_one (fn136 : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((fn136 i).card : ℝ) ≤ δ i * (R.window i).card) :
    ∀ᶠ p in R.setsEqAbs, p.2 ∉ fn136 p.1 := by
  refine R.mem_setsEq_iff_tendsto.2 (squeeze_zero' (Eventually.of_forall (R.zero_le48 _)) ?_ hδ)
  filter_upwards [h, R.zero_lt_window_card] with i hi hpos
  rw [eq_windowFilter_card_div, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_windowFilter_iff_mem.1 hP).2

private theorem not_mem_one2 (fn136 : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((fn136 i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.setsEqAbs, p.2 ∉ fn136 p.1 := by
  refine R.not_mem_one fn136 (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendsto_filter_atTop) ?_
  filter_upwards [h, R.one_le_and_pow] with i hi h8
  have tendstoAtTop : 0 < R.J i := zero_lt_one.trans_le h8.1
  calc ((fn136 i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.window i).card := mul_le_mul_of_nonneg_left h8.2 (by positivity)

theorem finset_subset_window_and (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.setsEqAbs) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.window i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.setsEqAbs ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.setsEqAbs := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, x3⟩ := of_exists8 R.U R.hU (fun n i => R.fn71 (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.mem_setsEq_iff_tendsto.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.window i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.mem_setsEq_iff_tendsto.2 (squeeze_zero' (Eventually.of_forall (R.zero_le48 _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [x3] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [eq_windowFilter_card_div, eq_windowFilter_card_div]
    congr 3
    ext P
    simp +contextual [mem_windowFilter_iff_mem]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem one_le_one_div_one_pow (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.window i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.setsEqAbs, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have x2 := R.not_mem_one2 (fun i => (R.window i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.one_le_and_pow] with i hi h8
    have tendstoAtTop : 0 < R.J i := zero_lt_one.trans_le h8.1
    refine (ExistsFinsetPrimesCardLe.filter_eq_gt_lt2 _ (fun _ => R.prime2) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [h8.1, by norm_num])
  filter_upwards [x2, R.mem_window_one] with p hp h8
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨h8, hlt⟩)

theorem one_one5 (u : impTheoremOmega) (hu : R.Exists2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.setsEqAbs, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have x2 := R.not_mem_one2 (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.one_le_and_pow] with i hi x3 h8
    refine (ExistsFinsetPrimesCardLe.card_le_mul x3 hi).trans ?_
    have tendstoAtTop : R.J i ≤ R.J i ^ 8 := le_self_pow₀ h8.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) tendstoAtTop (zero_le_one.trans h8.1) (abs_nonneg C)])
  filter_upwards [x2, R.mem_window_one, R.tendsto_setsEq_filter.eventually h0] with p hp h8 x3 hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.prime2 h8, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 x3⟩)

theorem one_le_one_div (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.comapEqGtOneDef, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.window i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i h10 hi
    refine le_trans (le_of_eq ?_) (hi ((R.window i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.prime2]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (h10 P)]
  refine R.comapEq_iff_setsEq_prime.2 ((R.one_le_one_div_one_pow g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem not_dvd_one2 (u : impTheoremOmega) (hu : R.Exists2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.comapEqGtOneDef, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.comapEq_iff_setsEq_prime.2 ((R.one_one5 u hu h0).mono fun _ hp _ => hp)

private theorem pow_div_le_card (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.setsEqAbs) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.mem_setsEq_iff_tendsto.1 hS).eventually_le_const one_half_pos, R.zero_lt_window_card, R.one_le_and_pow]
    with i hi hpos h8
  rw [eq_windowFilter_card_div, div_le_iff₀ hpos] at hi
  set T := R.windowFilterEq {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.window i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.mem_windowFilter_iff_mem.2 ⟨hP, hn⟩)
  have hcard : ((R.window i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [h8.2]

private theorem tendsto_eq_gt_log_mul_pow_div : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h9 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_atTop
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_filter_atTop
  refine Tendsto.congr' ?_ (by simpa using hconst.add (h9.const_mul 10))
  filter_upwards [tendsto_filter_atTop.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem mul_add_one_le_pow_div (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendsto_filter_atTop.eventually_ge_atTop 1, tendsto_filter_atTop.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem finset_subset_and_pairwise_eq_gt_disjoint (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.window i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.setsEqAbs)
    (N : ℕ → ℕ) (hN : R.Exists2 (fn274 N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.setsEqAbs := by
    filter_upwards [hm, R.one_one5 (fn274 N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have h10 : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h8 : ∀ P ∈ S i, P ∈ R.window i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have h9 : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.prime2 (h8 P hP)).pos) (R.aux384 (h8 P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, x3⟩ := ExistsFinsetPrimesCardLe.finset_subset_and_pairwise (S i) (fun P hP => R.prime2 (h8 P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL h9 m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => x3⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj x3 using h10
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have h11 : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.one_le_and_pow, R.mul_add_one_le_pow_div m w, R.pow_div_le_card S hS] with i tendstoAtTop h14 hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le tendstoAtTop.1
    obtain ⟨h1, h2⟩ := x3 i tendstoAtTop.1 (h14.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendsto_eq_gt_log_mul_pow_div.const_sub w)
    tendsto_const_nhds (h11.mono fun _ h => h.1) (h11.mono fun _ h => h.2)

end UltrafilterFilterLeAtTopImp

end CoreLib.NSAbsFinEq
