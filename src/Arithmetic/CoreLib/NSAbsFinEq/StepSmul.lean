module

public import Arithmetic.CoreLib.NSAbsFinEq.StructLamGeAbsExistsOne
import Arithmetic.CoreLib.StepEqStep.AntiAntitoneEqGtStepMulAndStep
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq.NSStep
open MetricCone

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_mem_ioc_sub_add_le_sum (hY : NSAntiAntitoneTop.AntiAntitoneTop r Y) (eqGt5 : NSAntiAntitoneTop.AntiAntitoneTop r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NSAntiAntitoneTop.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => eqGt5.anti h) fun h => eqGt5.anti h
  have main := NSAntiAntitoneTop.sum_mem_ioc_sub_add_sub_pow hY eqGt5 (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem sum_mem_ioc_sub_mul_conv_eq (hY : NSAntiAntitoneTop.AntiAntitoneTop r Y) (eqGt5 : NSAntiAntitoneTop.AntiAntitoneTop r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NSAntiAntitoneTop.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (sum_mem_ioc_sub_add_le_sum hY eqGt5 h0 hc χ h₀)
  have neg := sum_mem_ioc_sub_add_le_sum hY eqGt5 h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section Struct36
variable {K : Type} [Field K] {M : FinSystem.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_mem_ioc_sub_add_step_eq (h : ProjLine.IntegralIn y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem sum_mem_ioc_sub2 (h : ProjLine.IntegralIn y ρ) (h' : ProjLine.IntegralIn y' ρ') (hc : StepLeStep y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := stepEq_one_iff_integralIn.2 (h.mono (Nat.le_add_right ρ ρ'))
  have x2 := stepEq_one_iff_integralIn.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.antiAntitone_eq_gt_step_mul_and_step one_pos floor.le
  obtain ⟨eqGt5, top'⟩ := x2.antiAntitone_eq_gt_step_mul_and_step one_pos floor.le
  have merge := sum_mem_ioc_sub_mul_conv_eq hY eqGt5 (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.step_eq_step7 one_pos x2 i
  simp only [floor] at conv
  simp only [NSAntiAntitoneTop.conv, ← conv] at merge
  have wide := sum_mem_ioc_sub_add_step_eq h φ ρ'
  have h6 := sum_mem_ioc_sub_add_step_eq h' φ ρ
  have h8 := sum_mem_ioc_sub_add_step_eq (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at h6
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at h8
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, h6, h8] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem integralIn_indic_one (U : M.Sub Unit) : ProjLine.IntegralIn (RFiltration.indic U : M.F) 1 := by
  refine ⟨fun a => ?_, RFiltration.indic_step_eq_top U (by simp), RFiltration.indic_step_eq_bot U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [RFiltration.indic_step_eq_le, low, high]
end Struct36

section Sec39
variable {L : Type*} [ValLattice L] {y y' w w' : RFiltration L}

def Step2 (w y : RFiltration L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem Step2.stepLe (h : Step2 w y) (h' : Step2 w' y') (hc : StepLeStep y y') : StepLeStep w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem Step2.aux30 (h : Step2 w y) (c : ℝ) : Step2 (w.aux30 c) y := fun a => h (a - c)

theorem step_aux (y : RFiltration L) (a : ℝ≥0) : Step2 (y.aux11 a) y := fun b => by
  rw [RFiltration.aux_step_eq_le]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem step_smul (y : RFiltration L) (t : ℝ≥0) : Step2 (t • y) y := fun b => by
  rw [RFiltration.smul_eq11, RFiltration.rescaleBy_step_eq_zero, RFiltration.const_rFiltration_step_eq_le_top_bot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem stepLe_indic {U U' : L} (h : U' ≤ U) : StepLeStep (RFiltration.indic U) (RFiltration.indic U') := fun a b => by
  rw [RFiltration.indic_step_eq_le, RFiltration.indic_step_eq_le]
  split_ifs <;> simp [h]
end Sec39

section NSAbsFinEq
variable {A : GlobalSystem} (d : DegreeFn A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem eq_sub_sum_mem_ioc_sub_deg (r3 : A.RangeStepFinite y) (h : ProjLine.IntegralIn y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.subSum_triv_eq, d.degAdd_triv_eq_deg] using d.subSum_eq_sub_sum (GlobalSystem.Struct24.triv A) r3 h

theorem add12 (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite y') (h : ProjLine.IntegralIn y ρ) (h' : ProjLine.IntegralIn y' ρ') (hc : StepLeStep y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [eq_sub_sum_mem_ioc_sub_deg d (r3.box r4) (h.box h'), eq_sub_sum_mem_ioc_sub_deg d r3 h, eq_sub_sum_mem_ioc_sub_deg d r4 h', sum_mem_ioc_sub2 h h' hc, neg_add]

theorem add_eq_add17 (h : ProjLine.IntegralIn y ρ) (h' : ProjLine.IntegralIn y' ρ') (hc : StepLeStep y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.fn229 (y ⊞₂ y') z (ρ + ρ') r t = d.fn229 y z ρ r t + d.fn229 y' z ρ' r t :=
  sum_mem_ioc_sub2 h h' hc fun U =>
    d.prodOnePullbackDef (GlobalSystem.boxProdEqGtStepSub z r) (powSubDef t r) U - FinSystem.dimOf U * (z.average * Real.log |(t : ℝ)|)

theorem along_indic_eq_relIncl (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.along ℓ (RFiltration.indic U) (RFiltration.indic U') = A.relInclOfToReal ℓ U U' := by
  have m := stepEq_one_iff_integralIn.2 (integralIn_indic_one U)
  have m' := stepEq_one_iff_integralIn.2 (integralIn_indic_one U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have i1 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [GlobalSystem.along_eq_mul_sum_mem_ioc_sub ℓ one_pos m m']
  simp only [m.step_eq_step7 one_pos m', div_one, Nat.floor_natCast, levels, i1]
  norm_num [RFiltration.indic_step_eq_le, GlobalSystem.inclOf_bot_eq_bot, GlobalSystem.relInclOfToReal]
  rw [(A.pl ℓ).T.rel2 le_sup_left, (A.pl ℓ).T.rel2 (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel2 le_rfl, sup_comm U', sup_comm (A.inclOf ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem addSub_smul_indic_aux {U U' : A.M.Sub Unit} (h : A.Struct70 U) (h' : A.Struct70 U') (t : ℝ≥0) (c c' : ℝ) :
    d.addSubSum ((t • RFiltration.indic U).aux30 c) ((t • RFiltration.indic U').aux30 c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ U U') := by
  have box : (t • RFiltration.indic U).aux30 c ⊞₂ (t • RFiltration.indic U').aux30 c' =
      (t • (RFiltration.indic (U ⊔ U') ⊞₂ RFiltration.indic (U ⊓ U'))).aux30 (c' + c) := by
    rw [RFiltration.aux_eq_aux6, eq70, RFiltration.aux_eq_aux6, eq70, RFiltration.aux_eq_aux_add, ← smul_eq_smul, RFiltration.indic_eq_indic2]
  have chain := add12 d (GlobalSystem.RangeStepFinite.indic (h.sup h')) (GlobalSystem.RangeStepFinite.indic (h.inf h')) (integralIn_indic_one _) (integralIn_indic_one _)
    (stepLe_indic inf_le_sup)
  simp only [DegreeFn.addSubSum, box, d.smul_eq_mul2, chain, d.indic_eq_sub_deg, GlobalSystem.along_aux_eq_along, GlobalSystem.along_smul_eq_mul, along_indic_eq_relIncl,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem and_and_dist_aux (r3 : A.RangeStepFinite y) (hy : ProjLine.IntegralIn y ρ) (a : ℝ≥0) : ∃ w, A.RangeStepFinite w ∧ d.D w ≤ d.D y ∧
    dist w (y.aux11 a).average2 ≤ 2 ∧ ProjLine.IntegralIn w (2 * ⌈(a : ℝ)⌉₊) ∧ Step2 w y := by
  have hm := NSAbsDivLam.totalOf_eq_one A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.aux11 n).average
  have mean : |m| ≤ n := NSAbsDivLam.aux346 hm (RFiltration.aux323 y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.aux11 n).aux30 (⌈-m⌉ : ℤ), (r3.aux11 n).aux30 _, (NSAbsDivLam.aux_eq9 d _ _).trans_le (d.aux_le2 r3 n),
    ?_, ((NSAbsDivLam.integralIn_aux hy n).aux30 _).mono (by omega), (step_aux y n).aux30 _⟩
  have shift : dist ((y.aux11 n).aux30 (⌈-m⌉ : ℤ)) (y.aux11 n).average2 ≤ 1 := by
    have e : (y.aux11 n).aux30 (⌈-m⌉ : ℤ) = (y.aux11 n).average2.aux30 (⌈-m⌉ + m) := by
      rw [RFiltration.average2, RFiltration.aux_eq_aux_add]
      congr 1
      ring
    rw [e, RFiltration.dist_aux_eq_abs hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.aux11 n).average2 (y.aux11 a).average2 ≤ 1 := by
    refine (RFiltration.dist_average_le_dist_average hm _ _).trans ((NSAbsDivLam.dist_aux_le_abs hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.aux11 n).aux30 (⌈-m⌉ : ℤ)) (y.aux11 n).average2 (y.aux11 a).average2]
end NSAbsFinEq

end CoreLib.NSAbsFinEq.NSStep
