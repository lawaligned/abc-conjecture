module

public import Arithmetic.CoreLib.ModP.ZModSymmComp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l : ℝ}

theorem zMod_ne2 (h : Struct39 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.le20), ZMod.val_cast_of_lt (hb.trans_le h.le20)] at this
  exact hab this
theorem zeroFinset_card_eq (h : Struct39 p η l) : (zeroFinsetZMod p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast zMod_ne2 h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast zMod_ne2 h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast zMod_ne2 h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [zeroFinsetZMod, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem zMod_onePoint_zMod_not_mem (h : Struct39 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ zeroFinsetZMod p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast zMod_ne2 h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast zMod_ne2 h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast zMod_ne2 h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [zeroFinsetZMod, h₁, h₂, h₃]
theorem zMod_ne_zero2 (h : Struct39 p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast zMod_ne2 h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem linearIndependent_zMod_single_one_vec_single {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : Vec p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def aux17 (p : ℕ) (l : ℝ) : ℝ≥0 := ((zeroFinsetZMod p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem eq_mul_sub_div (h : Struct39 p η l) : (fn109 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.field51]) (by linarith [h.ltOneDiv]))
omit [Fact p.Prime] in
theorem upperEnd_eq_mul_one (h : Struct39 p η l) : (upperEndToNNRealDef η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.field51]) (by linarith [h.zeroLt6]))
theorem aux_eq_upperEnd_add (h : Struct39 p η l) : aux17 p l = upperEndToNNRealDef η l + fn109 η l := by
  refine NNReal.eq ?_
  rw [aux17, zeroFinset_card_eq h, NNReal.coe_add, eq_mul_sub_div h, upperEnd_eq_mul_one h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.field51])]
  push_cast
  ring

structure AdmissibleWtMemIco (p : ℕ) [Fact p.Prime] (η l : ℝ) (h6 h8 : ℝ → ℝ≥0) : Prop where
  hp : AdmissibleWt p h6
  hm : AdmissibleWt p h8
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h8 μ ≤ fn109 η l ∧ h6 μ - fn109 η l = fn235 η l μ
  aux46 : ∀ (M : FinSystem.{0} (Fbar p)) (B : FinSystemZeroFbarMassTotalOf p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      eqGtEq5 p (zeroFinsetZMod p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (absInftyEq3 p d d' v)) (6 : ZMod p) =
        B.F (S.indicator h6) (absInftyEq3 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h8) (absInftyEq3 p d d' (2 : ZMod p))
theorem admissibleWt5 (h : Struct39 p η l) : ∃ h6 h8, AdmissibleWtMemIco p η l h6 h8 :=
  let ⟨h6, h8, hp, hm, val, aux46⟩ := eqGt_zeroFinset_eq_gt h
  ⟨h6, h8, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, aux46⟩

theorem indicator_mul_windowInd_eq (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowInd η l = (S ∩ window η l).indicator γ ∧
      S.indicator γ * (1 - windowInd η l) = (S \ window η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ window η l <;> simp [windowInd, h₁, h₂]

variable {h6 h8 : ℝ → ℝ≥0} {S : Set ℝ}
theorem AdmissibleWtMemIco.aux9 (hb : AdmissibleWtMemIco p η l h6 h8) (h : Struct39 p η l) (hA : window η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    ltSmulWindowInd η l j (aux17 p l) (S.indicator h6) i μ - fn109 η l = ltSmulWindowInd η l j (upperEndToNNRealDef η l) (fn235 η l) i μ ∧
      ltSmulWindowInd η l j (aux17 p l) (S.indicator h8) i μ - fn109 η l = ltSmulWindowInd η l j (upperEndToNNRealDef η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [aux_eq_upperEnd_add h]
  by_cases hw : μ ∈ window η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [ltSmulWindowInd, windowInd, ite_apply, hw, hA hw, v₂, v₃]
    · simp [ltSmulWindowInd, windowInd, ite_apply, hw, lt, lt.ne]
  · have z : fn235 η l μ = 0 := by simpa [hw] using (h.le201 μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [ltSmulWindowInd, windowInd, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem AdmissibleWtMemIco.indicator_mul_eq_mul_add_mul (hb : AdmissibleWtMemIco p η l h6 h8) (h : Struct39 p η l) (hA : window η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h6 μ * fn235 η l μ : ℝ) = fn235 η l μ * fn235 η l μ + fn109 η l * fn235 η l μ := by
  rcases (zero_le (a := fn235 η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : fn109 η l ≤ h6 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.le201 μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : ImpGeZeroImpOmega W)
theorem AdmissibleWtMemIco.field118 (hb : AdmissibleWtMemIco p η l h6 h8) (hS : MeasurableSet S) {e e' : Omega → ZMod p} (he : IsUniform (paired e e')) :
    eqGtEq5 p (zeroFinsetZMod p) (fun v => D.field118 (S.indicator fun _ => l.toNNReal) (absInftyEq e e' v)) (6 : ZMod p) =
      D.field118 (S.indicator h6) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.field118 (S.indicator h8) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := isUniform_and_indep_of_exists_omega Unit (isUniform_fin_eq_gt he).1
  obtain ⟨B, hB, -⟩ := (isUniform_fin_eq_gt he).aux426 i.symm
  obtain ⟨B', -, link, -⟩ := D.inPolar_and_supported (isUniform_fin_eq_gt he) hB
  have line : ∀ γ, AdmissibleWt p γ → ∀ v,
      B'.F γ (absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.field118 γ (absInftyEq e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [absInftyEq]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [absInftyEq]
  have := hb.aux46 _ B' _ _ (linearIndependent_zMod_single_one_vec_single zero_ne_one) S hS
  simp only [line _ ((AdmissibleWt.const _).indicator2 hS), line _ (hb.hp.indicator2 hS), line _ (hb.hm.indicator2 hS)] at this
  simpa [absInftyEq] using this

theorem AdmissibleWtMemIco.aux8 (hb : AdmissibleWtMemIco p η l h6 h8) (h : Struct39 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired X Y)) :
    c • addOneAdd D η l j X Y ⊞₂ eqGtEqGtMulOne D η l j (S.indicator fun _ => l.toNNReal) (zeroFinsetZMod p) X Y (6 : ZMod p) =
      fn179 D η l j c (S.indicator h6) (smulSmulTheorem 1 6 X Y) ⊞₂ fn179 D η l j c (S.indicator h8) (smulSmulTheorem 1 2 X Y) := by
  have hw : MeasurableSet (window η l) := measurableSet_Ioo
  have x2 := isUniform_paired_smulSmul one_ne_zero 6 hE
  have e : smulSmulTheorem (-4) 1 Y (smulSmulTheorem 1 6 X Y) = smulSmulTheorem 1 2 X Y := funext fun ω => by
    simp only [smulSmulTheorem, Equiv.apply_symm_apply]
    congr 1
    module
  have h9 := isUniform_paired_smulSmul (neg_ne_zero.2 (zMod_ne_zero2 h)) 1 (isUniform_paired4 x2)
  rw [e] at h9
  have x3 := isUniform_paired4 h9
  obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 x3
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowInd η l else 0
  have hω : ∀ i, AdmissibleWt p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [admissibleWt_windowInd η l, AdmissibleWt.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, AdmissibleWt p a → ∀ i, AdmissibleWt p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, AdmissibleWt.const 0]
  have field44 : ∀ a : ℝ → ℝ≥0, ltSmulWindowInd η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowInd η l) else 0) + fun i => if i = j then a * windowInd η l else 0) := fun a => by
    funext i
    rw [ltSmulWindowInd, add_assoc]
    simp [ω]
  have V : addOneAdd D η l j X Y = fn244 D (j + 1) ω (smulSmulTheorem 1 6 X Y) ⊞₂ fn244 D (j + 1) ω (smulSmulTheorem 1 2 X Y) := by
    rw [addOneAdd, eqGtWindowInd, eq_gt_lt_zero j.le_succ (fun _ => admissibleWt_windowInd η l) (isUniform_paired_iff_isUniform.1 hE).1,
      eq_gt_lt_zero j.le_succ (fun _ => admissibleWt_windowInd η l) (isUniform_paired_iff_isUniform.1 hE).2.1,
      ← smulSmul_eq D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, eq70, eq70 (fn244 D _ ω (smulSmulTheorem 1 6 X Y)),
      ← e, smulSmul_eq D hω hω (fun _ _ _ => le_rfl) (isUniform_paired4 x2) (neg_ne_zero.2 (zMod_ne_zero2 h)) 1]
  have p₁ := hb.hp.indicator2 (hS.diff hw)
  have p₂ := hb.hm.indicator2 (hS.diff hw)
  have p₃ := hb.hp.indicator2 (hS.inter hw)
  have p₄ := hb.hm.indicator2 (hS.inter hw)
  have hc : ∀ i, AdmissibleWt p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (γ i)) → (∀ i, AdmissibleWt p (δ i)) → ∀ i, AdmissibleWt p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [fn179, fn179, field44, field44]
  simp only [indicator_mul_windowInd_eq]
  rw [(add_eq_and_inner__eq_inner__add D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) x3).1,
    (add_eq_and_inner__eq_inner__add D (one p₁) (one p₂) (one p₃) (one p₄) x3).1,
    (add_eq_and_smul hω hω c u).2.1, (add_eq_and_smul hω hω c u').2.1, ← smul_eq_smul, ← V,
    eq_gt_eq_zero_eq_field_pDigit D j.succ_pos _ u, eq_gt_eq_zero_eq_field_pDigit D j.succ_pos _ u', eq_gt_eq_zero_eq_field_pDigit D j.lt_succ_self _ u,
    eq_gt_eq_zero_eq_field_pDigit D j.lt_succ_self _ u', eqGtEqGtMulOne, (indicator_mul_windowInd_eq _ _).1, (indicator_mul_windowInd_eq _ _).2,
    hb.field118 D (hS.diff hw) (isUniform_pDigit_comp hE j.succ_pos), hb.field118 D (hS.inter hw) (isUniform_pDigit_comp hE j.lt_succ_self),
    pDigit_comp_smulSmul_eq _ _ _ _ j.succ_pos, pDigit_comp_smulSmul_eq _ _ _ _ j.succ_pos, pDigit_comp_smulSmul_eq _ _ _ _ j.lt_succ_self, pDigit_comp_smulSmul_eq _ _ _ _ j.lt_succ_self]
  rfl

end CoreLib.ModP.NSFn2
