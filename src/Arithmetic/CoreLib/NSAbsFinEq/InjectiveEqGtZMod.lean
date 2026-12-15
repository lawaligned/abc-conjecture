module

public import Arithmetic.CoreLib.NSAbsFinEq.DefEqGtPushforwardEq
public import Arithmetic.CoreLib.NSAbsFinEq.ZModPowEqZMod
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.ProjLine.IntegralInAdd

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSStruct3
open NSAbsDivLam
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) {k : ℕ}

structure Struct36 (E : ℕ → GlobalSystem.Data2FinImpMatrixFin S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  field40 : ∀ i v, (E i).field40 v = fn144 (N v)
  adm : ∀ v, S.And2 fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).eq_add : ℝ) ≤ c * S.lam i
  eq69 : ∀ i, (E i).H = H

theorem mul_le_one_mul (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [one_le_lam S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem eq_gt_lam_eq : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.atTopLamLe, one_le11 R] with i hi tendstoAtTop
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le tendstoAtTop (by norm_num)).trans (le_abs_self _))

theorem eq_gt_lam_mul : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.atTopLamLe, one_le11 R] with i hi tendstoAtTop
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le tendstoAtTop (by norm_num)
  have eqGt23 := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UltrafilterFilterLeAtTopImp.tendsto_filter_atTop (R := R))
  exact ((eq_gt_lam_eq S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (eqGt23.congr_left fun i => by simp only [Function.comp]; ring)

theorem eq_gt_eq_filter {s₁ s₂ : impTheoremOmega} (h₁ : R.Exists2 s₁) (h₂ : R.Exists2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, one_le11 R] with i h₁ h₂ tendstoAtTop
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → GlobalSystem.Data2FinImpMatrixFin S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : impTheoremOmega}

namespace Struct36

theorem eq_gt_eqAdd_eq (h : Struct36 S E N H c) :
    (fun i => ((E i).eq_add : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem eq_gt_eq_eq_gt_pow (h : Struct36 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).eq_add ^ 2 * Real.log (2 * (E i).H * (E i).eq_add)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).eq_add)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.eq_gt_eqAdd_eq.trans (eq_gt_lam_eq S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).eq_add) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).eq_add)
    rw [h.eq69, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.eq_gt_eqAdd_eq.pow 2).const_mul_left C).mul log)

theorem offPart (h : Struct36 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).Pred49 (oneNamespaceGlobalSystem (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mulSum_eq_sub_mul _ (h.field40 i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem one_one4 (h : Struct36 S E N H c) (h₁ : R.Exists2 s₁) (h₂ : R.Exists2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.Struct41 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).eq20 (oneNamespaceGlobalSystem (s₁ i, s₂ i)) ∧ ProjLine.IntegralIn (y i) (E i).eq_add := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).Pred49 (oneNamespaceGlobalSystem (s₁ i, s₂ i)) := hs.mono fun i hi => h.offPart hi.1 hi.2.2
  have fin := fun i => GlobalSystem.rangeStep2 (E i).toData2 (E i).fin (oneNamespaceGlobalSystem (s₁ i, s₂ i))
  have mean : (fun i => ((E i).eq20 (oneNamespaceGlobalSystem (s₁ i, s₂ i))).average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).eq502 hi, (E i).average_eq_sum_average hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).eq20 (oneNamespaceGlobalSystem (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.eq_gt_eq_eq_gt_pow S.c₀).add ((h.eq_gt_eqAdd_eq.pow 2).mul (eq_gt_eq_filter h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.zero_le2 (fin i))]
    exact ((S.hA.dataFin (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, fn225, statement_eq⟩ := ImpImp5.and_integralIn_and_filter _ (fun i => (E i).eq_add)
    (off.mono fun i hi => ⟨fin i, (E i).eq502 hi ▸ (E i).integralIn13 hi.1⟩)
    (h.eq_gt_eqAdd_eq.trans (eq_gt_lam_eq_filter_eq_gt S)) mean height
  obtain ⟨x, rep⟩ := adm.eq103
    ⟨c, h.range.mono fun i hi => ((fn225 i).aux241.nrm_le2 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.Pred23 c :=
    ⟨y, rep, h.range.mono fun i hi => (fn225 i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, ImpImp5.Pred23.struct2 bdd⟩, y, rep, statement_eq.mono fun i hi => ⟨hi, fn225 i⟩⟩
end Struct36

abbrev fn75 (s₁ s₂ : impTheoremOmega) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev fn296 (N : Fin k → ℤ) (u : Fin k → S.Pred55) (s₁ s₂ : impTheoremOmega) : S.Pred55 := fun p =>
  frobLimitImageExtend (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => algebraMapZModAlgebraicClosure (N v : ZMod p.2)) (fun v => u v p) (algebraMapZModAlgebraicClosure (fn75 s₁ s₂ p))

theorem one_ne_zero3 {u : impTheoremOmega} (hu : R.Exists2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.comapEqGtOneDef, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.not_dvd_one2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem injective_eq_gt_zMod (R : UltrafilterFilterLeAtTopImp) (hN : Function.Injective N) :
    ∀ᶠ p in R.comapEqGtOneDef, Function.Injective fun v => (N v : ZMod p.2) := by
  have field16 : ∀ v w, ∀ᶠ p in R.comapEqGtOneDef, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (one_ne_zero3 (UltrafilterFilterLeAtTopImp.exists_eq_gt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (field16 v)] with p hp v w e
  by_contra h6
  exact hp v w h6 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem Struct36.truncMod (h : Struct36 S E N H c) (hN : Function.Injective N) (h₁ : R.Exists2 s₁) (h₂ : R.Exists2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.Struct41 y x.1)
    (statement_eq : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).eq20 (oneNamespaceGlobalSystem (s₁ i, s₂ i))) :
    S.Def3 x (fn296 N (fun v p => S.A.pushforwardEqRes p.2 ((E p.1).z v)) s₁ s₂) := by
  choose fn198 nonneg sum field32 using fun i => S.hA.goodReduction (E i)
  have total := ((h.eq_gt_eqAdd_eq.const_mul_left 2).mul (h.eq_gt_eq_eq_gt_pow S.c₀)).trans_isLittleO (eq_gt_lam_mul S)
  have small := R.one_le_one_div fn198 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.comapEqGtOneDef, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (one_ne_zero3 (h₁.add ((UltrafilterFilterLeAtTopImp.exists_eq_gt (N v)).mul h₂).sub6)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).eq_add : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.eq_gt_eqAdd_eq.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoLamAtTop S) |>.congr_left fun i => pow_one _)
  refine (ImpImp5.def_eq_gt_pushforwardEq rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendsto_comapEq_filter)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injective_eq_gt_zMod R hN, one_ne_zero3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendsto_comapEq_filter.eventually statement_eq, R.tendsto_comapEq_filter.eventually (one_le11 R)] with p small off inj unit statement_eq tendstoAtTop
  have imp2 := dist_pushforwardEq_oneNamespace_frobLimit (E p.1) (h.field40 p.1) p.2 (fun E' red => (field32 p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : fn198 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ tendstoAtTop))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq]
  exact imp2.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end CoreLib.NSAbsFinEq.NSStruct3
