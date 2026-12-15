import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard
import Arithmetic.ExplicitBounds.ZeroZero.DistGeZeroInv
import Arithmetic.CoreLib.NSAbsFinEq.TendstoFilterAtTop

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem locAnd_zero {β : Type} [Fintype β] {V : β → omegaImpVariable} {w : β → ℝ}
    {I : Finset CoordIdx} (h : DependsOnSetCoordIdx V w I) : LocAndISupMapEqEq V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, iSup_eq_zero2])⟩

private theorem LevelDefImp.LeZeroLt.field_add_field_le (hK : K.LeZeroLt) :
    K.field79 + K.level.field93 ≤ K.divPowDef := by
  have h1 := hK.field165.2.2.1
  have h2 := hK.mul_div_pow_le hK.zero_lt24.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.zero_lt24.le (hK.zero_lt_pow3 60).le
  unfold LevelDefImp.divPowDef
  linarith

theorem LevelDefImp.LeZeroLevelDefDef.nonempty_finsetCoord_dep (h : K.LeZeroLevelDefDef)
    (hs : ZeroLtDep K dep τ) : Nonempty (FinsetCoordIdxFinset K dep τ) := by
  have hN := h.leZero3
  obtain ⟨x2, I₁, -, h6⟩ := fintypeFinset (∅ : Finset CoordIdx) (absInlEq20 K dep ∘ Sum.inl)
  obtain ⟨x3, I₂, hdisj, h8⟩ := fintypeFinset I₁ (absInlEq20 K dep ∘ Sum.inr)
  have x4 := fintypeImp35 x2 (absInlEq20 K dep ∘ Sum.inl) 0 0 x3
      (fun _ _ => 0)
    (absInlEq20 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ h8 hdisj (by intro b x y h; rfl) h6.1
    (locAnd_zero h6) (fun _ => le_rfl) (by simp [prOf])
  have l2 : LocAndISupMapEqEq (Sum.elim x2 x3) (absInlEq20 K dep) 0 := by
    convert x4 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have x5 := fintypeImp25 _ _ _ l2 ⟨_, injective_absFalse_dep hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.fintypeDecidable3 (Sum.elim x2 x3 ∘ Sum.inl)
    (absInlEq20 K dep ∘ Sum.inl) (oneAddOneLeMulPow K dep τ)
    (fun x => ⟨(absInl_dep_mem_sizes hN _).1,
      fintypeImp26 _ _ _ (fintypeImp25 _ _ _ l2 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (card_depBool_dep_le_pow_and_card hN hs).2.1 (sum_oneAdd_dep_le_pow_and_sum hN hs).1
  obtain ⟨yp, x6, hyp, -⟩ := h.fintypeDecidable3 (Sum.elim x2 x3) (absInlEq20 K dep)
    (absInlEqGtOneAdd K dep τ)
        (fun x => ⟨(absInl_dep_mem_sizes hN x).1, fintypeImp26 _ _ _ l2 x⟩)
    (card_depBool_dep_le_pow_and_card hN hs).1 (sum_oneAdd_dep_le_pow_and_sum hN hs).2.1
  choose Θ hΘ using fun ω => h.fintypeDecidable3 (Sum.elim x2 x3 ∘ absFalseEqGtDep K dep τ)
    (absInlEq20 K dep ∘ absFalseEqGtDep K dep τ) (absTrueEq K dep τ ω)
    (fun x => ⟨(absInl_dep_mem_sizes hN _).1, fintypeImp26 _ _ _ x5 x⟩)
    (card_depBool_dep_le_pow_and_card hN hs).2.2 ((sum_oneAdd_dep_le_pow_and_sum hN hs).2.2 ω)
  have hw : ∀ x : DepBoolDep K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      absInlEqGtDep K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim x2 x3
    y₀ := y₀
    yp := yp
    Θ := Θ
    field101 := hdisj
    dependsOnInlSet := fun x => h6.1 x
    dependsOnInrSet := fun x => h8.1 x
    locAnd := l2
    locAndCompAbsFalse := x5
    andLevelCompInl := hy₀
    andLevelAbsInlDep := hy₀.andLevel hN Sum.inl_injective (fun _ _ => rfl) hw
    integralInAndAndLevel := ⟨x6, hyp⟩
    andLevelCompAbsFalse := fun ω => (hΘ ω).2.1
    andLevelAbsInlDepOne := fun ω => (hΘ ω).2.1.andLevel hN (injective_absFalse_dep hs)
      (absInl_dep_eq_zero ω).1 (absInl_dep_eq_zero ω).2 }⟩

private theorem FinsetCoordIdxFinset.zeroLe_absInl_dep_add (hK : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (R : FinsetCoordIdxFinset K dep τ) (β : Struct4 dep) (i : ℕ) (hi : i + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 β)) :
    K.ZeroLeCard R.Z (absInlEq20 K dep) (eq4 K dep β (i + 1)) (eq4 K dep β i)
      (absInlEqGtOneAdd K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (one_le_mulPow_and hs _).2.1
  have h6 : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.locAnd, fun δ => (absInl_dep_mem_sizes hK δ).2, (card_depBool_dep_le_pow_and_card hK hs).1, ?_, ?_,
    R.integralInAndAndLevel.1, R.integralInAndAndLevel.2, ?_, (sum_oneAdd_dep_le_pow_and_sum hK hs).2.1⟩
  · intro he
    have := (eq_and_eq5 hi1 h6 he).2
    omega
  · rw [absInl_dep_eq_field β h6, absInl_dep_eq_field β hi1]
    have h1 := hK.field_add_field_le
    have h2 := hK.field165.2.1
    push_cast
    linarith
  · have e1 : (fun j => absInlEqGtOneAdd K dep τ (eq4 K dep β (i + 1), j)) =
        eqLtOneZeroSection (G.Struct4.eq40 β) (i + 1) := funext (absInl_dep_eq_eqLt hs β hi)
    have e0 : (fun j => absInlEqGtOneAdd K dep τ (eq4 K dep β i, j)) =
        eqLtOneZeroSection (G.Struct4.eq40 β) i := funext (absInl_dep_eq_eqLt hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact field_eqLt_eq_add hs β i

theorem LevelDefImp.LeZeroLevelDefDef.memPos_and_not_dvd (h : K.LeZeroLevelDefDef) (hs : ZeroLtDep K dep τ)
    (R : FinsetCoordIdxFinset K dep τ) (zero_le_eq_gt : List (ι → ℝ≥0)) (M : ℤ) (h6 : zero_le_eq_gt.length ≤ K.Q)
    (hM : M ≠ 0) (h8 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), MemPosZero R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ zero_le_eq_gt, R.AlongPowGe q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := NSEqGtExists.globalSystem107
  have hN := h.leZero3
  have hμ := hN.zero_le40
  have x2 := globalSystem12 K.level (Finset.univ : Finset (StructDepFin K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + absInlEq20 K dep (eq4 K dep x.1 x.2) + K.field79 ≤
        absInlEq20 K dep (eq4 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → Pred61 (A := A) (q := P) R.Z
        ((A.pl P).eq55 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (eq4 K dep x.1 ((x.2 : ℕ) + 1))
          (v (eq4 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (eq4 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.fn171 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 x.1)
      · exact globalSystem83 K.level _ _ _ _
          (h.pred_eq_ge_zero (R.zeroLe_absInl_dep_add hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact globalSystem83 K.level 0 _ _ _
          (globalSystem8 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.Pred65 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.andLevelAbsInlDep.1.smul_mul2 hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.le7; omega) (by norm_num))
  have x3 := globalSystem12 K.level zero_le_eq_gt.toFinset K.level.mulThresholdAdd
    (fun ω P => A.along P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => globalSystem83 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.andLevelCompAbsFalse ω).1.low hN (hN.one_le_pow4 60))) le_rfl
      fun P _ hP => hP.1
  have x4 := globalSystem38 K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using h8)
  have field19 := globalSystem9 K.level _ _ _ _ (globalSystem9 K.level _ _ _ _ x2 x3) x4
  have hU : ((Finset.univ : Finset (StructDepFin K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (card_depBool_dep_le_pow_and_card hN hs).2.1
  have h9 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_le_pow2 (show 1 ≤ 15 by norm_num)
  have hC : (zero_le_eq_gt.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le zero_le_eq_gt).trans h6) h9
  have h10 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.pow_le_pow2 (show 1 ≤ 20 by norm_num))
      hN.zero_lt24.le).trans hN.pow_mul_le
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.le197]) hμ
  have x5 := mul_le_mul_of_nonneg_right hU hμ
  have x6 := mul_le_mul hC hN.zeroLeMulThreshold.2.1 hN.zeroLeMulThreshold.1 (hN.zero_lt_pow3 15).le
  have x7 := mul_le_mul_of_nonneg_right (hN.mul_pow_le_pow2 (show 15 < 60 by norm_num)) hμ
  have h11 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.zero_lt_pow3 15).le hμ
  obtain ⟨q, hq, ⟨h14, x8⟩, x9, -⟩ :=
    globalSystem19 K.level _ _ field19 (hN.lt_card (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.field93 := (K.level.memFieldLe q hq).2
  have h15 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have x10 := hN.field_add_field_le
  have x11 := hN.field165.2.1
  have hzJ := hN.field165.2.2.1
  have h16 : K.divPowDef ≤ K.J := div_le_self hN.zero_lt24.le (hN.one_le_pow2 13)
  set m := ⌊(K.divPowDef - K.field79) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.divPowDef - K.field79) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) h15.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.divPowDef - K.field79 :=
    (le_div_iff₀ h15).1 (Nat.floor_le hpos)
  have hlo : K.divPowDef - K.field79 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h15).1 (Nat.lt_floor_add_one _)
  have h17 : 0 < m := Nat.floor_pos.2 ((one_le_div h15).2 (by linarith))
  refine ⟨q, m, ⟨hq, h17, by linarith, hhi, fun β i hi => ?_⟩, x9,
    fun ω hω => x8 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (one_le_mulPow_and hs _).2.1)
  have h18 : (m : ℝ) * Real.log (q : ℕ) + absInlEq20 K dep (eq4 K dep β i) + K.field79 ≤
      absInlEq20 K dep (eq4 K dep β (i + 1)) := by
    rw [absInl_dep_eq_field β hi1.le, absInl_dep_eq_field β hi1]
    push_cast
    linarith
  exact h14 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ h18 (by linarith [hN.field165.1])

end ExplicitBounds2.ZeroZero2
