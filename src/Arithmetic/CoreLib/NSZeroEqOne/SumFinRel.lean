module

public import Arithmetic.CoreLib.NSZeroEqOne.AlongMem
public import Arithmetic.CoreLib.NSZeroEqOne.NonnegZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSZeroEqOne
open LatticeSystem LatticeSystem.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def eqGtEq6 (x : ρ → VarPath CoordIdx) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : ImpImp4 CoordIdx ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).rescaleBy ξ) fun _ => VarPath.trivObj, elimEqGt4 n b ξ ϑ⟩

def expExp_posTheorem (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem expExp_ne_zero (t : ℝ) : expExp_posTheorem t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : Full} {x : ρ → VarPath CoordIdx} (hx : ∀ j, (x j).IsTame) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : ZeroEqOne (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (h6 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem eqGt_exp_andAnd_isTame (t : ℝ) : (eqGtEq6 x b v (Real.exp t) ϑ).AndAnd VarPath.IsTame := by
  refine ⟨?_, existsEq_fromCols_one_matrix v⟩
  rintro (j | i)
  · exact plusImp_isTame_varPath_imp.scale (hx j) (Real.exp_pos t)
  · exact plusImp_isTame_varPath_imp.zero

omit [Fintype ρ] in
include hx in
theorem eq_gt_eqGt_exp (t : ℝ) :
    (fun i => Z.F ((eqGtEq6 x b v (Real.exp t) ϑ).x i)) = elimEqGtSmulEq n (fun j => Z.F (x j)) (expExp_posTheorem t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp Z.model (hx j) (expExp_ne_zero t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)

def sumFinRel (D : Z.Local2 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.inclOf2.inclOf (S (i + 1)))
    (D.R.T.window ϑ (D.inclOf2.inclOf (S i) ⊔ along (fun j => v j i) D.R.T.o))

def sumRelWindow (D : Z.Local2 ℓ) (x : ρ → VarPath CoordIdx) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.powerOfExpMul (x j) (b j) t) (D.R.T.window φ (D.R.fn201 (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_sumRel_atTop_zero (φ : ℝ) : Tendsto (sumRelWindow D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.powerOfExpMul (x j) (b j) t) (D.R.T.window φ (D.R.fn201 (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (Closed2.memAnd_range_existsMem_range (fun t => (D.R.T.C Unit).inf_mem mem54 (D.R.T.fintypeMemPowerOf _ _
      (D.R.T.fintypeLe _ (D.R.mem63 (plusImp_isTame_varPath_imp.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone_powerOf plusImp_isTame_varPath_imp (Z.model.fintypeDecidable47 hℓ).field133 (Z.finsetVar_isTame hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendsto_sumFin_atTop_sum : Tendsto (sumFinRel D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.inclOf2.inclOf (S (i + 1)))
    (D.inclOf2.inclOf (S i) ⊔ along (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (Closed2.tendsto_eq_gt_rel3 (D.inclOf2.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.inclOf2.pure (S i)).1.1 (along_mem _ mem54))).congr fun φ => ?_
  rw [Closed2.window, sup_comm]
  exact D.R.T.toLatticeSystemRelFintypeSubImp.rel_eq_rel6 le_sup_right _

include hx h in
theorem rel_eqGt_exp_eq (h6 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((fn46 (eqGtEq6 x b v (Real.exp t) ϑ).v fun i => D.R.T.powerOf (-(eqGtEq6 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((eqGtEq6 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.inclOf2.inclOf (S 0)) (fun i : Fin n => along (fun j => v j i) D.R.T.o) ϑ) ≤ sumRelWindow D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.powerOf (ϑ * ((i : ℕ) + 1)) (along (fun j => v j i) D.R.T.o) with hY
  have h8 : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.zeroLeImpFintypeMem _ (by positivity) _ (along_mem _ mem54)).trans (along_le_pow _ _)
  have e : (fn46 (eqGtEq6 x b v (Real.exp t) ϑ).v fun i => D.R.T.powerOf (-(eqGtEq6 x b v (Real.exp t) ϑ).β i)
      (D.R.U ((eqGtEq6 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ fn46 1 fun j => D.R.powerOfExpMul (x j) (b j) t := by
    simp only [eqGtEq6, fromCols_eq, elimEqGt4, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have fn17 : (fn46 v fun i : Fin n => D.R.T.powerOf (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, powerOf_along_eq_powerOf_along _ _ mem54, fn46]
    rw [fn17, sup_comm, sup_inf_assoc_of_le _ h8, one_matrix_pow_eq]
    rfl
  have h9 : Y ≤ low (D.inclOf2.inclOf (S 0)) (fun i : Fin n => along (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toLatticeSystemRelFintypeSubImp.rel_eq_rel6 h9]
  refine (rel_le_sum_rel _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ ?_) (D.R.T.toLatticeSystemRelFintypeSubImp.rel_le_rel6 _ _ _)
  rw [Closed2.window, LatticeSystem.Sub.map3, pow_unit_eq2]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.isTameImpInclOf _ _ (hx j)]
    refine (inclOf_along_le_inclOf D.inclOf2 _ _).trans (D.inclOf2.inclOf.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (along_eq_gt_le (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (along · _) (eq_gt_fromCols_one v j)
  · rw [Closed2.powerOf_pow_eq_powerOf _ mem54]
    exact along_le_pow _ _

include hx h h6 hℓ in
theorem sumFin_le_ofReal_eqGt (t : ℝ) : sumFinRel D v S ϑ ≤
    ENNReal.ofReal (Z.J (eqGtEq6 x b v (Real.exp t) ϑ) - Z.Δ ℓ (eqGtEq6 x b v (Real.exp t) ϑ)) +
      sumRelWindow D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := eq_gt8 hℓ D (eqGt_exp_andAnd_isTame hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [eq_gt_eqGt_exp hx] at hB
  have hpure := fun k => (D.inclOf2.pure (S k)).1
  have h₁ := sum_fin_rel_add (P := fun k => D.inclOf2.inclOf (S k))
    (V := fun i : Fin n => along (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.inclOf2.inclOf.monotone (h.mono hik hk)) (fun i => along_mem _ mem54) (fun i => ?_) h6.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toLatticeSystemRelFintypeSubImp.rel_le_rel_add_rel _ _ _).trans (add_le_add ?_ (rel_eqGt_exp_eq hx h D h6.le t)))
    exact (D.R.T.toLatticeSystemRelFintypeSubImp.rel_le_rel2 _ _ _).trans hrel.le
  · have ho : D.inclOf2.inclOf (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.inclOf2.inclOf_top_eq Z.rep.mass).trans (pow_unit_eq2 _)
    rw [← ho]
    exact (inclOf_along_le_inclOf D.inclOf2 _ _).trans (D.inclOf2.inclOf.monotone (h.along_eq_gt_top i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((Closed2.powerOf_le_powerOf_iff _ (hpure k).1 (D.inclOf2.pure _).1.1).2
      (D.inclOf2.inclOf.monotone (h.le_eqGt_fromCols_one (expExp_ne_zero t) h6 hk le_rfl))).trans h₂
  · exact (D.R.T.zeroLeImpFintypeMem _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h h6 in
theorem sum_mem_ofReal_log (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ absZeroLe (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FinSystem.dimOf ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * sumFinRel (D ℓ) v S ϑ ≤
        ENNReal.ofReal (sumMulLog (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have h8 : ∀ᶠ t in atTop, ∀ j, FinSystem.dimOf ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      FinSystem.dimOf ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_eq_gt_dimOf _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have h9 : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * sumRelWindow (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendsto_sumRel_atTop_zero hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (h8.and h9).exists
  have hs := eqGt_exp_andAnd_isTame hx (b := b) (v := v) (ϑ := ϑ) t
  set s := eqGtEq6 x b v (Real.exp t) ϑ with x2
  obtain ⟨sh, w, x3, hw, hle⟩ := Z.model.struct4.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have h10 : ∀ β', fn254 (Matrix.fromCols 1 v) (elimEqGtSmulEq n (fun j => Z.F (x j)) (expExp_posTheorem t)) (elimEqGt4 n b (expExp_posTheorem t) ϑ) +
      ∑ i, sh i * (β' i - elimEqGt4 n b (expExp_posTheorem t) ϑ i) ≤
      fn254 (Matrix.fromCols 1 v) (elimEqGtSmulEq n (fun j => Z.F (x j)) (expExp_posTheorem t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.defRescaleByImpImp β') := x3 β'
    rw [eq_gt10 hs, eq_gt10 (s := s.defRescaleByImpImp β') hs] at this
    rw [← eq_gt_eqGt_exp hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, mem_absZero hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.inl_le_dimOf_step (expExp_ne_zero t) h6 Z.rep.mass h10 j).trans (h₁ j)
    · exact (h.inr_le_dimOf_add (expExp_ne_zero t) h6 Z.rep.mass h10 i).trans (le_add_of_nonneg_right hε.le)
  · have h11 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have tendstoAtTop : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.struct4.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * sumRelWindow (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (h11 ℓ), ← mul_add]
          exact mul_le_mul_right (sumFin_le_ofReal_eqGt hx h h6 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (sumMulLog s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (h11 ℓ) (tendstoAtTop ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end NSZeroEqOne
end CoreLib
