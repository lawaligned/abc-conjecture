import Arithmetic.ExplicitBounds.ZeroZero.GeZeroAbsFalseDep
import Arithmetic.ExplicitBounds.ZeroZero.LogMul
import Arithmetic.ExplicitBounds.ZeroZero.AndLevelAbsEqSmulIff

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem mul_add_mul_add_mul_add_one (h : K.LeZeroLt) {ℓ N X₀ arg79 : ℝ} (hN : 1 ≤ N)
    (h6 : ℓ ≤ K.divPowDef) (h9 : 0 ≤ X₀)
    (h10 : K.divPowDef * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J / 2) (h11 : 0 ≤ arg79)
    (h14 : arg79 ≤ N * (K.Q * K.lamDefEq)) :
    ℓ * (N * K.fn171 50 * X₀ + K.fn171 60 * (arg79 + 2 * (N * K.fn171 50)) + 1) ≤
      N * ((K.fn171 9 - 2 * K.fn171 10) * K.lamDefEq * K.J) := by
  have tendstoAtTop := h.zero_lt24
  have isHomogeneousSubOne2 := h.zero_lt_lamDef
  have h15 : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.lamDefEq * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have h16 : (K.Q : ℝ) ^ 8 * K.fn171 50 = K.fn171 42 := h.pow_mul_eq rfl
  have h8 : (K.Q : ℝ) ^ 31 * K.fn171 73 = K.fn171 42 := h.pow_mul_eq rfl
  have eL : K.divPowDef * K.fn171 60 = K.fn171 73 * K.J := K.divPow_mul_eq_add 60
  have x2 := (h.zero_lt27 50).le
  have x3 := (h.zero_lt27 60).le
  have b₁ : ℓ * (N * K.fn171 50 * X₀) ≤ K.fn171 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h6 h9).trans h10
    calc ℓ * (N * K.fn171 50 * X₀) = N * K.fn171 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.fn171 50 * ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg h15 x2)
      _ = K.fn171 42 * P / 2 := by rw [← h16]; ring
  have b₂ : ℓ * (K.fn171 60 * (arg79 + 2 * (N * K.fn171 50))) ≤ K.fn171 42 * P := by
    have h17 : K.fn171 50 ≤ K.lamDefEq := K.zero_eq_lamDef ▸ h.le256 (by norm_num)
    have h18 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.mul_pow_le_pow2 (i := 1) (j := 31) (by norm_num)
      linarith [h.one_le21, pow_one (K.Q : ℝ)]
    calc ℓ * (K.fn171 60 * (arg79 + 2 * (N * K.fn171 50)))
        ≤ K.divPowDef * (K.fn171 60 * (N * (K.Q * K.lamDefEq) + 2 * (N * K.lamDefEq))) :=
          mul_le_mul h6 (mul_le_mul_of_nonneg_left (by nlinarith) x3)
            (mul_nonneg x3 (add_nonneg h11 (mul_nonneg zero_le_two (mul_nonneg h15 x2))))
            h.zero_lt_divPow.le
      _ = K.fn171 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.lamDefEq) * eL
      _ ≤ K.fn171 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h18 (h.zero_lt27 73).le) hP0
      _ = K.fn171 42 * P := by rw [← h8]; ring
  have b₃ : ℓ ≤ K.fn171 42 * P := by
    have h19 : K.divPowDef ≤ K.J := div_le_self tendstoAtTop.le (h.one_le_pow2 13)
    have h1 : 1 ≤ K.fn171 42 * N * K.lamDefEq :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le25 (by norm_num)) hN) h.one_le_lamDef
    calc ℓ ≤ K.J := h6.trans h19
      _ ≤ K.fn171 42 * N * K.lamDefEq * K.J := le_mul_of_one_le_left tendstoAtTop.le h1
      _ = K.fn171 42 * P := by ring
  have hm : 2 * K.fn171 10 + 3 * K.fn171 42 ≤ K.fn171 9 := by
    have c₁ := h.mul_le17 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mul_le17 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.le256 (i := 9) (j := 41) (by norm_num)
    linarith [h.zero_lt27 10, h.zero_lt27 42]
  have x4 := mul_le_mul_of_nonneg_right hm hP0
  have x5 := mul_nonneg (h.zero_lt27 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem loc_eq_gt_eq {σ : Type} [Finite σ] (Z : σ → omegaImpVariable) (eqGt5 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (ModP.Loc.piProd eqGt5).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem absEq_dep_eq_absEq (z : ι → ℤ) (E : bool dep → omegaImpVariable) (α : bool dep) (ω : Omega) :
    G.absEqGt dep z E α ω = G.absEqGt dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem absEq_dep_eq_dep_eq (z : ι → ℤ) (E : bool dep → omegaImpVariable) :
    G.absEqGt dep z E = fun α ω => G.absEqGt dep z (fun α' => E α' ω) α :=
  funext₂ (absEq_dep_eq_absEq z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem permuteDef_absEq_dep_eq (g : RenamingGroup) (z : ι → ℤ) (E : bool dep → omegaImpVariable) :
    permuteDefUpdateEq g (G.absEqGt dep z E) = G.absEqGt dep z (permuteDefUpdateEq g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace MemPosZero
variable {R : FinsetCoordIdxFinset K dep τ} {q : Nat.Primes} {m : ℕ}

theorem structDep_absInl_dep_comp (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    StructDepImp K q (R.fn77 q m) R.fn116 (absInlEq20 K dep ∘ absFalseEqGtDep K dep τ) := by
  intro N s t y hN hst hy
  have x2 := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg x2
  have h6 : (m : ℝ) * Real.log (q : ℕ) ≤ K.divPowDef := hg.hi.trans (by linarith [h.field165.1])
  obtain ⟨a, x3, x4, x5, x6⟩ :=
    ge_zero_absFalse_dep h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.AndLevelMul R.Z a y (N * K.fn171 50) 10 (K.Q ^ 10) :=
    hy.andLevel h (injective_absFalse_dep hs) x3 x4
  have x7 := (K.eqGt_level_zero_and h (Z' := R.Z) 1 R.locAnd (fun x => (absInl_dep_mem_sizes h x).2)
    (card_depBool_dep_le_pow_and_card h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.mul_pow_le_pow3 (i := 10) (j := 59) (by norm_num)
    have := h.one_le_pow4 10
    omega
  have hip := (abs_le.1 (hya.aux434 h x7 R.andLevelAbsInlDep le_rfl (by norm_num) hc).2.1).1
  have h9 := ((A.pl q).dist_pow_le_dist_of_inner__average y ((m : ℝ≥0) • R.y₀)).1
  rw [RFiltration.smul_average_eq_smul, MetricCone.inner__smul_eq_mul_inner_2, NNReal.coe_natCast] at h9
  have x8 := mul_add_mul_add_mul_add_one h (Nat.one_le_cast.2 hN) h6 (X₀ := NSEqGtExists.sqrtEqGt K.level
      (absInlEqGtDep K dep τ) 0)
    (Real.sqrt_nonneg _) (divPow_mul_sqrtEq_level h hs) (arg79 := NSEqGtExists.sqrtEqGt
        K.level a 0)
    (Real.sqrt_nonneg _) x5
  have := mul_le_mul_of_nonneg_left h9 x2
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold FinsetCoordIdxFinset.fn77
  linarith

theorem existsImp_eq_gt_mul (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    ExistsImpImpExists K q (fun l => m * mulPowAdd K τ l) (R.fn77 q m) R.fn116 := by
  obtain ⟨-, -, -, -, x2, -, -, -, -, x3, hComp, -, -, -, -, -, -, -, -, -, -, -, -, x4,
    x5, -, -, -, -, -⟩ := fintypeImp39
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨x6, x7, x8⟩ := hg.eqGt29 h hs
  have eqGt5 : ∀ α, Loc (R.Z α) := R.locAnd.1
  have hπ := h.zeroLtAnd.1
  have h9 : InjectiveAndNe (fun β : Struct4 dep => (.inr (β, false) : DepBoolDep K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h10 : ∀ β : Struct4 dep, |((y (G.Struct4.eq38 β) : ℤ) : ℝ)| *
      Real.exp (absInlEq20 K dep (.inr (β, true)) + K.field79) ≤
        Real.exp (absInlEq20 K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.Struct4.eq38 β) : ℤ) : ℝ)| * Real.exp (K.field79 + K.field79)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.field79 + K.field79) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.field79) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.field50 := Real.exp_le_exp.2 h.field165.2.2.2.1
  obtain ⟨x9, h11⟩ := h.pred_permuteDef_eqGt_addSum (fun β => y (G.Struct4.eq38 β)) h9
    hs.cardStructDep R.locAnd h10
  change Pred48 _ (eqGtDef (addSumStructDep K dep y) R.Z) _ at h11
  have p3 : Pred48 (permuteDefUpdateEq x9 (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := x2 _ _ _ h11 fun (x : StructDepFin K dep) v => v (.inl x)
    simp only [eqGtDef, addSum_dep_inl_eq] at this
    exact this
  have h14 : dist (x9 • R.fn77 q m) (R.fn77 q m) ≤ m * (3 * K.fn171 60) :=
    hg.dist_smul_le_mul2 h hs x9 (p3.trans (by linarith))
  refine ⟨x6⁻¹ * x9 * x6, ?_, ?_⟩
  ·
    set Λ := R.fn77 q m
    have hdist : dist ((x6⁻¹ * x9 * x6) • Λ) Λ ≤ 2 * dist (x6 • Λ) Λ + dist (x9 • Λ) Λ := by
      calc dist ((x6⁻¹ * x9 * x6) • Λ) Λ = dist (x9 • x6 • Λ) (x6 • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul x6, smul_inv_smul]
        _ ≤ dist (x9 • x6 • Λ) (x9 • Λ) + dist (x9 • Λ) Λ + dist Λ (x6 • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (x6 • Λ) Λ + dist (x9 • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have h15 : (m : ℝ) * Real.log (q : ℕ) ≤ K.divPowDef :=
      hg.hi.trans (by linarith [h.field165.1])
    have h16 : K.divPowDef * ((K.Q : ℝ) ^ 2 * K.lamDefEq) = K.fn171 11 * K.J := by
      have h1 := K.divPow_mul_eq_add 0
      have h2 : (K.Q : ℝ) ^ 2 * K.fn171 13 = K.fn171 11 := h.pow_mul_eq rfl
      rw [K.zero_eq_lamDef] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have h8 := K.divPow_mul_eq_add 60
    have h17 : K.fn171 73 ≤ K.fn171 11 := h.le256 (by norm_num)
    have h18 : 100 * K.fn171 11 ≤ K.fn171 10 := h.mul_le17 (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lamDefEq) + 3 * K.fn171 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.zero_lt_pow3 2).le h.zero_lt_lamDef.le))
        (mul_nonneg (by norm_num) (h.zero_lt27 60).le)
    calc Real.log (q : ℕ) * dist ((x6⁻¹ * x9 * x6) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lamDefEq)) +
            m * (3 * K.fn171 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lamDefEq) + 3 * K.fn171 60) := by
          ring
      _ ≤ K.divPowDef * (4 * ((K.Q : ℝ) ^ 2 * K.lamDefEq) + 3 * K.fn171 60) :=
          mul_le_mul_of_nonneg_right h15 hB
      _ = (4 * K.fn171 11 + 3 * K.fn171 73) * K.J := by
          linear_combination 4 * h16 + 3 * h8
      _ ≤ K.fn171 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.zero_lt27 11]) h.zero_lt24.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have p4 : Pred48 (permuteDefUpdateEq x6 R.fn116)
        (fun α ω => eqGt11 K dep τ u (fun α' => R.Z α' ω) (absFalseEqGtDep K dep τ α)) (K.π / 4) :=
      x2 _ _ _ x7 fun α v => v (absFalseEqGtDep K dep τ α)
    have h19 : ∀ α, Loc (permuteDefUpdateEq x6 R.fn116 α) := fun α => (eqGt5 _).permute x6
    have h20 : ∀ α, Loc ((fun α ω => eqGt11 K dep τ u (fun α' => R.Z α' ω)
        (absFalseEqGtDep K dep τ α) : bool dep → omegaImpVariable) α) :=
      fun α => loc_eq_gt_eq R.Z eqGt5 fun v => eqGt11 K dep τ u v (absFalseEqGtDep K dep τ α)
    have E2 := x3 _ _ _ x9 h19 h20 p4
    have h22 : Pred48 (permuteDefUpdateEq x9
        fun α ω => eqGt11 K dep τ u (fun α' => R.Z α' ω) (absFalseEqGtDep K dep τ α))
        (fun α ω => eqGt11 K dep τ u (addSumStructDep K dep y fun α' => R.Z α' ω) (absFalseEqGtDep K dep τ α))
        (K.π / 4) :=
      x2 _ _ _ h11 fun α v => eqGt11 K dep τ u v (absFalseEqGtDep K dep τ α)
    have h24 : (fun α (ω : Omega) => eqGt11 K dep τ u (addSumStructDep K dep y fun α' => R.Z α' ω)
          (absFalseEqGtDep K dep τ α)) =
        G.absEqGt dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * mulPowAdd K τ l))
          (fun α ω => eqGt11 K dep τ u (fun α' => R.Z α' ω) (absFalseEqGtDep K dep τ α)) := by
      funext α ω
      rw [absEq_dep_eq_absEq]
      simp only [pow_mul, ← hu]
      exact congrFun (eqGt_dep_addSum_dep hs u y fun α' => R.Z α' ω) α
    rw [h24] at h22
    have E6 := x2 _ _ _ (x4 _ _ _ p4) fun α v =>
      G.absEqGt dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * mulPowAdd K τ l)) v α
    rw [← absEq_dep_eq_dep_eq, ← absEq_dep_eq_dep_eq] at E6
    have T := x5 _ _ _ _ _ (x5 _ _ _ _ _ E2 h22) E6
    have h25 : ∀ α, Loc (permuteDefUpdateEq x9 (permuteDefUpdateEq x6 R.fn116) α) :=
        fun α => ((eqGt5 _).permute x6).permute x9
    have h26 : ∀ α, Loc (G.absEqGt dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * mulPowAdd K τ l))
        (permuteDefUpdateEq x6 R.fn116) α) := by
      intro α
      rw [absEq_dep_eq_dep_eq]
      exact loc_eq_gt_eq (permuteDefUpdateEq x6 R.fn116) h19 fun v =>
        G.absEqGt dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * mulPowAdd K τ l)) v α
    have E7 := x3 _ _ _ x6⁻¹ h25 h26 T
    have hInv : permuteDefUpdateEq x6⁻¹ (permuteDefUpdateEq x6 R.fn116) = R.fn116 := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : permuteDefUpdateEq (x6⁻¹ * x9 * x6) R.fn116 = permuteDefUpdateEq x6⁻¹ (permuteDefUpdateEq x9 (permuteDefUpdateEq x6
        R.fn116)) := by
      rw [hComp, hComp]
    rw [permuteDef_absEq_dep_eq, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end MemPosZero

end ExplicitBounds2.ZeroZero2
