module

public import Arithmetic.CoreLib.ModP.BoxAddOne
public import Arithmetic.CoreLib.ModP.DistInjectiveCompMassAddOne
import Arithmetic.CoreLib.ModP.FilterEqGtLt
import Arithmetic.CoreLib.ModP.CondProjAverageEqZero
import Arithmetic.CoreLib.ModP.LowAddMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Pred28

theorem AlmostAll.le_add_mul_and {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PrimeWindow C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : AlmostAll ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ AlmostAll (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PrimeWindow C₀ J)
  set good : Finset (PrimeWindow C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine ZeroZero2.filter_eq_gt_lt _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have pow_mul_eq_gt : AlmostAll ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine aux233 _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PrimeWindow.le72 good
  exact (pow_mul_eq_gt.eq_gt_and hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem dist_condProj_le_mul_of_abs_lt (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxAddOne s n C₀ j) (G : A.M.F), One2 d 𝒮 B G (s.invPowDefDef a) (s.lam ^ c) → dist G (condProj B.Y G) ≤ 3 * s.invPowDefDef a := by
  filter_upwards [almostAll_lamInv_primeWindow_eq hA h₀ 1, pred_toInt_of_abs_neZero n (le_trans (by norm_num) h₀), Pred4.hat, zero_lt25 h₀, mul_lamInv_one_le_invPow 1 a,
    zero_lt_invPow_and_antitone_invPow_and, le254 4, mul_pow_le_lam 2 1, mul_lam_pow_le 1 c, le269 1] with s hd fn218 hat hP lamInvPow invPowDefDef ht hl tendstoAtTop hJ₁ 𝒮 j hj B G hG
  have size : s.eqEq16 n C₀ ≤ s.fn65 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have isUniform : IsUniform B.Y := (isUniform_paired_iff_isUniform.1 (B.isUniform (s.le187 ..) (s.le187 ..))).2.1
  have h8 := fn218 _ B.Y size isUniform
  refine dist_condProj_le B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvIs3 j hj.le).eqv) h8.1 g
  rw [show permute g (toInt B.Y) = toInt (permute g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have h9 : s.invPowDefDef a ≤ 1 / 4 := (invPowDefDef.2.1 ha).trans (by rw [Sc.invPowDefDef, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.eq_gt_and hG.lift).eq_gt_and read).aux355 (by linarith) hP
  obtain ⟨E, hE⟩ := hat h8 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.pushforwardEqRes p.1 (g • G)) (A.pushforwardEqRes p.1 G) ((𝒮 p).fn271 ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem nrm_condProj_pow_le {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.average = 0) (hG : G.average = 0) (h8 : dist y (condProj B.X y) ≤ κ)
    (h9 : dist G (condProj B.Y G) ≤ ε) (off : ∃ I, SupportedIn I G ∧ coordIdx q B.field84 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : inner_ z₀ (condProj B.Y G) ≤ inner_ u (condProj B.Y G)) (hu : |u.average| ≤ κ) (hκ : κ ≤ 1) (hm : nrm y + ϱ * nrm G + 1 ≤ m) :
    nrm (condProj B.X u) ^ 2 ≤ nrm y ^ 2 - (nrm z₀ ^ 2 - nrm u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (isUniform_paired_iff_isUniform.1 (B.isUniform hq hq')).2.2
  have arg48 : 0 ≤ κ := dist_nonneg.trans hz
  have h10 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨x2, x3⟩ := zeroZero_abs_dependsOnRV_and (X := A.M.F) B.X
  obtain ⟨x4, x5⟩ := zeroZero_abs_dependsOnRV_and (X := A.M.F) B.Y
  have neImpImp : ∀ x : A.M.F, inner_ x (condProj B.X y) = 0 → |inner_ x y| ≤ nrm x * κ := fun x hx => by
    simpa [hx] using (abs_inner__sub_inner_ x y (condProj B.X y)).trans (mul_le_mul_of_nonneg_left h8 (zero_le_nrm x))
  have h11 : |inner_ G y| ≤ nrm G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact neImpImp G (inner__eq_zero22 (Finset.disjoint_singleton_right.2 hX) (inPolar3 hG) hI
      (supportedIn_condProj (dependsOn_coordOf_coordIdx_finset_coordIdx_set q B.field84) y))
  have h14 := neImpImp _ (inner__eq_zero8 indep.symm (inPolar3 (condProj_average_eq_zero B.Y hG)) (dependsOnRV_condProj _ _) (dependsOnRV_condProj _ _))
  have h15 : nrm (condProj B.Y G) ^ 2 = nrm G ^ 2 - dist G (condProj B.Y G) ^ 2 := nrm_proj_pow_eq x4 x5 G
  have short : nrm (condProj B.Y G) ≤ nrm G := nrm_proj_le_nrm x4 x5 G
  have low : ϱ * nrm (condProj B.Y G) ^ 2 - 2 * κ * nrm (condProj B.Y G) ≤ inner_ u (condProj B.Y G) := by
    have self : inner_ G (condProj B.Y G) = nrm (condProj B.Y G) ^ 2 := (proj_mem_and_inner_ x4 x5 G).2.1
    have box := inner__add_inner__inner_ (condProj B.Y G) y (ϱ • G)
    have subLe := (inner__sub_inner__le_nrm_mul_dist (condProj B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (zero_le_nrm _))
    rw [inner__smul_eq_mul_inner_2, inner__eq_inner_ _ G, self] at box
    rw [inner__eq_inner_ _ z₀] at subLe
    linarith [(abs_le.1 h14).1]
  have h16 : _ ≤ nrm (condProj B.Y u) ^ 2 := pow_mul_nrm_pow x4 x5 (dependsOnRV_condProj B.Y G) h10 (by positivity) low
  have split : nrm (condProj B.X u) ^ 2 + nrm (condProj B.Y u) ^ 2 ≤ nrm u ^ 2 + nrm (projAbsRenSmul u) ^ 2 :=
    one_one2 zeroZero_abs_renSmul_and.1 zeroZero_abs_renSmul_and.2 x2 x3 x4 x5 (fun x hx => by
      rw [show Convexity.proj _ x = projAbsRenSmul x from condProj_eq_projAbs indep hx]
      exact (proj_mem_and_inner_ zeroZero_abs_renSmul_and.1 zeroZero_abs_renSmul_and.2 x).1) u
  have inv : nrm (projAbsRenSmul u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (zero_le_nrm _) ((nrm_projAbs_le_nrm_projAbs u).trans hu) 2
  have h17 := nrm_pow_eq_nrm_pow_add_nrm y (ϱ • G)
  have h18 := nrm_le_nrm_add_nrm y (ϱ • G)
  rw [nrm_smul_eq_mul_nrm] at h17 h18
  rw [inner__smul_eq_mul_inner_2, inner__eq_inner_ y] at h17
  have up : nrm z₀ ^ 2 ≤ (nrm (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (zero_le_nrm _) ((nrm_le_nrm_add_dist _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (condProj B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg h9 2
  have y₀ := zero_le_nrm y
  have G₀ : 0 ≤ ϱ * nrm G := mul_nonneg h10 (zero_le_nrm G)
  have e₁ : κ * (ϱ * nrm (condProj B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * nrm (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * inner_ G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 h11).2 h10
    have : κ * (ϱ * nrm G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [h15] at h16
  linarith
omit hA in
private theorem injective_addOne_comp_and : ∀ᶠ s : Sc in abs5, ∀ (r : ℕ) (z : Fin (s.powMulDef C₀ + 1) → A.M.F)
    (err : PrimeWindow C₀ s.J → (Fin (2 * r) → Fin (s.powMulDef C₀ + 1)) → ℝ), (r : ℝ) * s.fn55 16 ≤ s.lam ^ 4 →
    (∀ i, StepEqStepMulDiv (z i) (s.fn55 16) (r * s.fn55 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.fn55 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (addOneDefBoxOmega ℚ ∘ σ) ∧
      nrm (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ 0) ^ 2 -
        (𝔼 i, inner_ (z i) (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ (addOneDefBoxOmega ℚ i))) ≤ 1 ∧
      AlmostAll (s.lamInvPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (addOneDefBoxOmega (AlgebraicClosureZModOne p.1) ∘ σ) ∧
        ∀ v, addOneDefBoxOmega (AlgebraicClosureZModOne p.1) (σ v) ≠ 0 := by
  filter_upwards [pow_of_abs h₀, le_lam 11, zero_lt25 h₀, zero_lt_invPow_and_antitone_invPow_and] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.fn55 16 := by rw [← NNReal.coe_pos, eq354 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (addOneDefBoxOmega ℚ : Fin (s.powMulDef C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have fn130 : 5 * r * (s.fn55 16 : ℝ) ^ 2 ≤ 5 * s.lamInvPow 12 :=
    calc 5 * r * (s.fn55 16 : ℝ) ^ 2 = 5 * (s.fn55 16 * (r * s.fn55 16)) := by ring
      _ ≤ 5 * (s.fn55 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.lamInvPow 12 := by rw [eq354 l₀.le, lamInv_add_mul_lam l₀ 12 4]
  have aux65 := (fin_mul_imp_nrm A.mass pos (pred_one_div_card inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans fn130
  have low : ∀ σ, -s.lam ^ 8 ≤ nrm (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ 0) ^ 2 -
      (𝔼 i, inner_ (z i) (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ (addOneDefBoxOmega ℚ i))) +
      injectiveCompPow A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ := fun σ => by
    have : (𝔼 i, inner_ (z i) (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ (addOneDefBoxOmega ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _)).trans
        (mul_le_mul (((hz i).2.nrm_le2 A.mass).1.trans hr) (((stepSub_injectiveComp_mul2 A.mass σ _).nrm_le2 A.mass).1.trans hr)
          (zero_le_nrm _) (by positivity))
    linarith [zero_le_injectiveComp2 A.mass (ν := addOneDefBoxOmega ℚ) (ϑ := s.fn55 16) (z := z) σ,
      sq_nonneg (nrm (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r z σ 0))]
  have mean : ∀ p : PrimeWindow C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveCompAnd (addOneDefBoxOmega (AlgebraicClosureZModOne p.1)) σ)) ≤ 6 * s.lamInvPow 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have h8 : (𝔼 σ : Fin (2 * r) → Fin (s.powMulDef C₀ + 1), injectiveCompAnd (addOneDefBoxOmega (AlgebraicClosureZModOne p.1)) σ) ≤ _ :=
      fin_imp_injectiveComp_le (pred_fin_eq_gt (K := AlgebraicClosureZModOne p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.lamInvPow 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.lamInvPow 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.lamInvPow; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans fn130, h8.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := AlmostAll.le_add_mul_and _ (fun σ p => err p σ + 2 * injectiveCompAnd (addOneDefBoxOmega (AlgebraicClosureZModOne p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (zero_le_injectiveComp σ))) aux65 (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (AlmostAll.aux255 le_rfl mean)
  have t₁ : s.lamInvPow 12 * s.lam ^ 11 = s.lamInvPow 1 := lamInv_add_mul_lam l₀ 1 11
  have t₂ : s.lamInvPow 1 * s.lam = 1 := by rw [Sc.lamInvPow, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.lamInvPow 12 ≤ s.lamInvPow 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.lamInvPow 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.lamInvPow 12 + (5 * s.lamInvPow 12 + s.lam ^ 8) / s.lam ^ 11) / s.lamInvPow 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.lamInvPow 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : AlmostAll (s.lamInvPow 1) fun p => err p σ ≤ 1 ∧ Function.Injective (addOneDefBoxOmega (AlgebraicClosureZModOne p.1) ∘ σ) ∧
      ∀ v, addOneDefBoxOmega (AlgebraicClosureZModOne p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [zero_le_injectiveComp (ν := addOneDefBoxOmega (AlgebraicClosureZModOne p.1)) σ], injective_comp_and_ne (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.aux355 (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [zero_le_injectiveComp2 A.mass (ν := addOneDefBoxOmega ℚ) (ϑ := s.fn55 16) (z := z) σ]
omit hA in
private theorem dist_injectiveComp_res_one (a' : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxAddOne s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), One2 d 𝒮 B G ς D' → Struct43 d 𝒮 B y R D ε →
    LowAddMul d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → nrm y ≤ 2 * s.t * s.lam → (r : ℝ) * s.fn55 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : PrimeWindow C₀ s.J → (Fin (2 * r) → Fin (s.powMulDef C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.fn55 16 : ℝ) ^ 2) ∧ AlmostAll (ε + ς + s.lamInvPow 16) fun p =>
        StepSubEq (u p) (R + 2 * s.lam * s.t) ∧
        Struct49 (𝒮 p).T j (ε * s.lam + s.invPowDefDef a' * s.lam) (existsRenPermute B.X (condProj B.X (u p))) ∧
        ∀ σ, Function.Injective (addOneDefBoxOmega (AlgebraicClosureZModOne p.1) ∘ σ) →
          dist (injectiveCompSmul (A.res p.1).mass (addOneDefBoxOmega _) (s.fn55 16) r (fun i => B.g (i + 1) • A.pushforwardEqRes p.1 z₀) σ 0)
            ((𝒮 p).fn271 (u p)) ≤ √(err p σ) + (ε * s.lam + upperEndToNNRealDefToNNGe s.invPow s.lam * ς + 3 * s.lamInvPow 16) + 1 := by
  classical
  filter_upwards [dist_injectiveComp_mass_addOne n h₀ a', le254 3, le_lam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨fn136, card, good⟩ := (hy.shadow.eq_gt_and hG.lift).eq_gt_and hz.red
  have one : ∀ p : PrimeWindow C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.powMulDef C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.fn55 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ fn136 →
        StepSubEq u (R + 2 * s.lam * s.t) ∧ Struct49 (𝒮 p).T j (ε * s.lam + s.invPowDefDef a' * s.lam) (existsRenPermute B.X (condProj B.X u)) ∧
        ∀ σ, Function.Injective (addOneDefBoxOmega (AlgebraicClosureZModOne p.1) ∘ σ) →
          dist (injectiveCompSmul (A.res p.1).mass (addOneDefBoxOmega _) (s.fn55 16) r (fun i => B.g (i + 1) • A.pushforwardEqRes p.1 z₀) σ 0)
            ((𝒮 p).fn271 u) ≤ √(err σ) + (ε * s.lam + upperEndToNNRealDefToNNGe s.invPow s.lam * ς + 3 * s.lamInvPow 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ fn136
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, imp2⟩, lift⟩, red⟩ := good p hp
    have size : nrm (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := nrm_le_nrm_add_dist ((𝒮 p).fn271 (yo B.X)) (A.pushforwardEqRes p.1 y)
      rw [((𝒮 p).average_eq_average_and _).2, (pushforwardEq_average_eq_average p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + upperEndToNNRealDefToNNGe s.invPow s.lam * ς + 3 * s.lamInvPow 16) r (A.pushforwardEqRes p.1 z₀) sh range size hz.low hr
      ((stepSub_imp_stepSub_pushforwardEq p.1).2 hz.fn130) fun E hE => by
        have box := dist_dist2 (A.pushforwardEqRes p.1 y) (upperEndToNNRealDefToNNGe s.invPow s.lam • A.pushforwardEqRes p.1 G) ((𝒮 p).fn271 (yo B.X))
          (upperEndToNNRealDefToNNGe s.invPow s.lam • (𝒮 p).fn271 ((𝒮 p).T.G j E))
        rw [MetricCone.dist_smul_eq_mul_dist] at box
        rw [(𝒮 p).eq539, (𝒮 p).smul_eq_smul43]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (upperEndToNNRealDefToNNGe s.invPow s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, fn136, card, e₂⟩
private theorem nrm_pow_le_nrm (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxAddOne s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), One2 d 𝒮 B G (s.invPowDefDef a) (s.lam ^ c) →
    Struct43 d 𝒮 B y R D ε → LowAddMul d C₀ s y G R D' r z₀ → nrm y ≤ 2 * s.t * s.lam → nrm u ≤ s.lam ^ 4 →
    u.average = z₀.average → inner_ z₀ (condProj B.Y G) ≤ inner_ u (condProj B.Y G) → dist y' (condProj B.X u.average2) ≤ s.lamInvPow 16 →
    Ψ ≤ nrm z₀ ^ 2 - nrm u ^ 2 + 2 → nrm y' ^ 2 ≤ nrm y ^ 2 - Ψ + 40 * s.invPowDefDef a * s.lam ^ 2 := by
  filter_upwards [dist_condProj_le_mul_of_abs_lt hA h₀ a c ha, le254 3, mul_pow_le_lam 140 1, le_lam 10, one_le_invPow_mul a, zero_lt_invPow_and_antitone_invPow_and]
    with s one_invPow_lam_pow ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos imp2 hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := upperEnd_invPow_lam_le_mul_lam l₀.le (by linarith)
  have t₁ : s.lamInvPow 1 * s.lam = 1 := by rw [Sc.lamInvPow, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.lamInvPow 2 * s.lam = s.lamInvPow 1 := by simpa using lamInv_add_mul_lam l₀ 1 1
  have t₃ : s.lamInvPow 3 * s.lam = s.lamInvPow 2 := by simpa using lamInv_add_mul_lam l₀ 2 1
  have t₄ : s.lamInvPow 16 ≤ s.lamInvPow 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.lamInvPow 16 * s.lam ^ 4 ≤ s.lamInvPow 1 := (lamInv_add_mul_lam l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have h8 := anti.2.2.1 16
  have h6 : 10 * s.lamInvPow 1 ≤ 1 := by nlinarith
  have fn130 : 3 * s.lamInvPow 16 ≤ s.lamInvPow 2 := by nlinarith
  have h9 : nrm G ≤ s.t + 1 := (hG.rat.range.nrm_le2 A.mass).1
  have total : nrm y + upperEndToNNRealDefToNNGe s.invPow s.lam * nrm G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ h9 (zero_le_nrm G) (by positivity)
    nlinarith
  have field18 := nrm_condProj_pow_le B (s.le187 ..) (s.le187 ..) hy.rat.mean hG.rat.mean hy.distCondProjLe (one_invPow_lam_pow 𝒮 j hj B G hG)
    hG.off (hz.imp2.trans fn130) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.lamInvPow 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.lamInvPow 2 * (7 * s.t * s.lam) = s.lamInvPow 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.lamInvPow 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (upperEndToNNRealDefToNNGe s.invPow s.lam : ℝ) ^ 2 * (3 * s.invPowDefDef a) ^ 2 ≤ 36 * s.invPowDefDef a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (upperEndToNNRealDefToNNGe s.invPow s.lam : ℝ) ^ 2 * (9 * s.invPowDefDef a * s.invPowDefDef a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.invPowDefDef a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.invPowDefDef a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.invPowDefDef a * s.lam ^ 2 := by nlinarith
  have close : nrm y' ≤ nrm (condProj B.X u) + 3 * s.lamInvPow 16 := by
    have h₁ := (dist_condProj_le_dist2 B.X u.average2 u).trans_eq (dist_average_eq_abs_average_abs u)
    rw [mean] at h₁
    linarith [nrm_le_nrm_add_dist y' (condProj B.X u.average2), nrm_le_nrm_add_dist (condProj B.X u.average2) (condProj B.X u), hz.mean]
  have short : nrm (condProj B.X u) ≤ s.lam ^ 4 := (nrm_proj_le_nrm (zeroZero_abs_dependsOnRV_and B.X).1 (zeroZero_abs_dependsOnRV_and B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (zero_le_nrm _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short h8.le
  have e₆ : s.lamInvPow 16 * s.lamInvPow 16 ≤ s.lamInvPow 1 * s.lamInvPow 1 :=
    mul_self_le_mul_self h8.le (anti.2.2.2 (by norm_num))
  have e₇ : s.lamInvPow 1 * (10 * s.lamInvPow 1) ≤ s.lamInvPow 1 * 1 := by gcongr
  linarith
theorem zero_le_and_struct (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxAddOne s n C₀ j) (G y : A.M.F) (R D ε : ℝ), One2 d 𝒮 B G (s.invPowDefDef a) (s.lam ^ c) → Struct43 d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → nrm y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ Struct43 d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.invPowDefDef a') ∧
      nrm y' ^ 2 ≤ nrm y ^ 2 - Ψ + s.invPowDefDef a' * s.lam ^ 2 ∧ Eq10 B y G (s.invPowDefDef a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := of_exists_abs hA h₀ c
  obtain ⟨C₂, proj⟩ := add_and_abs (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, dist_injectiveComp_res_one (d := d) (n := n) h₀ a', injective_addOne_comp_and (A := A) h₀, dist_pushforwardEq_one_injectiveComp hA h₀,
    nrm_pow_le_nrm (n := n) hA h₀ (a' + 1) c (by omega), pow_of_abs h₀, le254 2, mul_pow_le_lam 4 1, le_lam 10, mul_lam_pow_le 3 (C₁ + 42),
    le269 2, zero_lt_invPow_and_antitone_invPow_and, mul_pow_mul_invPow_add_one_le 40 0 a', one_le_invPow_mul (a' + 1), mul_lamInv_one_le_invPow 4 (a' + 1)]
    with s label proj x2 nodes x3 drop sizes ht hl hl' tendstoAtTop hJ' anti invPowDefDef one lamInvPow
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have powerOf : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.fn55 16 := by rw [← NNReal.coe_pos, eq354 l₀.le]; exact anti.2.2.1 16
  have h6 : ∀ k, 1 ≤ k → s.lamInvPow k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.lamInvPow, pow_one, one_div]; gcongr)
  have x4 := h6 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at invPowDefDef hl
  have h8 := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.fn55 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, powerOf (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.fn55 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := x2 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepSub_imp_stepSub_smul _).2 hz.fn130) e₀ e₁
  have c₁ := powerOf (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := powerOf (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := x3 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.fn130 hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := aux276 (W := A.toFieldSystem) (addOneDefBoxOmega ℚ) (s.fn55 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).average = z₀.average := injectiveComp_average_eq_average A.mass pos inj z₀ hz.fn130 (fun i a => A.fintypeSubDimOf _ _ _) 0
  have small : |(ξ 0).average| ≤ 2 * s.lamInvPow 16 := mean ▸ hz.mean
  have range : StepSubEq (ξ 0) (r * s.fn55 16) := stepSub_injectiveComp_mul2 A.mass σ 0
  obtain ⟨y', rat, imp2, lift⟩ := proj 𝒮 B.X (ξ 0).average2 _ _ uo ⟨_, dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _⟩ (IsRat.average2 hA fin range)
    (by linarith [powerOf (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.powMulDef C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (addOneDefBoxOmega ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, powerOf (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), powerOf (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (Convexity.dist_proj_le_dist ((zeroZero_abs_dependsOnRV_and B.X).1.isClosedConvex (zeroZero_abs_dependsOnRV_and B.X).2) y' (dependsOnRV_condProj B.X _)).trans
      (imp2.trans (anti.2.2.2 (by norm_num)))
  ·
    have isUniform : IsUniform B.X := (isUniform_paired_iff_isUniform.1 (B.isUniform (s.le187 ..) (s.le187 ..))).1
    refine (((shadow.eq_gt_and good).eq_gt_and red).eq_gt_and lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqv_existsRen_and_existsRen isUniform (dependsOnRV_condProj B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.condProj B.X).mono (by linarith)
    have d₁ := (pushforwardEq p.1 (ξ 0).average2 (ξ 0)).trans_eq (dist_average_eq_abs_average_abs _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have h9 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have x5 := mul_le_mul_of_nonneg_right (upperEnd_invPow_lam_le_mul_lam l₀.le (by linarith)) h8.le
    have x6 := mul_le_mul_of_nonneg_right invPowDefDef l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [h6 21 (by norm_num)]
  ·
    have product : inner_ z₀ (condProj B.Y G) ≤ inner_ (ξ 0) (condProj B.Y G) :=
      inner__le_inner__injectiveComp A.mass pos inj z₀ _ hz.fn130 (fun i a => by
        rw [indic_smul_step_eq, ← inner_SmulEqInner_ (B.g (i + 1)) (RFiltration.indic (z₀.step a)), dependsOnRV_condProj B.Y G _ (B.permuteCoordOfField _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.nrm_le2 A.mass).1.trans hr') mean product
      imp2 (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right invPowDefDef (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.eq_gt_and red).eq_gt_and hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mul_abs_pred_true : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, powerOf (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := dist_smul_pushforwardEq_le p.1 mul_abs_pred_true (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.pushforwardEqRes p.1 z₀) (A.pushforwardEqRes p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.pushforwardEqRes p.1 z₀)]
    linarith [h6 21 (by norm_num)]

end CoreLib.ModP
