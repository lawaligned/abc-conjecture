module

public import Arithmetic.CoreLib.NSStruct.BoxProdFinEq
public import Arithmetic.CoreLib.NSStruct.SumFinMulTheoremZero
import Arithmetic.CoreLib.NSAddLeAdd.MemUnit
import Arithmetic.CoreLib.RFiltration.InnerConstEqMul
import Arithmetic.CoreLib.LatticeSystem.PiProdMapBlockDiagonalEq

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace CoreLib
namespace NSStruct
open GlobalSystem LatticeSystem.Sub Matrix Closed2

theorem limUnder_sub_le_rel {T : Closed2} {S n : T.toLatticeSystem.Sub Unit} (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) :
    T.limUnderAtTopEqGtPow S n - T.toSubUnitFintype.fn269 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := NSAddLeAdd2.mem_unit7
  have lim := (tendsto_eq_gt_pow_powerOf_sub_atTop hS hn).sub (tendsto_eq_gt_pow_powerOf_sub_atTop hS ho)
  rw [limUnder_eq_zero2 hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨x2, hnφ⟩ := pow_powerOf_sub_mem hS hn φ
  obtain ⟨x3, h6⟩ := pow_powerOf_sub_mem hS ho φ
  have le : S ≤ T.powerOf (-φ) S := (powerOf_zero_eq2 hS.1).ge.trans (powerOf_le_powerOf2 (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.rel_le_rel4 T.o (n ⊔ S) (T.powerOf (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (NSAddLeAdd2.rel_ne6 (T.fintypeLe _ ho)
    ((mem_iff_rel_pow ((T.C _).sup_mem (T.fintypeLe _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.rel_le_rel3 _ le_sup_left)))) h₁
  have h₃ := eq_sub4 x3 x2
  have h₄ : 0 ≤ (T.rel (n ⊔ T.powerOf (-φ) S) (T.o ⊔ T.powerOf (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, h6, SubUnitFintype.eq_zero109]
  simp only [fn248, LatticeSystem.Sub.pow_unit_eq2] at h₃ ⊢
  linarith

variable {A : GlobalSystem} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def fn226 (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toLatticeSystem.Sub Unit :=
  (A.pl ℓ).T.powerOf (q * (R₀ - j)) ((A.pl ℓ).rFiltrationImp ((q : ℝ≥0) • y)).pt.1

theorem mem_unit8 (q j : ℕ) : fn226 ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := powerOf_mem _ ((A.pl ℓ).rFiltrationImp _).pt.2

theorem limUnder_inclOf_sub_eq (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.limUnderAtTopEqGtPow (A.inclOf ℓ S) (fn226 ℓ q y R₀ j) - (A.pl ℓ).T.toSubUnitFintype.fn269 (fn226 ℓ q y R₀ j) =
      A.inclOfOneDef ℓ S ((A.pl ℓ).eq55 ((q : ℝ≥0) • y)) + q * ((1 - FinSystem.dimOf S) * (R₀ - j - y.average)) := by
  have hν := ((A.pl ℓ).eq55 ((q : ℝ≥0) • y)).pt.2
  have e : fn226 ℓ q y R₀ j = (A.pl ℓ).T.powerOf (-(-(q * (R₀ - j - y.average)))) ((A.pl ℓ).eq55 ((q : ℝ≥0) • y)).pt.1 := by
    rw [Place2.one_eq_powerOf_average, ← powerOf_add_powerOf _ _ ((A.pl ℓ).T.fintypeLe _ ((A.pl ℓ).rFiltrationImp _).pt.2), RFiltration.smul_average_eq_mul, fn226]
    congr 1
    push_cast
    ring
  have fn269 : (A.pl ℓ).T.toSubUnitFintype.fn269 ((A.pl ℓ).eq55 ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).of_dist_le _ y).2.1
  rw [e, limUnder_powerOf_sub_eq (A.fintypeSubMemAnd ℓ S).1 hν, powerOf_eq_sub_mul _ hν, fn269, (A.fintypeSubMemAnd ℓ S).2, inclOfOneDef, Fintype.card_unit]
  push_cast
  ring

theorem inclOf_step_sub_map (hy : A.RangeStepFinite y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.inclOf ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ fn226 ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.fintypeSubMemAnd ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).rFiltrationRangeStep _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [RFiltration.smul_step_step hq₀, NNReal.coe_natCast, ← A.inclOfEqInclOf] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (map_smul_le_map _ _ _).trans (le_trans ?_
    ((powerOf_le_powerOf_iff _ ((A.pl ℓ).T.fintypeMemPowerOf _ _ hC) ((A.pl ℓ).T.fintypeLe _ ((A.pl ℓ).rFiltrationImp _).pt.2)).2 h₃))
  rw [← powerOf_add_powerOf _ _ hC, A.fn87 ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact powerOf_le_powerOf2 h₂ hC

theorem unit_eq_gt_mem_inclOf_one {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.inclOf ℓ (ProjLine.boxProd U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.inclOf ℓ (U j)).1 := by
  rw [inclOf_boxProd_eq_inf] at hx
  exact mem_pullback_eqOne_one.1 (mem_inf_one_iff.1 hx j (Finset.mem_univ j))

theorem inclOf_castMat_eq_inclOf {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.inclOf ℓ (fn144 (castMat ℚ g) y R₀ e) = (A.inclOf ℓ (boxProdFinEq y R₀ e)).map (ProjLine.linFactorZeroPow g e) := by
  have split : ProjLine.linFactorZeroPow g.adjugate e * ProjLine.linFactorZeroPow g e = 1 := by
    rw [← ProjLine.linFactor_mul_eq_linFactor_mul_linFactor, mul_adjugate, hg, one_smul, ProjLine.linFactor_one_matrix_fin_eq_one]
  rw [← inclOf_aux_eq_inclOf ℓ split, fn144]
  exact congrArg (fun t => A.inclOf ℓ (LatticeSystem.Sub.map t _)) (ProjLine.linFactor_map_eq_linFactor_map (Int.castRingHom ℚ) g e).symm

variable (d : DegreeFn A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem mul25 (hΓ : A.Struct70 Γ) (hy : A.RangeStepFinite y) (hz : A.RangeStepFinite z) (hR : ProjLine.IntegralIn z R₁) (hg : g.det = 1)
    (le : Γ ≤ fn144 (castMat ℚ g) y R₀ e)
    (top : aux23 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux51 Γ (ProjLine.boxProdFinMulEqGt z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * ProjLine.linFactorZeroPow g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, dimOfSubDimOf z R₁ j * (R₀ - j - y.average) ≤
      A.relInclOfMapCastMatInclOf ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux51 Γ (ProjLine.boxProdFinMulEqGt z R₁)) := by
  have fin := relIncl_ne ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (struct_aux2 hΓ (struct_boxProd2 fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.inclOf ℓ Γ).map r ≤ (A.inclOf ℓ (boxProdFinEq y R₀ e)).map (r * ProjLine.linFactorZeroPow g e) := by
    rw [← LatticeSystem.Sub.map_eq_map_mul, ← inclOf_castMat_eq_inclOf ℓ hg]
    exact map_le_map2 r ((A.inclOf ℓ).mono le)
  have coords := (A.pl ℓ).T.sum_rel_le_rel (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => fn226 ℓ (padicValInt ℓ u) y R₀ j ⊔ A.inclOf ℓ (z.step (R₁ - j)))
    (X := (A.inclOf ℓ Γ).map r ⊔ A.inclOf ℓ (ProjLine.boxProdFinMulEqGt z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := mem_one_iff_exists_mem_one_exists.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact mem_one_iff_exists_mem_one_exists.2 ⟨_, eq_gt_mem_one3 j (unit_eq_gt_mem_inclOf_one ℓ hc) fun i => inclOf_step_sub_map ℓ hy hu hℓ (dvd j i), _,
        unit_eq_gt_mem_inclOf_one ℓ hs j, rfl⟩
  have tau : A.relInclOfMap ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux51 Γ (ProjLine.boxProdFinMulEqGt z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.inclOf ℓ Γ).map r ⊔ A.inclOf ℓ (ProjLine.boxProdFinMulEqGt z R₁)) := by
    rw [relInclOfMap, show LatticeSystem.Sub.map _ _ = _ from top, inclOf_top_eq, A.fintypeSub2, oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq]
  rw [← tau] at coords
  rw [eq_sum_mem_ioc ℓ hR _ ((A.pl ℓ).of_dist_le _ y).2.1, sum_mem_ioc_sub_eq_sum_mem2 R₁ fun a => A.inclOfOneDef ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (limUnder_inclOf_sub_eq ℓ _ j _).ge.trans
    (limUnder_sub_le_rel (A.fintypeSubMemAnd ℓ _).1 (mem_unit8 ℓ _ _))

theorem mul_add_log_mul (hΓ : A.Struct70 Γ) (hy : A.RangeStepFinite y) (hz : A.RangeStepFinite z) (hR : ProjLine.IntegralIn z R₁) (hg : g.det = 1)
    (le : Γ ≤ fn144 (castMat ℚ g) y R₀ e)
    (top : aux23 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux51 Γ (ProjLine.boxProdFinMulEqGt z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * ProjLine.linFactorZeroPow g e) j i) :
    A.mul2 u z y + Real.log u * ∑ j, dimOfSubDimOf z R₁ j * (R₀ - j - y.average) ≤ ∑ ℓ ∈ fn268 u, Real.log ℓ *
      A.relInclOfMapCastMatInclOf ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux51 Γ (ProjLine.boxProdFinMulEqGt z R₁)) := by
  rw [mul_eq_sum_mem3 hu, ← sum_mem_log_mul_padicValInt_eq_log hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [logMulPadicValInt, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mul25 ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_iff_dvd hu).1 hℓ))) (Real.log_natCast_nonneg _)

end NSStruct
end CoreLib
