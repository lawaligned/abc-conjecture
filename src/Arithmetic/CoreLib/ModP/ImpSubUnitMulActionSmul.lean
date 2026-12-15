module

public import Arithmetic.CoreLib.ModP.SignEqTow067741One

@[expose] public section

noncomputable section
namespace CoreLib.ModP
open LatticeSystem Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def ImpSubUnitMulActionSmul (M : FinSystem.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ (ImpSubUnitMulActionSmul M) where
  smul g w i := (w i).mapEnd g.1
  one_smul w := funext fun i => Sub.mapEnd_one_eq (w i)
  mul_smul g g' w := funext fun i => Sub.mapEnd_mul_eq_mapEnd g.1 g'.1 (w i)

theorem ImpSubUnitMulActionSmul.smul_one_eq_one (g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (w : ImpSubUnitMulActionSmul M) (i : ℤ) : (g • w) i = (w i).mapEnd g.1 := rfl

theorem ImpSubUnitMulActionSmul.smul_eq_smul7 {g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} {w : ImpSubUnitMulActionSmul M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).mapEnd_one_eq2

namespace ImpIdemMulEqNe
variable (G : ImpIdemMulEqNe M)

def w₀ : ImpSubUnitMulActionSmul M := G.iSupGeDef
def ltLtSubDef : ImpSubUnitMulActionSmul M := fun i => G.ltLt (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ where
  val := G.aux43 fun i => (t : K) ^ c i
  inv := G.aux43 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.aux_mul_eq_aux_mul_aux, ← G.aux_one_eq_one2]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.aux_mul_eq_aux_mul_aux, ← G.aux_one_eq_one2]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem tor_one_eq_aux_eq_gt_pow (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.aux43 fun i => (t : K) ^ c i := rfl

theorem tor_mul_eq_tor (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_one_eq_aux_eq_gt_pow, tor_one_eq_aux_eq_gt_pow, tor_one_eq_aux_eq_gt_pow, ← G.aux_mul_eq_aux_mul_aux]
  congr 1
  funext i
  simp [mul_zpow]

theorem tor_add_eq_tor (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_one_eq_aux_eq_gt_pow, tor_one_eq_aux_eq_gt_pow, tor_one_eq_aux_eq_gt_pow, ← G.aux_mul_eq_aux_mul_aux]
  congr 1
  funext i
  simp [zpow_add₀]

theorem tor_smul_eq (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := ImpSubUnitMulActionSmul.smul_eq_smul7 fun _ => G.stab_aux _ _

theorem tor_smul_ltLt_eq (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.ltLtSubDef = G.ltLtSubDef := ImpSubUnitMulActionSmul.smul_eq_smul7 fun _ => G.stab_aux _ _

variable {G} {n : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ}

theorem one_mul_eq_sub (h₀ : n • G.w₀ = G.ltLtSubDef) (h₁ : n • G.ltLtSubDef = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mul_eq_mul6 (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.mapEnd_le_iff_not_mem (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.mapEnd_le_iff_not_mem (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem mul_tor_eq_tor (h₀ : n • G.w₀ = G.ltLtSubDef) (h₁ : n • G.ltLtSubDef = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.eq309 fun b => ?_)
  simp only [Units.val_mul, tor_one_eq_aux_eq_gt_pow, mul_assoc, G.aux_mul_eq_smul, mul_smul_comm, one_mul_eq_sub h₀ h₁]
  rw [← mul_assoc, G.aux_mul_eq_smul, smul_mul_assoc]
  simp
end ImpIdemMulEqNe

namespace ImpIdem
variable (S : ImpIdem M)

def eq62 (α : K) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ := S.signEq_tow067741_one.twistBy α
def add2 (β : K) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ := S.signEq_tow067741_sub_one.twistBy β

theorem add_eq_mul3 (α β : K) : S.eq62 (α + β) = S.eq62 α * S.eq62 β := S.signEq_tow067741_one.twistBy_add_eq_twistBy_mul_twistBy α β
theorem add_eq_add_mul (α β : K) : S.add2 (α + β) = S.add2 α * S.add2 β := S.signEq_tow067741_sub_one.twistBy_add_eq_twistBy_mul_twistBy α β

theorem mul_eq_tor_inv (α : K) (t : Kˣ) : S.eq62 (α * t) = (S.toImpIdemMulEqNe.tor id t)⁻¹ * S.eq62 α * S.toImpIdemMulEqNe.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signEq_tow067741_one.aux_mul_eq_mul_aux (fun i l => by simp [zpow_add₀]) α)

theorem add_mul_inv_eq (β : K) (t : Kˣ) : S.add2 (β * (t : K)⁻¹) = (S.toImpIdemMulEqNe.tor id t)⁻¹ * S.add2 β * S.toImpIdemMulEqNe.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signEq_tow067741_sub_one.aux_mul_eq_mul_aux (fun i l => by simp [zpow_add₀]) β)

theorem leImp30 (β : K) : S.toImpIdemMulEqNe.LeImpMul (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.signEq_tow067741_sub_one.fn264, S.idem]
  · rw [S.ltImpMul β a b hlt, S.neImpImp a b hlt.ne]

theorem smul_ltLt_eq_ltLt (α : K) : S.eq62 α • S.toImpIdemMulEqNe.ltLtSubDef = S.toImpIdemMulEqNe.ltLtSubDef :=
  ImpSubUnitMulActionSmul.smul_eq_smul7 fun _ => S.toImpIdemMulEqNe.ltLt_mapEnd_le_ltLt.2 fun a ha b hb => S.ltImpMulEqZero α a b (hb.trans_le ha)

theorem add_smul_eq2 (β : K) : S.add2 β • S.toImpIdemMulEqNe.w₀ = S.toImpIdemMulEqNe.w₀ := ImpSubUnitMulActionSmul.smul_eq_smul7 (S.leImp30 β).fn26

theorem smul_eq_add_inv {s : K} (hs : s ≠ 0) : S.eq62 s • S.toImpIdemMulEqNe.w₀ = S.add2 s⁻¹ • S.toImpIdemMulEqNe.ltLtSubDef := by
  have join : S.eq62 1 • S.toImpIdemMulEqNe.w₀ = S.add2 1 • S.toImpIdemMulEqNe.ltLtSubDef := funext S.join
  have hu := S.mul_eq_tor_inv 1 (Units.mk0 s hs)
  have fn94 := S.add_mul_inv_eq 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu fn94
  rw [hu, fn94, mul_smul, mul_smul, mul_smul, mul_smul, ImpIdemMulEqNe.tor_smul_eq, ImpIdemMulEqNe.tor_smul_ltLt_eq, join]

theorem add_smul_ltLt_eq {s : K} (hs : s ≠ 0) : S.add2 s • S.toImpIdemMulEqNe.ltLtSubDef = S.eq62 s⁻¹ • S.toImpIdemMulEqNe.w₀ := by
  rw [S.smul_eq_add_inv (inv_ne_zero hs), inv_inv]

theorem smul_eq_add_smul7 (α β : K) (w : ImpSubUnitMulActionSmul M) : S.eq62 α • S.eq62 β • w = S.eq62 (α + β) • w := by rw [add_eq_mul3, mul_smul]

theorem add_smul_add_smul (α β : K) (w : ImpSubUnitMulActionSmul M) : S.add2 α • S.add2 β • w = S.add2 (α + β) • w := by rw [add_eq_add_mul, mul_smul]

theorem zero_smul_eq (w : ImpSubUnitMulActionSmul M) : S.eq62 0 • w = w := by rw [eq62, S.signEq_tow067741_one.twistBy_zero_eq_one, one_smul]

theorem add_zero_smul_eq (w : ImpSubUnitMulActionSmul M) : S.add2 0 • w = w := by rw [add2, S.signEq_tow067741_sub_one.twistBy_zero_eq_one, one_smul]

theorem mul_add_smul_eq_smul_add_sub (t : K) (w : ImpSubUnitMulActionSmul M) : mul7 S.eq62 S.add2 t • w = S.eq62 t • S.add2 (-t⁻¹) • S.eq62 t • w := by
  rw [mul7, mul_smul, mul_smul]

theorem mul_add_smul_eq_ltLt {t : K} (ht : t ≠ 0) : mul7 S.eq62 S.add2 t • S.toImpIdemMulEqNe.w₀ = S.toImpIdemMulEqNe.ltLtSubDef := by
  rw [mul_add_smul_eq_smul_add_sub, S.smul_eq_add_inv ht, add_smul_add_smul, neg_add_cancel, add_zero_smul_eq, smul_ltLt_eq_ltLt]

theorem mul_add_smul_ltLt {t : K} (ht : t ≠ 0) : mul7 S.eq62 S.add2 t • S.toImpIdemMulEqNe.ltLtSubDef = S.toImpIdemMulEqNe.w₀ := by
  rw [mul_add_smul_eq_smul_add_sub, smul_ltLt_eq_ltLt, S.add_smul_ltLt_eq (neg_ne_zero.2 (inv_ne_zero ht)), smul_eq_add_smul7, inv_neg, inv_inv,
    add_neg_cancel, zero_smul_eq]

theorem mul_add_smul_eq {t : K} (ht : t ≠ 0) (a : K) :
    mul7 S.eq62 S.add2 t • S.eq62 a • S.toImpIdemMulEqNe.w₀ = S.add2 (-a / t ^ 2) • S.toImpIdemMulEqNe.ltLtSubDef := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul_eq, S.mul_add_smul_eq_ltLt ht, neg_zero, zero_div, add_zero_smul_eq]
  rw [mul_add_smul_eq_smul_add_sub, smul_eq_add_smul7]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, zero_smul_eq, add_smul_eq2, S.smul_eq_add_inv ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.smul_eq_add_inv h₀, add_smul_add_smul, e, S.add_smul_ltLt_eq (by           simp [*]), smul_eq_add_smul7, S.add_smul_ltLt_eq (by simp [*])]
    congr 2
    field_simp
    ring

theorem mul_eq_mul_eq (t : Kˣ) :
    mul7 S.eq62 S.add2 t * (mul7 S.eq62 S.add2 1)⁻¹ = S.toImpIdemMulEqNe.tor (fun i => -2 * i - 1) t := by
  have conj : mul7 S.eq62 S.add2 t = (S.toImpIdemMulEqNe.tor id t)⁻¹ * mul7 S.eq62 S.add2 1 * S.toImpIdemMulEqNe.tor id t := by
    have hu := S.mul_eq_tor_inv 1 t
    have fn94 := S.add_mul_inv_eq (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at fn94
    rw [mul7, mul7, hu, fn94, inv_one]
    group
  rw [conj, mul_assoc _ (mul7 _ _ _), ImpIdemMulEqNe.mul_tor_eq_tor (S.mul_add_smul_eq_ltLt one_ne_zero) (S.mul_add_smul_ltLt one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← ImpIdemMulEqNe.tor_add_eq_tor]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem leImp_mul_inv_one {n : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} (h₀ : n • S.toImpIdemMulEqNe.w₀ = S.toImpIdemMulEqNe.ltLtSubDef) (h₁ : n • S.toImpIdemMulEqNe.ltLtSubDef = S.toImpIdemMulEqNe.w₀)
    (a : K) : S.toImpIdemMulEqNe.LeImpMul (n * S.eq62 a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [ImpIdemMulEqNe.one_mul_eq_sub h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have fn170 : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.signEq_tow067741_one.fn264, S.idem]
    · rw [S.ltImpMulEqZero a _ _ (by omega), S.neImpImp _ _ (by omega)]
  calc S.π i * (n * S.eq62 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [fn170, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem mul_add_mul_eq_add_sub_div {t : K} (ht : t ≠ 0) (a : K) :
    mul7 S.eq62 S.add2 t * S.eq62 a = S.add2 (-a / t ^ 2) * mul7 S.eq62 S.add2 t := by
  set n := mul7 S.eq62 S.add2 t
  have h₀ : n • S.toImpIdemMulEqNe.w₀ = S.toImpIdemMulEqNe.ltLtSubDef := S.mul_add_smul_eq_ltLt ht
  have fix : ((S.add2 (-a / t ^ 2))⁻¹ * (n * S.eq62 a * n⁻¹)) • S.toImpIdemMulEqNe.ltLtSubDef = S.toImpIdemMulEqNe.ltLtSubDef := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.mul_add_smul_eq ht, inv_smul_smul]
  have one : (S.add2 (-a / t ^ 2))⁻¹ * (n * S.eq62 a * n⁻¹) = 1 := by
    refine Units.ext (ImpIdemMulEqNe.LeImpMul.eq_one12 ((S.leImp30 _).mul (S.leImp_mul_inv_one h₀ (S.mul_add_smul_ltLt ht) a)) fun i => ?_)
    simpa only [Stab, ImpSubUnitMulActionSmul.smul_one_eq_one, ImpIdemMulEqNe.ltLtSubDef, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem mul_add_mul_add_eq_sub_pow {t : K} (ht : t ≠ 0) (b : K) :
    mul7 S.eq62 S.add2 t * S.add2 b = S.eq62 (-(t ^ 2 * b)) * mul7 S.eq62 S.add2 t := by
  have inv : mul7 S.eq62 S.add2 (-t) = (mul7 S.eq62 S.add2 t)⁻¹ := by
    simp only [mul7, eq62, add2, inv_neg, SignEqOne.twistBy_sub_eq_twistBy]
    group
  have h := S.mul_add_mul_eq_add_sub_div (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem eq103 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ, (∀ α, ρ (oneZeroOne α) = S.eq62 α) ∧
    (∀ β, ρ (oneZeroOneDet_fin_twoDef β) = S.add2 β) ∧ ∀ t : Kˣ, ρ (invZeroDet_fin_two t) = S.toImpIdemMulEqNe.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, fn94⟩ := mul_oneZero_eq_and S.eq62 S.add2 S.add_eq_mul3 S.add_eq_add_mul (fun _ => S.mul_add_mul_eq_add_sub_div) (fun _ => S.mul_add_mul_add_eq_sub_pow)
    fun s hs t ht => by
      have h := S.toImpIdemMulEqNe.tor_mul_eq_tor (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.mul_eq_mul_eq, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, fn94, fun t => ?_⟩
  rw [← S.mul_eq_mul_eq, ← ModP.mul_eq_mul_eq]
  simp only [mul7, map_mul, map_inv, hu, fn94]
end ImpIdem
end CoreLib.ModP
