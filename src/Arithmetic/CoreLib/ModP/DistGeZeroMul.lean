module

public import Arithmetic.CoreLib.ModP.EqvIsAddOne2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
open MetricCone

theorem mul_sub_le_add {a b Z S β m : ℝ} (hS : 0 ≤ S) (h8 : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 h8)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left h8 hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def fn144 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem injective_eq (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (fn144 k v : K) := fun v w h => by
  simp only [fn144, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem castMat_one_zero_one (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    castMat K !![1, ((v : ℕ) : ℤ); 0, 1] = ProjLine.ptMatrix (((fn144 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ProjLine.ptMatrix, castMat, fn144]

def eq42 {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (hk : Function.Injective fun v => (fn144 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, ProjLine.IntegralIn (z v) R) : ProjLine.Data2 M k where
  g v := castMat K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [castMat, Matrix.det_fin_two]
  field16 v w h e := h (hk (by simpa [castMat, fn144, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem pred_one4 {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (D : ProjLine.Data2 M k)
    (hg : ∀ v, D.g v = castMat K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.Pred49 ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [ProjLine.Data2.mulSum, hg, castMat] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n j k : ℕ} {lam η α : ℝ} (S : Struct63 field54 n lam η)

theorem dist2 (hk : k ≤ p) (D : ProjLine.Data2 field54.M k) (hg : ∀ v, D.g v = castMat _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.Pred49 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.eq20 (Q, (1 : ℤ))) (S.fn271 (eqGt5 p (fn144 k) x Q)) ≤ ∑ v, dist (D.z v) (S.fn271 (x v)) := by
  have hc := injective_eq (AlgebraicClosure (ZMod p)) p hk
  have e : D.eq20 (Q, (1 : ℤ)) = eqGt5 p (fn144 k) D.z Q := by
    rw [eqGt_eq_one2 p hc field54.mass D (fun v => (hg v).trans (castMat_one_zero_one _ v)), ← D.eq502 hQ, Int.cast_one]
  rw [e, Struct63.fn271, ← eqGt_eq_gt_eq3 p hc]
  exact dist_eqGt_le_sum_dist p hc _ _ Q

def fn225 {W : ModPSystem p} (T : TowerConstants2 W n lam η) (j : ℕ) (α : ℝ) (E E' : Omega → ZMod (p ^ n)) : W.M.F :=
  toNNRealDefAddMul η lam • (T.addOne2 j α E ⊞₂ T.G j E')

theorem dist_smul2 {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : Omega → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : field54.M.F} {δ : ℝ} (h : ∀ E E', IsUniformEqGtAnd s E X → IsUniformEqGtAnd s E' Y → dist z (S.fn271 (fn225 S.T j α E E')) ≤ δ) (g : Ren)
    {E E' : Omega → ZMod (p ^ n)} (hE : IsUniformEqGtAnd s E (permute g X)) (i1 : IsUniformEqGtAnd s E' (permute g Y)) :
    dist (g • z) (S.fn271 (fn225 S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (isUniform_permute_inv hE hX) (isUniform_permute_inv i1 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.smul_eq_smul36, fn225, fn225, smul_comm, smulEqSmul, (eqvIs_addOne S.T hj hα).eqv _ _ hE.1,
    (S.T.eqvIs3 j hj.le).eqv _ _ i1.1]

theorem nrm_le_mul_lam_mul_sqrt_mul {W : ModPSystem p} (T : TowerConstants2 W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ logRatio η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : IsUniform E) (i1 : IsUniform E') :
    nrm (fn225 T j α E E') ≤ 2 * lo η lam * √(n * logRatio η) := by
  rw [fn225, nrm_smul_eq_mul_nrm, toNNRealDefAddMul, Real.coe_toNNReal _ hl]
  have := (nrm_le_nrm_add_nrm _ _).trans (add_le_add (nrm_addOne_le_sqrt T hj hα hw hE) (nrm_le_mul T hj.le hw i1))
  nlinarith

theorem mul_one_add_mul_pow_add_mul {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h6 : 0 ≤ Z) (eqGt5 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h8 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : zero2 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem aux388 {W : ModPSystem p} (T : TowerConstants2 W n lam η) :
    let x := fun v : Fin k => fn225 T j α (addMul E₁ E₂ (fn144 k v)) E₂
    (∀ v, (k * nrm (x v)) ^ 2 - nrm (eqGt5 p (fn144 k) x Q) ^ 2 ≤ 2 * k * lo η lam * (upperEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealDefAddMul η lam)⁻¹ • eqGt5 p (fn144 k) x Q)
      (T.addOne2 j (α - 1 / k) (addMul E₁ E₂ Q) ⊞₂ T.addOne2 j (1 / k) E₂) ≤ η * √(2 * logRatio η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.field107 j hj k (fn144 k) Q α E₁ E₂ (by omega) (injective_eq _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.expLogRatioLe, hw.small]

include hl
theorem dist_ge_zero_mul {h : field54.M.F} {e : ℝ}
    (hh : dist h (S.fn271 (eqGt5 p (fn144 k) (fun v => fn225 S.T j α (addMul E₁ E₂ (fn144 k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealDefAddMul η lam)⁻¹ • h) (S.fn271 (S.T.addOne2 j (α - 1 / k) (addMul E₁ E₂ Q) ⊞₂ S.T.addOne2 j (1 / k) E₂)) ≤
      e + 2 * η * √(logRatio η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.divLe]
  have h₁ := (aux388 hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist_eq_dist9, S.smul_eq_smul43] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealDefAddMul, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * logRatio η) ≤ 2 * √(logRatio η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * logRatio η) / k ≤ η * (2 * √(logRatio η)) / k := by gcongr
      _ = _ := by ring

theorem mul_sum_sub_le {W : ModPSystem p} (T : TowerConstants2 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(logRatio η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - nrm (fn225 T j α (addMul E₁ E₂ (fn144 k v)) E₂)| ≤ β)
    (hb : |b - nrm (eqGt5 p (fn144 k) (fun v => fn225 T j α (addMul E₁ E₂ (fn144 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * logRatio η) := by
  set x := fun v : Fin k => fn225 T j α (addMul E₁ E₂ (fn144 k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.divLe]
  have hw0 : 0 ≤ logRatio η := by linarith [hw.divLeLogRatio, hw.pos]
  have h6 : 0 ≤ ∑ v, nrm (x v) := Finset.sum_nonneg fun v _ => zero_le_nrm _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => nrm (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have eqGt5 : ∑ v, nrm (x v) ≤ k * nrm (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (aux388 hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, nrm (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (mul_sub_le_add (m := k * lo η lam * ((1 + η) * lo η lam * √(logRatio η) ^ 2)) (zero_le_nrm _)
    (nrm_eqGt_le_sum p (injective_eq _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ h6 eqGt5 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := mul_one_add_mul_pow_add_mul (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (logRatio η)) hη ((abs_nonneg _).trans hb) hβ h6 (eqGt5.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact nrm_le_mul_lam_mul_sqrt_mul T hj ⟨by linarith, hα'⟩ hw0 hlo (isUniform_paired_addMul hE _) (isUniform_paired_iff_isUniform.1 hE).2.1

end CoreLib.ModP.NSImpImp2
