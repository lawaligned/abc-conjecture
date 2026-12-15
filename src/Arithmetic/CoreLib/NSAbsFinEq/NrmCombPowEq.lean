module

public import Arithmetic.CoreLib.NSAbsFinEq.CombUpdateEqGt
public import Arithmetic.CoreLib.NSAbsFinEq.LinFormSmulEqMul
public import Arithmetic.CoreLib.NSAbsFinEq.SumMemNrmFrobLimit

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAddFintype
open MetricCone ModP Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem injective_algebraMap_eq : Injective (algebraMapZModAlgebraicClosure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def fn6 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨algebraMapZModAlgebraicClosure, injective_algebraMap_eq⟩

def invFunAlgebraMapOmit {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun algebraMapZModAlgebraicClosure v)

omit [NeZero p] in
@[simp] theorem invFun_algebraMap_eq {X : Type*} (z : ZMod p → X) (s : ZMod p) : invFunAlgebraMapOmit z (algebraMapZModAlgebraicClosure s) = z s :=
  congrArg z (leftInverse_invFun injective_algebraMap_eq s)

omit [NeZero p] in
theorem sum_eq_sum3 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ fn6 T, f v (invFunAlgebraMapOmit z v) = ∑ t ∈ T, f (algebraMapZModAlgebraicClosure t) (z t) := by
  rw [fn6, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (invFun_algebraMap_eq z t)

variable {W : ModP.ModPSystem p}

def fn238 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := frobLimit p (fn6 T) (invFunAlgebraMapOmit z) (algebraMapZModAlgebraicClosure s)

omit [NeZero p] in
theorem nrm_le_sum_mem (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    MetricCone.nrm (fn238 T z s) ≤ ∑ t ∈ T, MetricCone.nrm (z t) :=
  (nrm_frobLimit_le_sum_mem_nrm p _ _ _).trans_eq (sum_eq_sum3 T z fun _ => MetricCone.nrm)

omit [NeZero p] in
theorem sum_mem_inner__le (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, MetricCone.inner_ (z t) u ≤ MetricCone.inner_ (fn238 T z s) u :=
  (sum_eq_sum3 T z fun _ x => MetricCone.inner_ x u).ge.trans (sum_mem_inner__le2 p _ _ _ u)

omit [NeZero p] in
theorem frobLimit_eq_gt_algebraMap {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    frobLimitImageExtend p (fun v => algebraMapZModAlgebraicClosure (N v)) (fun v => z (N v)) (algebraMapZModAlgebraicClosure s) = fn238 (Finset.univ.map ⟨N, hN⟩) z s := by
  have statement_eq : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => algebraMapZModAlgebraicClosure (N v)) = fn6 (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [fn6]
  rw [frobLimitImageExtend, statement_eq _, fn238]
  refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 fn94
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((injective_algebraMap_eq.comp hN).extend_apply _ _ t).trans (invFun_algebraMap_eq z _).symm

omit [NeZero p] in
theorem sum_mem_nrm_pow {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).average = 0 ∧ (r v).average = 0 ∧ (q v).average = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (MetricCone.nrm (fn238 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • fn238 T' q v) * MetricCone.nrm (fn238 T' q s) +
        ∑ t ∈ T', MetricCone.inner_ (q t) (r v)) -
      MetricCone.nrm (fn238 T' q s) * (∑ t ∈ T', MetricCone.nrm (q t) - MetricCone.nrm (fn238 T' q s)) ≤
    MetricCone.inner_ (fn238 T (fun v => a v ⊞₂ r v) s) (fn238 T' q s) := by
  have := sum_mem_nrm_frobLimit p W.mass (fn6 T) (fn6 T') ((Finset.disjoint_map _).2 hd) (by rwa [fn6, Finset.card_map])
    (invFunAlgebraMapOmit a) (invFunAlgebraMapOmit r) (invFunAlgebraMapOmit q) (fun v => h0 _) ξ (by rwa [fn6, Finset.card_map]) (algebraMapZModAlgebraicClosure s)
  simp only [fn6, Finset.sum_map, Embedding.coeFn_mk, invFun_algebraMap_eq] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ModP.CombFintypeImp W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω δ => E δ ω) (h6 : α ≠ γ)
include hE

theorem inner__eq_sum_mul (w w' : σ × Λ × Fin n → ℝ≥0) : MetricCone.inner_ (𝒥.comb E w) (𝒥.comb E w') = linForm η w w' :=
  𝒥.gram E w w' hE

theorem nrm_comb_pow_eq (w : σ × Λ × Fin n → ℝ≥0) : MetricCone.nrm (𝒥.comb E w) ^ 2 = linForm η w w := by
  rw [← inner__eq_nrm_pow2, inner__eq_sum_mul 𝒥 hE]

theorem nrm_comb_le_mul (h0 : 0 ≤ logRatio η) (h1 : logRatio η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    MetricCone.nrm (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (nrm_comb_pow_eq 𝒥 hE w ▸ linForm_le_mul_sum h0 h1 w) (by positivity)

include h6

theorem eq_comb (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.fn257 l j (E α) (E γ) s = 𝒥.comb (fn215 E α γ s) (eq12 α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (fn215 E α γ s) ⟨_, inj⟩ (eq12 α γ l j) (isUniform20 hE h6 s) fun q hq =>
    eq_zero76 (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![addMulDefImpOmega E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [fn215]
    · simp [fn215, update_of_ne h6.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [eq_pDigit_add_one h6, pDigit, ite_and]
    · simp [eq_pDigit_zero h6, pDigit, ite_and]

theorem aux296 (hK : 𝒥.FinOmegaImp) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (fn215 E α γ t) (eq12 α γ l j)
    MetricCone.nrm (fn238 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * logRatio η -
      2 * T.card * lo η l * (upperEnd η l - lo η l) + (upperEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fn238 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (isUniform_eq_gt5 hE h6) (by rwa [Finset.card_map])
  have statement_eq : frobLimit p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (ptEmb p))
      (fun v => (lo η l).toNNReal • 𝒥.fn257 l j (E α) (E γ) (invFun (ptEmb p) v)) (ptEmb p s) = fn238 T q s := by
    rw [Finset.map_map]
    refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 fn94
    refine Eq.trans ?_ (invFun_algebraMap_eq q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (ptEmb p).injective]
    exact congrArg _ (eq_comb 𝒥 hE h6 l j t)
  simp only [statement_eq, Finset.card_map, eq_comb 𝒥 hE h6, mul_smul] at this
  exact this

theorem inner__comb_eq_linForm (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field32 α γ R l m)
    (h8 : field32 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    MetricCone.inner_ (𝒥.comb (fn215 E α γ t) (eq12 α γ l j)) (𝒥.comb (fn215 E α γ v) R) = linForm η (eq12 α γ l j) R := by
  rw [comb_eq_comb2 hE h6 𝒥 h fun l m => zero_le_field_iff.1 (hR l m),
    comb_eq_comb_eq hE h6 𝒥 h fun l' m => zero_le_field_iff.1 (by rw [field_eq_and_eq h6]; positivity),
    inner__eq_sum_mul 𝒥 (isUniform16 hE h6 h), eq_gt_swap_one, linForm_eq_linForm_sub, h8, zero_mul, sub_zero]

omit hE h6 in
private theorem mul_pow_add_sub {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (h9 : G ≤ k' * q)
    (h10 : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left h9 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem aux274 (hK : 𝒥.FinOmegaImp) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ upperEnd η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field32 α γ R l m)
    (h8 : field32 α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • eq12 α γ l j
    let h := fn238 T (fun v => 𝒥.comb (fn215 E α γ v) (c • P + R)) s
    T.card * linForm η (c • P) (c • P + R) - c * (lo η l * (upperEnd η l - lo η l)) -
      (T.card * (2 * (lo η l * (upperEnd η l - lo η l)) + √(upperEnd η l ^ 2 - lo η l ^ 2) * √(linForm η P P)) +
        MetricCone.nrm h * √(upperEnd η l ^ 2 - lo η l ^ 2)) / T'.card ≤ MetricCone.inner_ h (𝒥.comb (fn215 E α γ s) (c • P)) := by
  intro P h
  have hL := isUniform20 hE h6
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (fn215 E α γ t) P with hq
  have NSLeMulImp := fun t => aux296 𝒥 hE h6 hK l j h3 t
  simp only [← 𝒥.smulEq2 _ _ _ (hL _)] at NSLeMulImp
  simp only [𝒥.smulEq2 _ (T'.card : ℝ≥0) _ (hL _)] at NSLeMulImp
  have imp2 : ∀ t, dist (fn238 T' q t) ((T'.card : ℝ≥0) • q t) = √(upperEnd η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (NSLeMulImp t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, MetricCone.nrm (q t) = √(linForm η P P) := fun t => by
    rw [← nrm_comb_pow_eq 𝒥 (hL t), Real.sqrt_sq (zero_le_nrm _)]
  have h9 : √(linForm η P P) ^ 2 = linForm η P P := by rw [← size s, nrm_comb_pow_eq 𝒥 (hL s)]
  have val : linForm η P P = lo η l ^ 2 * (2 * j + 1) * logRatio η := by
    rw [linForm_smul_eq_mul, linForm_eq_linForm, linForm_smul_eq_mul, linForm_eq_mul_add h6, hlo]
    ring
  have test := sum_mem_nrm_pow hd h3 (fun v => c • q v) (fun v => 𝒥.comb (fn215 E α γ v) R) q
    (fun v => ⟨𝒥.smulEq2 _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have fn127 : (fun v => c • q v ⊞₂ 𝒥.comb (fn215 E α γ v) R) = fun v => 𝒥.comb (fn215 E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.add_eq_add _ _ _ (hL v), 𝒥.smulEq2 _ _ _ (hL v)]
  have mulAdd_sub_one : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • fn238 T' q v) =
      c / T'.card * √(upperEnd η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, MetricCone.dist_smul_eq_mul_dist, dist_comm, imp2]
    rfl
  have Pred41 : ∀ v ∈ T, ∑ t ∈ T', MetricCone.inner_ (q t) (𝒥.comb (fn215 E α γ v) R) = T'.card * linForm η P R := by
    intro v fn94
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, linForm_smul_eq_mul, ← inner__comb_eq_linForm 𝒥 hE h6 l j hR h8 (hd.forall_ne_finset fn94 ht), ← inner__smul_eq_mul_inner_,
      ← 𝒥.smulEq2 _ _ _ (hL t)]
  have back : MetricCone.inner_ h (fn238 T' q s) ≤
      T'.card * MetricCone.inner_ h (q s) + MetricCone.nrm h * √(upperEnd η l ^ 2 - lo η l ^ 2) := by
    have := inner__sub_inner__le_nrm_mul_dist h (fn238 T' q s) ((T'.card : ℝ≥0) • q s)
    rw [imp2, inner__smul_eq_mul_inner_2, NNReal.coe_natCast] at this
    linarith
  rw [fn127, Finset.sum_congr rfl fun v fn94 => by rw [mulAdd_sub_one v, Pred41 v fn94]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : MetricCone.nrm (fn238 T' q s) ≤ T'.card * √(linForm η P P) := by simpa [size] using nrm_le_sum_mem T' q s
  have := mul_pow_add_sub (A := lo η l * (upperEnd η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (zero_le_nrm _) (zero_le_nrm h) bound
    (by rw [(NSLeMulImp s).1, h9, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.smulEq2 _ _ _ (hL s), inner__smul_eq_mul_inner_2, linForm_smul_eq_mul, linForm_eq_linForm, linForm_add_eq_linForm, linForm_smul_eq_mul,
    linForm_eq_linForm R]
  rwa [h9] at this

theorem aux266 (hK : 𝒥.FinOmegaImp) (hη : 0 < η) (h9 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ upperEnd η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ field32 α γ R l m)
    (h8 : field32 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • eq12 α γ l j
    let h := fn238 T (fun v => 𝒥.comb (fn215 E α γ v) (c • P + R)) s
    T.card * linForm η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * logRatio η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L) / p ≤ MetricCone.inner_ h (𝒥.comb (fn215 E α γ s) (c • P)) := by
  intro P h
  have h0 := zero_lt12 h9 hl.1
  have h1 := le_upperEnd hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := zero_le_nrm h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.smulEq2 _ _ _ (isUniform20 hE h6 s), inner__smul_eq_mul_inner_2, linForm_smul_eq_mul]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have fn230 : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (aux274 𝒥 hE h6 hK l j h0 h1 hc0 hc hR h8 disjoint_compl_right (by omega) s)
  have deg : lo η l * (upperEnd η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * logRatio η) :=
    (mul_le_mul_of_nonneg_left (upperEnd_sub_le_one hη h9 hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (upperEnd η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(upperEnd η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(linForm η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (linForm_le_mul_sum (zero_le_logRatio hη h9) (logRatio_le_one hη h9) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sum_le4 l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (upperEnd η l - lo η l)) + √(upperEnd η l ^ 2 - lo η l ^ 2) * √(linForm η P P)) +
      MetricCone.nrm h * √(upperEnd η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + MetricCone.nrm h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + MetricCone.nrm h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left fn230 num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end CoreLib.NSAbsFinEq.NSAddFintype
