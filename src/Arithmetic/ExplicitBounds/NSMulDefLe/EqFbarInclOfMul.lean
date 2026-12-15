import Arithmetic.ExplicitBounds.NSMulDefLe.MemWtLEIffMem
import Arithmetic.ExplicitBounds.NSMulDefLe.EqMemWtLEAdd
import Arithmetic.ExplicitBounds.NSMulDefLe.AevalGenEqCoeffZeroPowSubOne
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.MonomialOneMemVanishAtDepIndWt
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.WdegOneBotBotEq

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem weight_mapDomain_eq_eq {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem weight_eq_gt_mul {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem weight_eq_weight {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (AuxPoly.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [AuxPoly.single_eq_single_mul, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem weight_le_weight2 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section inclOf
variable (p : ℕ) (hn : 0 < n)

private abbrev botBotDepEq : (UnitFinAbbrev ι φ s →₀ ℕ) →+ Mon (fun _ : UnitFinAbbrev ι φ s => n) :=
  AuxPoly.up (AuxPoly.bot_bot (dep := fun _ : UnitFinAbbrev ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem inclOf_eq3 (K : Type) [Field K] (l : UnitFinAbbrev ι φ s) :
    inclOf p (fun _ : UnitFinAbbrev ι φ s => n) K (X l) =
      X (AuxPoly.bot_bot (dep := fun _ : UnitFinAbbrev ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [inclOf, aeval_X]
  simp only [genPt, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem inclOf_unitFin_eq_gt (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → UnitFinAbbrev ι φ s →₀ ℕ) (c : α → ℤ) :
    inclOf p (fun _ : UnitFinAbbrev ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (botBotDepEq p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => AuxPoly.monomial_eq_monomial (inclOf_eq3 p hn K) _ _

private theorem rename_inl_imp_unitFin (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → UnitFinAbbrev ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem weightVar_botBot_eq_mapDomain (τ : ι → ℝ) (a : ι →₀ ℕ) :
    weightVarTEqGtEq p n k τ (botBotDepEq (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (mulDefSupEq n k τ) a := by
  rw [weightVarTEqGtEq, weight_eq_weight, weight_mapDomain_eq_eq, ← weight_eq_gt_mul]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [AuxPoly.bot_bot, pow_zero, mul_one]
  rfl

end inclOf

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem sumMem_monomial_eq_monomial_add_single_inrInl (N : ℕ) (m : Mon (fun _ : UnitFinAbbrev ι φ s => n)) (c : K) :
    sumMemSupportMonomialAdd p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (inrInlZeroDef n hn) (N - weightVarTEqGtEq p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [sumMemSupportMonomialAdd, hc]
  · simp [sumMemSupportMonomialAdd, support_monomial, hc]

private theorem sumMem_sum_mem_eq_sum_mem_sumMem (N : ℕ) {α : Type} (S : Finset α)
    (F : α → Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :
    sumMemSupportMonomialAdd p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, sumMemSupportMonomialAdd p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (sumMem_add_eq_sumMem_add_sumMem (hn := hn) (τ := τ) N)) F S

private theorem sumMem_pow_sub_one {B : Alg K (fun _ : UnitFinAbbrev ι φ s => n)} {E : ℕ}
    (hB : B ∈ wtLE p _ K (fn96 n k τ) E) (m : ℕ) :
    sumMemSupportMonomialAdd p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      sumMemSupportMonomialAdd p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, sumMem_eq_one_eq, pow_zero]
  | succ m ih =>
    have x2 := (mem_wtLE_iff_mem _ _).1
      (by simpa only [← Nat.cast_mul] using pow_mem_wtLE_dep hB m)
    rw [pow_succ, pow_succ, ← ih, ← sumMem_add_mul_eq x2 ((mem_wtLE_iff_mem _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem sumMem_fbar_pow_sub (U : MvPolynomial ι ℤ) :
    sumMemSupportMonomialAdd p (ModP.Fbar p) n k hn τ (p ^ (n - 1) * supEqGtWeightDef (mulDefSupEq n k τ) U)
        (inclOf p _ (ModP.Fbar p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → UnitFinAbbrev ι φ s) U))) =
      inclOf p _ (ModP.Fbar p) (map (Int.castRingHom _) (sumMem (s := s) (φ := φ)
        (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) U) U)) := by
  rw [rename_inl_imp_unitFin, sumMem, inclOf_unitFin_eq_gt p hn, inclOf_unitFin_eq_gt p hn, sumMem_sum_mem_eq_sum_mem_sumMem]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sumMem_monomial_eq_monomial_add_single_inrInl, weightVar_botBot_eq_mapDomain, map_add, AuxPoly.single_eq_single_mul,
    ← mul_tsub]
  rfl

include hn in
private theorem inclOf_fbar_map_castRingHom_rename_inl_imp (U : MvPolynomial ι ℤ) :
    inclOf p _ (ModP.Fbar p) (map (Int.castRingHom _) (rename (Sum.inl : ι → UnitFinAbbrev ι φ s) U)) ∈
      abs2 p (ModP.Fbar p) n k τ (p ^ (n - 1) * supEqGtWeightDef (mulDefSupEq n k τ) U) := by
  rw [rename_inl_imp_unitFin, inclOf_unitFin_eq_gt p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change weightVarTEqGtEq p n k τ _ ≤ _
  rw [weightVar_botBot_eq_mapDomain]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem inclOf_fbar_map_castRingHom {d : ℕ} (V : MvPolynomial (UnitFinAbbrev ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    inclOf p _ (ModP.Fbar p) (map (Int.castRingHom _) V) ∈
      wtLE p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) 1 d := by
  have h := inclOf_unitFin_eq_gt p hn (ModP.Fbar p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change wdeg p 1 _ ≤ (d : ℝ)
  rw [AuxPoly.wdeg_one_botBot_eq (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem mul_add_mul_add_mul_le_mulPow {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ mulPow n k ∧ G * k + 2 * G + n * k ≤ mulPow n k := by
  have hE : mulPow n k = 12 * (c * k ^ 3) := by rw [mulPow, mulAddOneMulPow, hc]; ring
  have h6 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h8 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have h9 : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ h8
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (h6.trans h8)
  have h10 : k ^ 2 ≤ c * k ^ 3 := h9.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have h11 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have h14 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem eq_fbar_inclOf_mul (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : Alg (ModP.Fbar p) fun _ : ι => n}
    (hA : A ∈ wtLE p _ (ModP.Fbar p) 1 k) :
    fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ (inclOfMapCastRingHom p n u g j f * A) ∈
        wtLE p _ (ModP.Fbar p) (fn96 n k τ) (mulPow n k) ∧
      powSubOne p (ModP.Fbar p) n k hn τ (mulPow n k)
          (fn173 (s := s) p (ModP.Fbar p) n k τ (inclOfMapCastRingHom p n u g j f * A)) ∈
        (Submodule.span _ {inclOfMapCastRingHomLtZeroPow (s := s) p n g j f} ⊔
            Arithmetic2.relSpan p (ModP.Fbar p) n (mulPowDef k) (aevalGenPtEqGtFbar (s := s) p n k τ ρ
                u)) *
          wtLE p _ (ModP.Fbar p) 1 (2 * (mulPow n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, mulDefSupEq n k τ l ≤ c := fun l => by
    rw [mulDefSupEq, Nat.ceil_le, hc, mulAddOneMulPow]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := mulDefSupEq n k τ
  set U := supEqGtWeightDef w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          weight_le_weight2 (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_eq_gt_mul c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h6, h8⟩ := mul_add_mul_add_mul_le_mulPow hk hnk hg hc hU
  have hGU : G * U ≤ mulPow n k := by omega
  have h9 : A ∈ wtLE p _ (ModP.Fbar p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine NSAevalSubZero.mem_wtLE_dep7 (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (mem_wtLE_dep_iff.2 fun a ha => ?_)
    rw [NSAevalSubZero.wdeg_eq_gt_eq_mul_wdeg_one]
    exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, x2⟩ := eq_mem_wtLE_add (s := s) (φ := φ) k τ hn hA h9
  set Φ := fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ A
  set B := inclOf p _ (ModP.Fbar p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → UnitFinAbbrev ι φ s) (u j f)))
  have hφ : fn173 (s := s) (φ := φ) p (ModP.Fbar p) n k τ (inclOfMapCastRingHom p n u g j f * A) =
      B ^ G * Φ := by
    simp only [inclOfMapCastRingHom, map_mul, map_pow, eq_inclOf_map_castRingHom, B, Φ, G]
  have x3 := inclOf_fbar_map_castRingHom_rename_inl_imp (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (mem_wtLE_iff_mem _ _).2 x3
  have h10 : (G : ℝ) * U + c * k + n * k ≤ mulPow n k := by exact_mod_cast h6
  have h11 : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) ?_ (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hB G) hφA)
    linarith
  have hΦ : Φ ∈ wtLE p _ (ModP.Fbar p) (fn96 n k τ)
      ((mulPow n k - G * U : ℕ) : ℝ) := by
    refine NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have h14 : B ^ G ∈ abs2 p (ModP.Fbar p) n k τ (p ^ (n - 1) * (G * U)) :=
    (mem_wtLE_iff_mem _ _).1 (by simpa only [← Nat.cast_mul] using pow_mem_wtLE_dep hB G)
  have hsplit := sumMem_add_mul_eq (hn := hn) h14 ((mem_wtLE_iff_mem _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, powSubOne, hsplit, sumMem_pow_sub_one hn τ hB, sumMem_fbar_pow_sub p hn τ]
  have h15 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := sumMem_mem_wtLE_one (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (mulPow n k - G * U)) x2
  rw [h15] at hH
  have hY := sumMem_mem_wtLE_one (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (inclOf_fbar_map_castRingHom p hn (rename (Sum.inl : ι → UnitFinAbbrev ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [h15, sumMem_fbar_pow_sub p hn τ] at hY
  have hX : ∀ l : UnitFinAbbrev ι φ s, inclOf p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) (X l) ∈
      wtLE p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p) 1 1 := fun l => by
    simpa using inclOf_fbar_map_castRingHom p hn (X l) (totalDegree_X l).le
  have hrel := aevalGen_eq_coeff_zero_pow_sub_one (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [aevalGen_eq_coeff_zero hn τ ρ u p] at hrel
  have h16 : absInlEqGtSumMem n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      sumMem (s := s) (φ := φ) w U (u j f) -
        X (inrDefMulAdd ⟨j, hj⟩ f 0) * X (inrDefMulAdd ⟨j, hj⟩ f 1) := rfl
  rw [h16] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have h17 : inclOfMapCastRingHomLtZeroPow (s := s) p n g j f =
      inclOf p _ (ModP.Fbar p) (X (inrDefMulAdd (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [inclOfMapCastRingHomLtZeroPow, ltZeroInrInl, hj, ↓reduceDIte, map_X, G]
  rw [h17]
  generalize inclOf p _ (ModP.Fbar p) (map (Int.castRingHom _)
    (sumMem (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize sumMemSupportMonomialAdd p (ModP.Fbar p) n k hn τ (p ^ (n - 1) * (mulPow n k - G * U))
    Φ = H at hH ⊢
  have fn94 := hX (inrDefMulAdd ⟨j, hj⟩ f 0)
  have he := hX (inrDefMulAdd ⟨j, hj⟩ f 1)
  generalize inclOf p _ (ModP.Fbar p) (X (inrDefMulAdd (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at fn94 hrel ⊢
  generalize inclOf p _ (ModP.Fbar p) (X (inrDefMulAdd (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have h18 : Y ∈ wtLE p _ (ModP.Fbar p) 1 D := NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have h19 : v * e ∈ wtLE p _ (ModP.Fbar p) 1 D := NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (mul_mem_wtLE_dep_add fn94 he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      wtLE p _ (ModP.Fbar p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) ?_
      (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep h18 i) (pow_mem_wtLE_dep h19 _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((mulPow n k - G * U : ℕ) : ℝ) = mulPow n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have h20 : (G : ℝ) * k + 2 * G + n * k ≤ mulPow n k := by exact_mod_cast h8
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) ?_ (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine NSAevalSubZero.mem_wtLE_dep7 (fun _ => le_rfl) ?_ (mul_mem_wtLE_dep_add hQ hH)
    simp only [D]
    linarith

end ExplicitBounds2.NSMulDefLe
