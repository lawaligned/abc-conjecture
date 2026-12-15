import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.ZModSymmComp
import Arithmetic.CoreLib.ModP.FactorsThruCoordsOn
import Arithmetic.CoreLib.ModP.IsUniformCoordOf
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

private theorem le_and [K : Def2] {n a : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] (h : Pred6 n a s)
    (h6 : fn284 s ^ 6 ≤ mulAddMul2 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ fn284 s ∧ 0 < mulAddMul2 n a s ∧ fn284 s * mulAddMul2 n a s ≤ 1 ∧ fn284 s ^ 6 ≤ mulAddMul2 n a s * s.lam ∧
      fn119 n a s * fn284 s = mulAddMul2 n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, x2, hbe, -⟩ := h.ok
  unfold Def2.T at hT
  have hm : (n : ℝ) ≤ K.m := NSDef.Pred12.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have eqGt23 : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ fn284 s := by nlinarith
  have h8 : 1 ≤ fn284 s := by nlinarith
  have h9 : 0 < fn284 s := by linarith
  have hinv : (fn284 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h8
  have he0 : 0 < mulAddMul2 n a s := by unfold mulAddMul2 invPowDefDef; positivity
  have he1 : mulAddMul2 n a s ≤ (fn284 s)⁻¹ := by
    unfold mulAddMul2 invPowDefDef
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : fn284 s * mulAddMul2 n a s ≤ 1 := by
    calc fn284 s * mulAddMul2 n a s ≤ fn284 s * (fn284 s)⁻¹ := mul_le_mul_of_nonneg_left he1 h9.le
      _ = 1 := mul_inv_cancel₀ h9.ne'
  have h14 : mulAddMul2 n a s ≤ 1 := he1.trans hinv
  have h10 : 1 ≤ s.lam := (one_le_pow₀ h8).trans x2
  have h15 : mulAddMul2 n a s ^ 3 ≤ mulAddMul2 n a s := by
    calc mulAddMul2 n a s ^ 3 = mulAddMul2 n a s * mulAddMul2 n a s ^ 2 := by ring
      _ ≤ mulAddMul2 n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le h14) he0.le
      _ = mulAddMul2 n a s := mul_one _
  refine ⟨ht, he0, hte, h6.trans (mul_le_mul_of_nonneg_right h15 (by linarith)), ?_, h10, ?_⟩
  · unfold fn119; field_simp
  · exact (pow_le_pow_right₀ h10 (by have := K.le5; omega)).trans hbe

private theorem mul_le_mul_and {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
    (hte : t * ε ≤ 1) (h6 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have h8 : 1 ≤ t := by nlinarith
  have h9 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le h8) hte
  have h14 : t ≤ t ^ 6 := le_self_pow₀ h8 (by norm_num)
  have h11 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) h6)
  have hlt : t ^ 6 ≤ l := h6.trans (by nlinarith)
  have h10 : 1 ≤ l := h8.trans (h14.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact h14.trans h6) h9
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos h9 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h11.le
  have h15 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h16 : t * τ ≤ t * (τ * t) := by nlinarith
  have h17 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ h8
  have h18 : 2 ≤ l * t ^ 2 := by nlinarith
  have h19 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have h20 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have fieldLeAddOneMul : 0 ≤ l ^ 5 := by positivity
  have h22 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ fieldLeAddOneMul
  have addOneLePow2 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, h10⟩
  · nlinarith [pow_le_pow_right₀ h10 (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ h10 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ h11]
    nlinarith

private theorem aux446 [Def2] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ fn284 s) :
    ((s.eq24 / toNNRealDefAddMul (invPow s) s.eq24 : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : invPow s ≤ 1 := by unfold invPow; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have h14 : 0 ≤ invPow s := by unfold invPow; positivity
  have h15 : (s.eq24 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((toNNRealDefAddMul (invPow s) s.eq24 : ℝ≥0) : ℝ) = s.lam * (1 - invPow s / 4) := by
    rw [toNNRealDefAddMul, h15, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, h15, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem defGlobal3 (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp) (d6 : DefGlobalSystemDegreeFn5)
    (f3 : FactPrimeNeZero13) (f4 : FactPrimeNeZero2) (d7 : DefGlobalSystemDegreeFnPredNeZero) (f5 : FactPrimeNeZero)
    (f6 : FactPrimeNeZero3) (f7 : FactPrimeNeZero24) : DefGlobalSystemDegreeFnPredImpGe := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [ExistsEqvAnd, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, h6, -, -, -, x2, x3⟩ := d5 hadm
  obtain ⟨ht, he0, hte, x4, hτ, h10, x5⟩ := le_and hadm h6
  have h8 : 1 ≤ fn284 s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ h10).trans x5
  have hmono : Monotone fun k => (s.fn65 n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := x2 k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.fn65 n 10 k) : (0 : ℝ) ≤ _)]
  have h11 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(fn284 s * mulAddMul2 n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) h11
    refine ⟨fun _ _ => 0, fun _ g _ _ => smul_zero_eq_zero3 g, AlmostAll.aux255 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.trivObj hA).mono (by positivity) (by positivity), AlmostAll.aux255 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [projAbsRenSmul, Convexity.proj_eq3 ((zeroZero_abs_renSmul_and (X := (𝒮 p).W.M.F)).1.isClosedConvex zeroZero_abs_renSmul_and.2) (fun g => smul_zero_eq_zero3 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.pushforwardEqRes p.1 0) ((𝒮 p).fn271 ((fun _ => (0 : (𝒮 p).W.M.F)) (truncMod p.1 0 ∘ E)))
            = nrm (A.pushforwardEqRes p.1 (0 : A.M.F)) := by rw [Struct63.zero_eq_zero30]; rfl
        _ = nrm (0 : A.M.F) := (pushforwardEq_average_eq_average _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := d6 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (Alphabet.size (k : CoordIdx))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ coordsOn (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.eq24 / toNNRealDefAddMul (invPow s) s.eq24
  have hρ : (ρ : ℝ) ≤ 2 := aux446 h10 h8
  obtain ⟨hN2, h14, x6, x7, h15, h16, hR, hB, hti, -⟩ :=
    mul_le_mul_and (N := n) ht (Nat.cast_nonneg _) he0 hte x4 hτ hρ
  replace hti : s.lamInvPow 1 ≤ mulAddMul2 n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.fn65 n 10 (2 * n + 50)
  have h17 : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, LocIsUniformComp (coordsOn (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := d4 hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨NSImpFinSize.loc_coordsOn _, hx ▸ NSAbsPrOf.isUniform_coordOf3 (h17 i) _,
      (zeroZero_abs_dependsOnRV_and _).1.smul ρ _ ((hst.fix p).mono (NSCondProjCoords.factorsThru_coordsOn (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := x2 (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.fn65 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (h17 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := h17 i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ fn284 s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.entropy.2.2
  choose Y hY using fun p => f4 s.eq24 (hsrc p)
  have h18 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := x2 (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.fn65 n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.fn65 n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.fn65 n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have h19 : m * s.J ^ 5 ≤ size n s n := by
    have h1 := x2 (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.fn65 n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have h20 : AlmostAll (2 * mulAddMul2 n a s) fun p => dist (A.pushforwardEqRes p.1 (ρ • u)) ((𝒮 p).fn271 (ρ • uo p)) ≤ ρ * fn119 n a s ∧
      Pred38 (coordsOn (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * fn119 n a s)) ∧
      Pred53 (coordsOn (insert (c.name n) I)) x (ρ • uo p) (fun E => s.eq24 • (T.low p).G j E) (2 * fn119 n a s) :=
    (hst.good.eq_gt_and hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, elimEqGtInlInr, -, -⟩ := d4 hadm p
      have h22 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.entropy
        nlinarith
      obtain ⟨hP, hL⟩ := f3 (T.low p) c hnum elimEqGtInlInr h18 h17 hst.mem hnI (hst.fix p) hab hpp h19 h22 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [GlobalSystem.pushforwardEq_smul_eq_smul, Struct63.smul_eq_smul43, MetricCone.dist_smul_eq_mul_dist]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨x8, hlift⟩ := d7 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans x5)
    hsrc hY (h20.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * mulAddMul2 n a s + (2 * mulAddMul2 n a s + 3 * s.lamInvPow 1) ≤ 9 * mulAddMul2 n a s := by linarith
  have h24 : 2 * mulAddMul2 n a s + 2 * s.lamInvPow 1 ≤ 9 * mulAddMul2 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (h20.eq_gt_and x8).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV x9 => ?_⟩
  · obtain ⟨hnum, elimEqGtInlInr, -, -⟩ := d4 hadm p
    have low := f6 hnum hj (hsrc p) (hY p) (NSFn2.eqvIs_eq_gt_smul2 ((T.low p).good j).eqvIsEqvIsEqvIs _)
      ((((T.low p).good j).ofRV4 elimEqGtInlInr).smul _) hlo
    have up := f5 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans x6⟩
    have e := f7 (T.high p) E' (NSImpFinSize.isUniform18 h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans h14
  · obtain ⟨w, hw, hl⟩ := hlift V hV x9
    exact ⟨w, hw.mono h15 h16, hl.mono h24 x7⟩

end Arithmetic2.E.NSIsUniformP
