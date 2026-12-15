import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.LocEqGt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid CoreLib.ModP.PosPath MetricCone
open Arithmetic2.NSDef (Def2 fn284)

namespace DefGlobalSystemDegreeFnPredNeZero

theorem isUniform_truncMod_comp_and {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : Omega → ZMod (p ^ n)}
    {V : Omega → ℤ} (h : IsUniformEqGtAnd s E V) :
    IsUniform (truncMod p j ∘ E) ∧ prOf (fun ω => (truncMod p j ∘ E) ω ≠ zModDefOmega (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (cardDiv_truncMod_zMod_pow hj), (NSAbsPrOf.prOf_le_prOf fun ω x2 heq => x2 ?_).trans h.2⟩
  simp only [Function.comp_apply, truncMod, zModDefOmega] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end DefGlobalSystemDegreeFnPredNeZero

theorem defGlobal10 (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp)
    (o1 : OmegaImpOmega) (f3 : FactPrimeNeZeroModPSystemIsDense) : DefGlobalSystemDegreeFnPredNeZero := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs x2 _ hj hQ fn94 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : Arithmetic2.NSDef.LeLamMulPowLe s := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.leLam2 s ok
  obtain ⟨C₁, rfl, h6⟩ := Arithmetic2.NSDef.mul_add_abs2 (C₀ := 10) hA le_rfl 2 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨C₂, rfl, h8⟩ := Arithmetic2.NSDef.add_and_abs (n := n) (C₀ := 10) hA le_rfl 3
    (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  have hcop := Arithmetic2.NSDef.of_abs_iff.1
    (Arithmetic2.NSDef.field42 (n := n) (C₀ := 10) hA le_rfl 3 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))) s ok
  rw [Arithmetic2.NSDef.of_abs_iff] at h6 h8
  have h9 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (cardDiv_truncMod_zMod_pow hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.one_le15.trans hL.J) two_ne_zero
  have h10 : s.lam ^ 138 ≤ s.J := (hL.pow_le_pow4 (by have := K.le5; omega)).trans ok.2.2.1
  have h3 : R + s.lam * fn284 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.mul_lam_mul_pow_le_lam_pow, hL.mul_lam_pow_le_lam_pow (show 2 < 3 by omega), hL.one_le_pow_one2 2]
  have hti : s.lamInvPow 3 ≤ s.lamInvPow 1 := hL.lamInv_le_lamInv (by omega)
  have x3 := hL.lamInv_le_one 3
  have key : ∀ V, Pred4 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * fn284 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        Arithmetic2.NSDef.Eq20 𝒮 (ς + 2 * s.lamInvPow 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h11 hV
    rcases isEmpty_or_nonempty (PrimeWindow 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, fn94.mono (by nlinarith [mul_nonneg hL.zero_lt_lam.le (sq_nonneg (fn284 s))]) (by linarith [hL.one_le_pow_one2 138]),
        AlmostAll.mono hper (by linarith [hL.zero_lt_lamInv 1]) fun p => isEmptyElim p⟩
    have eqGt5 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := o1 (T := fun _ : Omega => ()) (NSAbsPrOf.indep_eq_gt2 eqGt5).symm h11.1
    set V' := permute g V
    have i1 : Indep V' Z := NSAbsPrOf.indep7 hind fun _ _ e => congrArg Prod.fst e
    have l2 : Loc V' := h11.1.permute g
    have hW : IsUniform (fn210 (x ∘ Z) V') := isUniform14 (hsrc p₀).isUniform (NSAbsPrOf.indep7 i1.symm fun _ _ e => congrArg x e)
    have p3 : Arithmetic2.NSDef.Pred11 s Q := by
      have x4 := (d5 hs).2.2.2.2.2.2.2
      have h14 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have h15 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h14 (by exact_mod_cast hQ)
      have h16 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold Arithmetic2.NSDef.Pred11
      nlinarith
    obtain ⟨v₁, hv₁, -, x5⟩ := h6 s ok _ v R B hW p3 fn94 (by linarith [hL.one_le_pow_one2 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, x6⟩ := h8 s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.eq24 • ofRV (𝒮 p).W (fn210 (x ∘ Z) V')) l2 hv₁
      (by linarith) (by linarith [hL.pow_le_pow4 (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : Arithmetic2.NSDef.Eq20 𝒮 (ς + 2 * s.lamInvPow 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine AlmostAll.mono ((hper.eq_gt_and x5).eq_gt_and x6) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨h17, x7⟩ := DefGlobalSystemDegreeFnPredNeZero.isUniform_truncMod_comp_and hj hE
      have imp2 := f3 ((d4 hs) p).1 hj (hsrc p) (hY p) hpd V' i1
        (fun ω => by have := hV (g.1.symm ω); simp only [V', permute, Function.comp_apply]; linarith) _ h17 x7
      have h18 : (𝒮 p).fn271 (b p ⊞₂ s.eq24 • ofRV (𝒮 p).W (fn210 (x ∘ Z) V')) =
          (𝒮 p).fn271 (b p) ⊞₂ s.eq24 • ofRV (A.res p.1) (fn210 (x ∘ Z) V') := by
        rw [Struct63.eq539, Struct63.smul_eq_smul43, Struct63.ofRV_eq_ofRV2 _ hW.1]
      rw [h18] at hp₂
      have hb := dist_dist2 (A.pushforwardEqRes p.1 v) (s.eq24 • ofRV (A.res p.1) (fn210 (x ∘ Z) V')) ((𝒮 p).fn271 (b p))
        (s.eq24 • ofRV (A.res p.1) (fn210 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist_eq_dist9] at imp2
      have := dist_triangle (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProjSmulOfRV Z x (b p) s.eq24 V')) ((𝒮 p).fn271 ((Y p).up n E))
      have := dist_triangle (A.pushforwardEqRes p.1 v₁) (A.pushforwardEqRes p.1 v ⊞₂ s.eq24 • ofRV (A.res p.1) (fn210 (x ∘ Z) V'))
        ((𝒮 p).fn271 (b p) ⊞₂ s.eq24 • ofRV (A.res p.1) (fn210 (x ∘ Z) V'))
      change dist _ ((𝒮 p).fn271 (condProjSmulOfRV Z x (b p) s.eq24 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).fn271 ((Y p) (truncMod p.1 j ∘ E))) ≤ _ at imp2
      change dist _ ((𝒮 p).fn271 ((Y p) (truncMod p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.pow_add_pow_le3 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : permute g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h9 l2 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.fn65 n 10 k) := ⟨by have := s.le187 n 10 k; omega⟩
  have h11 := (Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.pred_toInt_coordOf_of_abs_one (C₀ := 10) n le_rfl)) s ok k 0 x2
  obtain ⟨u, hu, lift⟩ := key _ h11 fun ω => by
    have := ZMod.val_lt (coordOf (s.fn65 n 10 k) 0 ω)
    rw [toInt, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ x8 using Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.zMod_one_pow_isUniform_of_abs_omega s ok h11
  have field42 := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.eq_gt_and field42).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨h17, -⟩ := DefGlobalSystemDegreeFnPredNeZero.isUniform_truncMod_comp_and hj (x8 p)
  obtain ⟨g, rfl⟩ := conj' h17.1 hE.1 fun c => (h17.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ h17, (projAbs_smul_eq_projAbs_and_smul_projAbs g _).1]
  have := hp.1 _ (x8 p)
  have := hp.2
  linarith

end Arithmetic2.E.NSIsUniformP
