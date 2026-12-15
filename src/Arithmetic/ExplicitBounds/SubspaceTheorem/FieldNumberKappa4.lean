import Arithmetic.ExplicitBounds.SubspaceTheorem.ProdPowMultMulProdMemPowMul
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber17
import Arithmetic.ExplicitBounds.SubspaceTheorem.ExpSumInfiniteEqInfEq
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa5
section

noncomputable section

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix NSFintypeImpZero

theorem fieldNumber_kappa35 {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : FieldNumberFieldFinrank21 C₃) : FieldNumberFieldFinrank13 (kappa35
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T x2 x3 hF a b x lam h6 k hk x4 x5
  by_contra h8
  set ω := fn44 (castLEAbbrevEq x k hk.le) with x6
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with x7
  set I₀ := equivFinMapCastTheorem n k hk.le with hI₀
  have h9 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨isHomogeneousSubOne2, hmono⟩ := fieldNumber30.2.2.2.2.2.2.2 K n R L T x2 x3 hF a b x lam h6
  have h10 : 0 ≤ Real.log |(discr K : ℝ)| := (fieldNumber30.2.2.2.2.2.2.1 K n R L T).1
  have h11 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (h6.2 j).1.1 i
  have h14 : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have h15 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have h16 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp h6.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have h17 : submatrixDetDef k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← fin_eq_gt_single hk.le, ← (commRing11 K n k X X).2.2, x6]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have h18 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (eq_zero29 h16 (h17.trans h)) I₀
    simp at h2
  have h19 : ω ∈ carrierEqAbsFinImp L ω := eqGt_eq_zero_of_mem_carrierEq.mpr fun J tendstoAtTop => tendstoAtTop
  obtain ⟨ω₁, x8, hω₁⟩ : ∃ ω₁ ∈ carrierEqAbsFinImp L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact h8 (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h19)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h18
  let φ : ({g : Fin k → Fin R // eqGtDefFinImp L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => eqGtDefFinImp L g.1) (fun _ => Pi.single c₀ 1)
  have h20 : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have h22 : ω₂ ∈ carrierEqAbsFinImp L ω := Submodule.sub_mem _ x8 (Submodule.smul_mem _ _ h19)
    have h24 : ω c₀ ≠ 0 := hc₀
    have h25 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h24, sub_self]
    have h26 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have h27 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact eqGt_eq_zero_of_mem_carrierEq.mp h22 g hg
        · simp [φ, single_dotProduct, h25]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply h26
    funext l
    have := h27 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have h28 : ∀ (g : Fin k → Fin R) l, eqGtDefFinImp L g l ∈ S := fun g l =>
    det_mem S _ fun a b => (h15 _).mpr (h14 _ _)
  have h29 : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact h28 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have h30 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (eqGtDefFinImp L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := det_le_factorial_mul3 (fintypeImp_eq_gt w.1) (Matrix.of fun a b => L (g b) (fn207 n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (NSFintypeImpZero.le82 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact h30 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, x9, hyS, hyv⟩ := ne_zero_and_eq_zero_and_subring (Nat.choose_pos hk.le) φ h20
  have h33 : ∀ g : Fin k → Fin R, eqGtDefFinImp L g ⬝ᵥ ω = 0 → eqGtDefFinImp L g ⬝ᵥ y = 0 :=
    fun g hg => x9 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using x9 (Sum.inr ())
  have h34 : ∀ l, IsIntegral ℤ (y l) := fun l => (h15 _).mp (hyS S h29 l)
  set Pred12 : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with h35
  have h36 : 0 ≤ Pred12 := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ Pred12 := fun w l =>
    hyv w.1 _ (fintypeImp_eq_gt w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := submatrixDetDef k (adjugate X) *ᵥ y with h37
  obtain ⟨I, x10, x11⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have h38 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have h39 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : submatrixDetDef k X *ᵥ δ = X.det ^ k • y := by
        have h40 := submatrixDet_mul_submatrixDet_adjugate k X
        calc submatrixDetDef k X *ᵥ δ = (submatrixDetDef k X * submatrixDetDef k (adjugate X)) *ᵥ y := by
              rw [h37, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [h40, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = submatrixDetDef k X *ᵥ δ := h1.symm
        _ = submatrixDetDef k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ h38
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, h17]
    have h2 := congrFun h39 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at h39
    exact hy0 ((smul_eq_zero.mp h39).resolve_left (pow_ne_zero _ h16))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (h15 _).mpr (h11 c r)
  have h41 : IsIntegral ℤ (δ I) := by
    rw [← h15, h37]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (det_mem S _ fun a b => hadj _ _) (hyS S h29 J)
  have h42 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (h15 _).mp (det_mem S _ fun a b => (h15 _).mpr (h11 _ _))
  have h43 : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (x2 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (x2 w i) j)).mp (hF.1 w))).ne_zero
  have h44 : ∀ v ∈ T, (Matrix.of fun i j => L (x3 v i) j).det ≠ 0 := fun v fn94 =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (x3 v i) j)).mp (hF.2 v fn94))).ne_zero
  have h45 : ∀ v : FinitePlace K, 0 < absNormAsIdealDef v := fun v => by
    unfold absNormAsIdealDef
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have h46 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (x2 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (x2 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(h6.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((ImpImp4.eqInfEq L T x2 x3).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((ImpImp4.eqInfEq L T x2 x3).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (x2 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h47 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (x3 v i) j) *ᵥ x j) i) ≤ absNormAsIdealDef v ^ (-(a v i : ℤ)) * 1 := by
    intro v fn94 i j
    rw [mul_one]
    exact (h6.2 j).1.2 v fn94 i
  have hinf := fun w : InfinitePlace K => eqGt_eq_gt_castLE (fintypeImp_eq_gt w.1)
    (fun m => Nat.cast_nonneg m) L (x2 w) (h43 w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) isHomogeneousSubOne2 (h46 w) (Real.exp_pos h₁).le
    (fun r l => (NSFintypeImpZero.le82 w _).trans (hL r l).2) hk.le h18 y h33 I
  choose x12 h48 x13 using hinf
  have hfin := fun (v : FinitePlace K) (fn94 : v ∈ T) => eqGt_eq_gt_castLE
    (fintypeImp_eq_gt_one v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (x3 v) (h44 v fn94) x
    (fun i => absNormAsIdealDef v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (h45 v) _)
    (fun _ => one_pos) (h47 v fn94) zero_le_one (fun r l => le_one12 v (h14 r l))
    hk.le h18 y h33 I
  choose! x14 h49 x15 using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => isHomogeneousSubOne2 j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (fn207 n k I b))⁻¹ with hρ
  have h50 : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (isHomogeneousSubOne2 _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (isHomogeneousSubOne2 _).le))
  have h51 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set x16 : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with h52
  have h53 : 0 < x16 := by rw [h52]; positivity
  have h54 : 0 < Pred12 := by rw [h35]; positivity
  have h55 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (x2 w i) j).det ^ k * w (δ I) *
        w (eqGtDefFinImp L (fun a => x2 w (fn207 n k (x12 w) a)) ⬝ᵥ ω) ≤
      x16 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Pred12 * ρ := fun w =>
    (x13 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) h36) (mul_nonneg h53.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) h50)
  have h56 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (x3 v i) j).det ^ k * v (δ I) *
        v (eqGtDefFinImp L (fun a => x3 v (fn207 n k (x14 v) a)) ⬝ᵥ ω) ≤
      (∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ))) ^ k := by
    intro v fn94
    have h57 : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => le_one12 v (h34 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (h45 v) _).le) _
    refine (x15 v fn94).trans ?_
    calc _ = (∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left h57 hP0
      _ = _ := mul_one _
  have x17 := prod_pow_mult_mul (k := k) T
    (fun w => w (Matrix.of fun i j => L (x2 w i) j).det) (fun w => w (δ I))
    (fun w => w (eqGtDefFinImp L (fun a => x2 w (fn207 n k (x12 w) a)) ⬝ᵥ ω))
    (fun w => x16 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Pred12 * ρ)
    (fun v => v (Matrix.of fun i j => L (x3 v i) j).det) (fun v => v (δ I))
    (fun v => v (eqGtDefFinImp L (fun a => x3 v (fn207 n k (x14 v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    h55 h56
  have hU : (∏ w : InfinitePlace K,
        (x16 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Pred12 * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ))) ^ k =
      x16 ^ d * Pred12 ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x2 x3) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (x16 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Pred12 * ρ) ^ w.mult =
        (x16 * Pred12 * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (x16 * Pred12 * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, exp_sumInfinite_eqInf_eq]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T x2 x3 hF a b x lam h6
  have h58 : (∏ j, lam j) ^ d * Real.exp (sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x2 x3) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * oneAddLogAbsDiscr K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := one_le_prod_mem x11 h41 (house_nonneg (δ I))
      (fun w => NSFintypeImpZero.le82 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set eqGtOneSubWindowInd : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with h59
  have h60 : 1 ≤ eqGtOneSubWindowInd := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have h61 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => x2 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => x3 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => x2 w = γ),
          w (Matrix.of fun i j => L (x2 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => x3 v = γ), v (Matrix.of fun i j => L (x3 v i) j).det) *
        eqGtOneSubWindowInd ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have h62 : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => x2 w = γ),
          w (Matrix.of fun i j => L (x2 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => x3 v = γ), v (Matrix.of fun i j => L (x3 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases h8 : (Finset.univ.filter fun w => x2 w = γ).Nonempty ∨
        (T.filter fun v => x3 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases h8 with ⟨w, hw⟩ | ⟨v, fn94⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h43 w
        · rw [Finset.mem_filter] at fn94
          rw [← fn94.2]
          exact h44 v fn94.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (h15 _).mp (det_mem S _ fun i j => (h15 _).mpr (h14 _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ eqGtOneSubWindowInd := fun w =>
        (det_le_factorial_mul3 (fintypeImp_eq_gt w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (NSFintypeImpZero.le82 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [h59]))
      have h1 := one_le_prod_mem hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => x2 w = γ) (T.filter fun v => x3 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => x2 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => x2 w = γ),
            w (Matrix.of fun i j => L (x2 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => x3 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => x3 v = γ), v (Matrix.of fun i j => L (x3 v i) j).det :=
        Finset.prod_congr rfl fun v fn94 => by rw [(Finset.mem_filter.mp fn94).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((prod_mem_pow_mult h60 _).trans_eq (by rw [hd])) h62)
    · rw [not_or] at h8
      rw [Finset.not_nonempty_iff_eq_empty.mp h8.1, Finset.not_nonempty_iff_eq_empty.mp h8.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ h60
  have h63 := prod_pow_mult_mul_prod_mem_powMul x2 T x3 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (x2 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (x3 v i) j).det) h61 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at h63
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have h64 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨h65, h66⟩ := fieldNumber30.2.2.1 K _ ω h18
  have h67 : (d : ℝ) ≠ 0 := h9.ne'
  have h68 : Real.log (relativeLogHeight2 ω) = (d : ℝ) * affineHeight2 ω := by
    rw [affineHeight2, hd]
    field_simp
  have h69 : 1 ≤ relativeLogHeight2 ω := by
    have h0 : 0 ≤ Real.log (relativeLogHeight2 ω) := by rw [h68]; exact mul_nonneg h9.le h66
    exact (Real.log_nonneg_iff h65).mp h0
  have h70 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => x2 w (fn207 n k (x12 w) a)) = γ),
          infiniteNorm2 w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => x3 v (fn207 n k (x14 v) a)) = γ), finiteNorm2 v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => x2 w (fn207 n k (x12 w) a)) = γ),
          w (eqGtDefFinImp L (fun a => x2 w (fn207 n k (x12 w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => x3 v (fn207 n k (x14 v) a)) = γ),
          v (eqGtDefFinImp L (fun a => x3 v (fn207 n k (x14 v) a)) ⬝ᵥ ω)) * (c₂ ^ d * relativeLogHeight2 ω) := by
    intro γ
    by_cases h8 : (Finset.univ.filter fun w => (fun a => x2 w (fn207 n k (x12 w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => x3 v (fn207 n k (x14 v) a)) = γ).Nonempty
    · have h71 : eqGtDefFinImp L γ ⬝ᵥ ω ≠ 0 := by
        rcases h8 with ⟨w, hw⟩ | ⟨v, fn94⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h48 w
        · rw [Finset.mem_filter] at fn94
          rw [← fn94.2]
          exact h49 v fn94.1
      have h72 : ∀ w : InfinitePlace K, w (eqGtDefFinImp L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm2 w ω := by
        intro w
        have h := fintypeImp_eq_gt w.1 (Fin (n.choose k)) (fun l => eqGtDefFinImp L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm2 w ω)
          (mul_nonneg (by positivity) (NSFintypeImpZero.zero_le_infiniteNorm2_2 w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (h30 w γ l) (le_infiniteNorm2 w ω l) (apply_nonneg _ _) (by positivity))
        calc w (eqGtDefFinImp L γ ⬝ᵥ ω) = w.1 (∑ l, eqGtDefFinImp L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm2 w ω := by rw [Fintype.card_fin, hc₂]; ring
      have h73 : ∀ v : FinitePlace K, v (eqGtDefFinImp L γ ⬝ᵥ ω) ≤ finiteNorm2 v ω := by
        intro v
        have h := fintypeImp_eq_gt_one v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => eqGtDefFinImp L γ l * ω l) (finiteNorm2 v ω) (NSFintypeImpZero.zero_le_finiteNorm2_2 v ω) (fun l => by
            rw [map_mul]
            calc v.1 (eqGtDefFinImp L γ l) * v.1 (ω l) ≤ 1 * finiteNorm2 v ω :=
                  mul_le_mul (le_one12 v ((h15 _).mp (h28 γ l))) (le_finiteNorm2 v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finiteNorm2 v ω := one_mul _)
        calc v (eqGtDefFinImp L γ ⬝ᵥ ω) = v.1 (∑ l, eqGtDefFinImp L γ l * ω l) := rfl
          _ ≤ 1 * finiteNorm2 v ω := h
          _ = finiteNorm2 v ω := one_mul _
      have h1 := prod_mem_infiniteNorm2_pow h18 h71 (by linarith) h72 h73
        (Finset.univ.filter fun w => (fun a => x2 w (fn207 n k (x12 w) a)) = γ)
        (T.filter fun v => (fun a => x3 v (fn207 n k (x14 v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => x2 w (fn207 n k (x12 w) a)) = γ),
            w (eqGtDefFinImp L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => x2 w (fn207 n k (x12 w) a)) = γ),
            w (eqGtDefFinImp L (fun a => x2 w (fn207 n k (x12 w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => x3 v (fn207 n k (x14 v) a)) = γ),
            v (eqGtDefFinImp L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => x3 v (fn207 n k (x14 v) a)) = γ),
            v (eqGtDefFinImp L (fun a => x3 v (fn207 n k (x14 v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v fn94 => by rw [(Finset.mem_filter.mp fn94).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((prod_mem_pow_mult h64 _).trans_eq (by rw [hd])) h65.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at h8
      rw [Finset.not_nonempty_iff_eq_empty.mp h8.1, Finset.not_nonempty_iff_eq_empty.mp h8.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h64) h69
  have x18 := prod_pow_mult_mul_prod_mem_powMul (fun w => fun a => x2 w (fn207 n k (x12 w) a)) T
    (fun v => fun a => x3 v (fn207 n k (x14 v) a)) (fun w => infiniteNorm2 w ω)
    (fun w => w (eqGtDefFinImp L (fun a => x2 w (fn207 n k (x12 w) a)) ⬝ᵥ ω)) (fun v => finiteNorm2 v ω)
    (fun v => v (eqGtDefFinImp L (fun a => x3 v (fn207 n k (x14 v) a)) ⬝ᵥ ω)) h70
    (fun w => NSFintypeImpZero.zero_le_infiniteNorm2_2 w ω) (fun v => NSFintypeImpZero.zero_le_finiteNorm2_2 v ω)
  have x19 := relativeLogHeight2_le_prod_infiniteNorm2 h18 h42 T
  have h74 : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (isHomogeneousSubOne2 _) (isHomogeneousSubOne2 _)
  have h75 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have h76 : 0 < ∏ b, lam (fn207 n k I b) := Finset.prod_pos fun b _ => isHomogeneousSubOne2 _
    have hl := isHomogeneousSubOne2 ⟨k - 1, by omega⟩
    have h := prod_fin_castLE_mul isHomogeneousSubOne2 hmono hk x4 x10
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (fn207 n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos h76 hl)).mpr h
  have h77 : 0 ≤ (∏ w : InfinitePlace K,
        w (eqGtDefFinImp L (fun a => x2 w (fn207 n k (x12 w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (eqGtDefFinImp L (fun a => x3 v (fn207 n k (x14 v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (x2 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (x3 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have h78 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x2 x3) a b) := by positivity
  have h79 := log_relativeLogHeight2_add_mul h65 h74 h53 h54 h50 h78 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < eqGtOneSubWindowInd) h77 hD0 x19 x18 hΔ h63
    (x17.trans_eq hU) h58 h75
  rw [Real.log_exp] at h79
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h79
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (x2 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := log_pow_mul_factorial hk.le hR1 hh₁
  rw [← h52, ← h35, ← hc₂, ← h59] at hconst
  have hs : 1 + h₁ ≤ oneAddLogAbsDiscr K h₁ := by unfold oneAddLogAbsDiscr; linarith
  have h81 : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have h82 := mul_le_mul_of_nonneg_left hconst h9.le
  have h83 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h81) h9.le
  have h84 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have x20 := mul_le_mul_of_nonneg_right h84 (mul_nonneg h9.le h66)
  have h85 : 0 ≤ (C₃ n R d : ℝ) * oneAddLogAbsDiscr K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold oneAddLogAbsDiscr; linarith)
  have h86 : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have h87 : (k : ℝ) ≤ d * n := by
    have h88 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := h88
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right h86 (Nat.cast_nonneg n)
  have x21 := mul_le_mul_of_nonneg_right h87 h85
  have h89 := x5
  push_cast [kappa35] at h89
  have x22 := mul_lt_mul_of_pos_left h89 h9
  have x23 := mul_nonneg h9.le h66
  rw [h68] at h79
  linarith [h79, h82, h83, x20, x21, x22, x23]

end ExplicitBounds2.SubspaceTheorem2
