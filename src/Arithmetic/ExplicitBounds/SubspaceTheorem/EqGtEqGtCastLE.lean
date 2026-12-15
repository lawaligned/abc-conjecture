import Arithmetic.ExplicitBounds.SubspaceTheorem.DetMem
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSFintypeImpZero
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem zero_le_infiniteNorm2_2 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm2 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem zero_le_finiteNorm2_2 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem le_infiniteNorm2 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm2 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem le_finiteNorm2 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem finitePlace_eq_gt_finiteNorm2_2 {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finiteNorm2 v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v fn94
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply fn94
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (le_finiteNorm2 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem le_one12 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem le82 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem finiteNorm2_le_one (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finiteNorm2 v x ≤ 1 :=
  Real.iSup_le (fun i => le_one12 v (hx i)) zero_le_one

theorem prod_mem_pow_mult {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem subset_and_prod_eq {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finiteNorm2 v x) = ∏ v ∈ F, finiteNorm2 v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := finitePlace_eq_gt_finiteNorm2_2 hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v fn94 => by simp [fn94], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v fn94 => by simp [fn94]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v fn94 => by simp [fn94]

open Classical in
theorem prod_mem_infiniteNorm2_pow {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm2 w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finiteNorm2 v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeLogHeight2 x) := by
  classical
  obtain ⟨F, x2, h8, h6⟩ := subset_and_prod_eq hx hy B
  have hP := prod_abs_eq_one hy
  rw [h8, ← Finset.prod_sdiff x2, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeLogHeight2 x = ((∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) * ∏ w ∈ A, infiniteNorm2 w x ^ w.mult) *
      ((∏ v ∈ F \ B, finiteNorm2 v x) * ∏ v ∈ B, finiteNorm2 v x) := by
    rw [relativeLogHeight2, h6, Finset.prod_sdiff x2, Finset.prod_sdiff (Finset.subset_univ A)]
  have h9 : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finiteNorm2 v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_infiniteNorm2_2 w x) _)
      (Finset.prod_nonneg fun v _ => zero_le_finiteNorm2_2 v x)
  have h10 : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have h11 : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_infiniteNorm2_2 w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) *
        ∏ v ∈ F \ B, finiteNorm2 v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finiteNorm2 v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h9 h10) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg h11 hX2) h10)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x
      = ((∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) *
            ∏ v ∈ F \ B, finiteNorm2 v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem infiniteNorm2_fin_one_eq (w : InfinitePlace K) : infiniteNorm2 w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm2]

theorem finiteNorm2_fin_one_eq (v : FinitePlace K) : finiteNorm2 v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finiteNorm2]

theorem relativeLogHeight2_fin_one_eq : relativeLogHeight2 (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeLogHeight2, infiniteNorm2_fin_one_eq, finiteNorm2_fin_one_eq]

open Classical in
theorem one_le_prod_mem {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := prod_mem_infiniteNorm2_pow (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [infiniteNorm2_fin_one_eq, mul_one]; exact hinf w)
    (fun v => by rw [finiteNorm2_fin_one_eq]; exact le_one12 v hzi) A B
  simpa [infiniteNorm2_fin_one_eq, finiteNorm2_fin_one_eq, relativeLogHeight2_fin_one_eq] using h

theorem relativeLogHeight2_le_prod_infiniteNorm2 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeLogHeight2 x ≤ (∏ w, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x := by
  classical
  obtain ⟨F, x2, -, h6⟩ := subset_and_prod_eq hx one_ne_zero B
  rw [relativeLogHeight2, h6, ← Finset.prod_sdiff x2]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_infiniteNorm2_2 w x) _)
  calc (∏ v ∈ F \ B, finiteNorm2 v x) * ∏ v ∈ B, finiteNorm2 v x ≤ 1 * ∏ v ∈ B, finiteNorm2 v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => zero_le_finiteNorm2_2 v x)
          fun v _ => finiteNorm2_le_one v hxi) (Finset.prod_nonneg fun v _ => zero_le_finiteNorm2_2 v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem eqGt_eq_gt_castLE {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (fn94 : FintypeImpZero v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : fn44 (castLEAbbrevEq x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ fn44 (castLEAbbrevEq x k hk) = 0 →
      eqGtDefFinImp L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      eqGtDefFinImp L (fun a => f (fn207 n k J a)) ⬝ᵥ fn44 (castLEAbbrevEq x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((submatrixDetDef k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (eqGtDefFinImp L (fun a => f (fn207 n k J a)) ⬝ᵥ fn44 (castLEAbbrevEq x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (fn207 n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with M1
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h8
  set ω := fn44 (castLEAbbrevEq x k hk) with h9
  set Y := ⨆ l, v (y l) with x3
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have h10 : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [M1, h8, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, eqGtDefFinImp L (fun a => f (fn207 n k J a)) ⬝ᵥ ω = (submatrixDetDef k B *ᵥ ω) J :=
    fun J => (submatrixDet_eq_gt_mul L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (fn207 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have h11 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (fn207 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have h14 : (Finset.univ.filter fun J : Fin (n.choose k) => (submatrixDetDef k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (eq_zero29 hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, h15⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (fn207 n k J b)) h14
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ h15
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((submatrixDetDef k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [submatrixDet_eq_gt_mul, dotProduct]
    have h := fn94 (Fin (n.choose k))
      (fun I' => eqGtDefFinImp L (fun a => f (fn207 n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (h10 I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := det_le_factorial_mul3 fn94
          (Matrix.of fun a b => L (f (fn207 n k J b)) (fn207 n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [eqGtDefFinImp, fn44] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have h16 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set powLe := (κ k.factorial * E ^ k * ((∏ a, β (fn207 n k I a))⁻¹ * (∏ b, α (fn207 n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with h17
  have h18 : 0 ≤ powLe :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h16 _))
      (mul_nonneg (inv_nonneg.mpr (h11 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have arg18 : ∀ J, v (submatrixDetDef k (adjugate (B * X)) I J * (submatrixDetDef k B *ᵥ y) J) ≤ powLe := by
    intro J
    by_cases tendstoAtTop : (submatrixDetDef k B *ᵥ ω) J = 0
    · have h0 : (submatrixDetDef k B *ᵥ y) J = 0 := by
        rw [submatrixDet_eq_gt_mul]
        exact hy _ (by rw [hθ]; exact tendstoAtTop)
      rw [h0, mul_zero, map_zero]
      exact h18
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h16 _))
          (mul_nonneg (inv_nonneg.mpr (h11 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (submatrixDet_adjugate_le_factorial fn94 hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (h11 I).le)) (mul_nonneg (hκ _) (pow_nonneg h16 _))
      exact inv_anti₀ (hPα J₀) (h15 J tendstoAtTop)
  have hδ : B.det ^ k * (submatrixDetDef k (adjugate X) *ᵥ y) I =
      ∑ J, submatrixDetDef k (adjugate (B * X)) I J * (submatrixDetDef k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (det_pow_smul_submatrixDet k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (submatrixDetDef k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * powLe := by
    rw [hδ]
    simpa [Fintype.card_fin] using fn94 (Fin (n.choose k)) _ powLe h18 arg18
  have h19 : v ((submatrixDetDef k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (fn207 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [h9, ← (commRing11 K n k B B).2.2 (castLEAbbrevEq x k hk)]
    exact det_le_factorial_mul3 fn94 _ (fun a => α (fn207 n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [castLEAbbrevEq] using hG _ _)
  have x4 := (hPα J₀).ne'
  have x5 := (h11 I).ne'
  calc v B.det ^ k * v ((submatrixDetDef k (adjugate X) *ᵥ y) I) *
        v (eqGtDefFinImp L (fun a => f (fn207 n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (submatrixDetDef k (adjugate X) *ᵥ y) I) * v ((submatrixDetDef k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * powLe) *
        (κ k.factorial * ((∏ a, α (fn207 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum h19 (v.nonneg _) (mul_nonneg (hκ _) h18)
    _ = _ := by
        rw [h17, hE]
        field_simp
        ring

end ExplicitBounds2.SubspaceTheorem2.NSFintypeImpZero
