import Arithmetic.ExplicitBounds.SubspaceTheorem.OneAddLogAbsDiscr
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem eq_gt_smul_eq {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    fn44 (fun a => c a • u a) = (∏ a, c a) • fn44 u := by
  funext I
  simp only [fn44, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem eq_gt_sum_smul {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    fn44 (fun b => ∑ a, P a b • u a) = P.det • fn44 u := by
  funext I
  simp only [fn44, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (fn207 n s I a)) =
      (Matrix.of fun a b => u b (fn207 n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem eqGt_eq_gt_smul {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    eqGtDefFinImp (fun r => m r • L r) J = (∏ a, m (J a)) • eqGtDefFinImp L J :=
  eq_gt_smul_eq (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem carrierEq_eq_gt_smul {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    carrierEqAbsFinImp (fun r => m r • L r) om = carrierEqAbsFinImp L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext x2
  show (∀ J : Fin k → Fin R, eqGtDefFinImp (fun r => m r • L r) J ⬝ᵥ om = 0 →
      eqGtDefFinImp (fun r => m r • L r) J ⬝ᵥ x2 = 0) ↔
    ∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ om = 0 → eqGtDefFinImp L J ⬝ᵥ x2 = 0
  simp only [eqGt_eq_gt_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem carrierEq_smul_eq_carrierEq {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : carrierEqAbsFinImp L (c • om) = carrierEqAbsFinImp L om := by
  ext x2
  show (∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ (c • om) = 0 → eqGtDefFinImp L J ⬝ᵥ x2 = 0) ↔
    ∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ om = 0 → eqGtDefFinImp L J ⬝ᵥ x2 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem neBot {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : carrierEqAbsFinImp L (fn44 u) = Submodule.span K {fn44 u}) : NeBotAnd L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have h6 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ h6 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : finBasisOfFinrankEqFinImp T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc finBasisOfFinrankEqFinImp T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have h8 : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, eq_gt_sum_smul, carrierEq_smul_eq_carrierEq L h8.ne_zero, hE,
    Submodule.span_singleton_smul_eq h8]

omit [NumberField K] in
theorem span_range_castLE_eq (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (castLEAbbrevEq x k hk)) = fn236 x k := by
  unfold fn236 castLEAbbrevEq
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrank_eq2 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (fn236 x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← span_range_castLE_eq x hk, finrank_span_eq_card (b := castLEAbbrevEq x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem le173 (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : fn236 x k ≤ fn236 x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem zero_eq_bot2 (x : Fin n → Fin n → K) : fn236 x 0 = ⊥ := by
  simp [fn236]

theorem eq_top5 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : fn236 x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [fn236, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem castLE_mem (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    castLEAbbrevEq x k hk a ∈ fn236 x k := by
  rw [← span_range_castLE_eq x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem neBot2 {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (h6 : 1 ≤ k)
    (hE : carrierEqAbsFinImp L (fn44 (castLEAbbrevEq x k hk.le)) =
      Submodule.span K {fn44 (castLEAbbrevEq x k hk.le)}) : NeBotAnd L (fn236 x k) := by
  have hfr := finrank_eq2 hli hk.le
  refine neBot L hfr (castLE_mem x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem sum_fin_log_le {n h6 : ℕ} (lam : Fin n → ℝ) (h8 : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (h9 : 1 ≤ h6) (h10 : h6 ≤ n) (h11 : ∀ h : h6 - 1 < n, lam ⟨h6 - 1,
        h⟩ ≤ 1)
    {q : ℝ} (h14 : 0 ≤ q)
    (hE : ∀ k (hk : k < n), h6 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have h15 : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (h11 (by omega))
      simpa using Real.log_nonpos (h8 _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < h6
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (h11 (by omega))
        have h2 := Real.log_nonpos (h8 _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) h14
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (h8 _).ne' (h8 _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have h16 : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => h15 j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [h16 n]
  rw [h2] at h1
  linarith

theorem zero_le_and_add (c₃ h6 h8 h9 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + h6 + h9 + 1) * ((h8 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (h8 : ℝ) + 1 + R * (n + h8 + h9) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((h6 : ℝ) * ((h8 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (h9 + h8 + 1) + (c₃ : ℝ) * ((h8 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h10 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h11 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ h10 (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ h6 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ h8 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ h9 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h14 : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have h15 : M = ((c₃ : ℝ) + h6 + h9 + 1) * ((h8 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + h6 + h9 + 1 → a * ((h8 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((h8 : ℝ) + 1) ≤ ((c₃ : ℝ) + h6 + h9 + 1) * ((h8 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have h16 : ((c₃ : ℝ) + h6 + h9 + 1) * ((h8 : ℝ) + 1) ≤ M := by
      rw [h15]
      exact le_mul_of_one_le_right (by positivity) h14
    linarith
  have h17 : ((c₃ : ℝ) + h9 + 1) * ((h8 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have h18 : (h6 : ℝ) * ((h8 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have h19 : 0 ≤ M := le_trans (by positivity) h17
  have h20 : (h8 : ℝ) + 1 + R * (n + h8 + h9) ≤ M := by
    have e1 : 0 ≤ ((h8 : ℝ) + 1) * ((h9 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((h8 : ℝ) + 1 + R * (n + h8 + h9)) := by
      ring_nf
      positivity
    have g1 : ((h9 : ℝ) + 1) * ((h8 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + h6 + h9 + 1) * ((h8 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((h8 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (h9 : ℝ) + 1 ≤ (c₃ : ℝ) + h6 + h9 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have x3 := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have h22 : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg h19 (by linarith)) h22
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨h19, h20, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) h19
    linarith
  · have e1 := mul_le_mul_of_nonneg_left h18
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have oneLe7 : (n : ℝ) * (h9 + h8 + 1) + (c₃ : ℝ) * ((h8 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + h9 + 1) * ((h8 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + h9 + 1) * ((h8 : ℝ) + 1)) -
          ((n : ℝ) * (h9 + h8 + 1) + (c₃ : ℝ) * ((h8 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have addLePow := mul_le_mul_of_nonneg_left h17 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have oneLeField2 : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have mulFieldLeField := mul_le_mul_of_nonneg_right oneLeField2 h19
    have mulFieldLePow := mul_le_mul_of_nonneg_left (oneLe7.trans (addLePow.trans mulFieldLeField))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end ExplicitBounds2.SubspaceTheorem2
