import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSFinImpFin
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def absExistsFin (x : Fin n → Fin n → K) (k : ℕ) : Set (Fin n → K) :=
  {z | ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧
    (∀ i : Fin n, k ≤ i.val → t i = 0) ∧ z = ∑ i, t i • x i}

omit [NumberField K] in
theorem zero_fin_imp_mem_absExists (x : Fin n → Fin n → K) (k : ℕ) :
    (0 : Fin n → K) ∈ absExistsFin x k :=
  ⟨0, fun _ => isIntegral_zero, fun _ _ => rfl, by simp⟩

omit [NumberField K] in
theorem add_mem_absExists3 {x : Fin n → Fin n → K} {k : ℕ} {y z : Fin n → K}
    (hy : y ∈ absExistsFin x k) (hz : z ∈ absExistsFin x k) : y + z ∈ absExistsFin x k := by
  obtain ⟨t, ht, h6, rfl⟩ := hy
  obtain ⟨u, hu, hu0, rfl⟩ := hz
  refine ⟨t + u, fun i => (ht i).add (hu i), fun i hi => by simp [h6 i hi, hu0 i hi], ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

omit [NumberField K] in
theorem smul_mem_absExists3 {x : Fin n → Fin n → K} {k : ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ absExistsFin x k) : c • z ∈ absExistsFin x k := by
  obtain ⟨t, ht, h6, rfl⟩ := hz
  refine ⟨c • t, fun i => hc.mul (ht i), fun i hi => by simp [h6 i hi], ?_⟩
  simp [Finset.smul_sum, smul_smul]

omit [NumberField K] in
theorem sum_mem_absExists2 {x : Fin n → Fin n → K} {k : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ absExistsFin x k) : ∑ i ∈ s, f i ∈ absExistsFin x k :=
  Finset.sum_induction f (· ∈ absExistsFin x k) (fun _ _ => add_mem_absExists3)
    (zero_fin_imp_mem_absExists x k) h

omit [NumberField K] in
theorem absExists_subset_absExists {x : Fin n → Fin n → K} {k k' : ℕ} (h : k ≤ k') :
    absExistsFin x k ⊆ absExistsFin x k' := by
  rintro z ⟨t, ht, h6, rfl⟩
  exact ⟨t, ht, fun i hi => h6 i (h.trans hi), rfl⟩

omit [NumberField K] in
theorem mem_absExists_add_one2 (x : Fin n → Fin n → K) (l : Fin n) :
    x l ∈ absExistsFin x (l.val + 1) := by
  refine ⟨Pi.single l 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = l
    · subst h; simpa using isIntegral_one
    · simpa [Pi.single_apply, h] using isIntegral_zero
  · have : i ≠ l := by rintro rfl; omega
    simp [this]
  · simp [Pi.single_apply, ite_smul]

theorem zero_le3 (v : FinitePlace K) (c : K) : 0 ≤ v c := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]; exact norm_nonneg _

theorem le_one5 (v : FinitePlace K) {c : K} (hc : IsIntegral ℤ c) :
    v c ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r : 𝓞 K, (r : K) = c := ⟨⟨c, hc⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K v.maximalIdeal r

theorem zero_fin_imp_mem (A : ImpImp4 K n) (a : FinitePlace K → Fin n → ℕ) :
    (0 : Fin n → K) ∈ fn226 A a := by
  refine ⟨fun _ => isIntegral_zero, fun v _ i => ?_⟩
  simp only [mulVec_zero, Pi.zero_apply, map_zero]
  exact zpow_nonneg (Nat.cast_nonneg _) _

theorem add_mem2 {A : ImpImp4 K n} {a : FinitePlace K → Fin n → ℕ} {y z : Fin n → K}
    (hy : y ∈ fn226 A a) (hz : z ∈ fn226 A a) : y + z ∈ fn226 A a := by
  refine ⟨fun j => (hy.1 j).add (hz.1 j), fun v fn94 i => ?_⟩
  rw [mulVec_add, Pi.add_apply]
  exact (FinitePlace.add_le v _ _).trans (max_le (hy.2 v fn94 i) (hz.2 v fn94 i))

theorem smul_mem2 {A : ImpImp4 K n} {a : FinitePlace K → Fin n → ℕ} {c : K}
    (hc : IsIntegral ℤ c) {z : Fin n → K} (hz : z ∈ fn226 A a) : c • z ∈ fn226 A a := by
  refine ⟨fun j => hc.mul (hz.1 j), fun v fn94 i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  calc v c * v ((A.fin v *ᵥ z) i) ≤ 1 * v ((A.fin v *ᵥ z) i) :=
        mul_le_mul_of_nonneg_right (le_one5 v hc)
          (zero_le3 v _)
    _ ≤ _ := by rw [one_mul]; exact hz.2 v fn94 i

theorem sum_mem2 {A : ImpImp4 K n} {a : FinitePlace K → Fin n → ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ fn226 A a) : ∑ i ∈ s, f i ∈ fn226 A a :=
  Finset.sum_induction f (· ∈ fn226 A a) (fun _ _ => add_mem2) (zero_fin_imp_mem A a) h

def spanAbsLt (X : Fin n → Fin n → ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (X '' {i | i.val < k})

theorem spanAbs_le_spanAbs2 (X : Fin n → Fin n → ℂ) {k k' : ℕ} (h : k ≤ k') :
    spanAbsLt X k ≤ spanAbsLt X k' :=
  Submodule.span_mono (Set.image_mono fun i (hi : i.val < k) => lt_of_lt_of_le hi h)

theorem mem_spanAbs_add_one (X : Fin n → Fin n → ℂ) (l : Fin n) :
    X l ∈ spanAbsLt X (l.val + 1) :=
  Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩

theorem sum_smul_mem_spanAbs (X : Fin n → Fin n → ℂ) {k : ℕ} (c : Fin n → ℂ)
    (hc : ∀ i : Fin n, k ≤ i.val → c i = 0) : ∑ i, c i • X i ∈ spanAbsLt X k := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : i.val < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rw [hc i (not_lt.mp h), zero_smul]; exact Submodule.zero_mem _

theorem fin_le_imp_eq {X : Fin n → Fin n → ℂ} {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ spanAbsLt X k) :
    ∃ c : Fin n → ℂ, (∀ i : Fin n, k ≤ i.val → c i = 0) ∧ u = ∑ i, c i • X i := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hu
  refine ⟨l, fun i hi => (Finsupp.mem_supported' ℂ l).mp hl i (by simp; omega), ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]

theorem spanAbs_le_spanAbs (X Y : Fin n → Fin n → ℂ)
    (h : ∀ l : Fin n, Y l - X l ∈ spanAbsLt X l.val) (k : ℕ) :
    spanAbsLt X k ≤ spanAbsLt Y k := by
  have key : ∀ m, ∀ l : Fin n, l.val = m → X l ∈ spanAbsLt Y (l.val + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hl
      have hsub : spanAbsLt X l.val ≤ spanAbsLt Y (l.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i.val < l.val := hi
        exact spanAbs_le_spanAbs2 Y (by omega) (ih i.val (by omega) i rfl)
      have hXY : X l = Y l - (Y l - X l) := by abel
      rw [hXY]
      exact Submodule.sub_mem _ (mem_spanAbs_add_one Y l) (hsub (h l))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i.val < k := hi
  exact spanAbs_le_spanAbs2 Y (by omega) (key _ i rfl)

def eqGtExpSub (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (Real.exp (-b w i) : ℂ)) * (A.inf w).map w.embedding

def embeddingTheoremImpImp (w : InfinitePlace K) (z : Fin n → K) : Fin n → ℂ := fun k => w.embedding (z k)

theorem norm_eqGt_mul_norm_eq (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ‖(eqGtExpSub A b w *ᵥ embeddingTheoremImpImp w z) i‖ = Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) := by
  have hz : embeddingTheoremImpImp w z = w.embedding ∘ z := rfl
  rw [eqGtExpSub, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hz, ← RingHom.map_mulVec,
    InfinitePlace.norm_embedding_eq]

theorem embeddingTheorem_add_eq_embeddingTheorem (w : InfinitePlace K) (y z : Fin n → K) :
    embeddingTheoremImpImp w (y + z) = embeddingTheoremImpImp w y + embeddingTheoremImpImp w z := by
  funext k; simp [embeddingTheoremImpImp]

theorem embeddingTheorem_sub_eq_embeddingTheorem (w : InfinitePlace K) (y z : Fin n → K) :
    embeddingTheoremImpImp w (y - z) = embeddingTheoremImpImp w y - embeddingTheoremImpImp w z := by
  funext k; simp [embeddingTheoremImpImp]

theorem embeddingTheorem_sum_smul_eq (w : InfinitePlace K) (t : Fin n → K) (x : Fin n → Fin n → K) :
    embeddingTheoremImpImp w (∑ i, t i • x i) = ∑ i, w.embedding (t i) • embeddingTheoremImpImp w (x i) := by
  funext k; simp [embeddingTheoremImpImp, Finset.sum_apply, map_sum]

omit [NumberField K] in
theorem embedding_eq_zero2 {w : InfinitePlace K} (hw : w.IsReal) (c : K) :
    (w.embedding c).im = 0 := by
  rw [← InfinitePlace.embedding_of_isReal_apply hw]; exact Complex.ofReal_im _

theorem eqGt_eq_zero (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ)
    {w : InfinitePlace K} (hw : w.IsReal) (r k : Fin n) : (eqGtExpSub A b w r k).im = 0 := by
  rw [eqGtExpSub, diagonal_mul, Matrix.map_apply, Complex.mul_im, Complex.ofReal_im,
    embedding_eq_zero2 hw]
  simp

theorem isUnit_eqGt (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (hA : IsUnit (A.inf w)) : IsUnit (eqGtExpSub A b w) := by
  refine IsUnit.mul ?_ (hA.map w.embedding.mapMatrix)
  rw [isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

omit [NumberField K] in
theorem linearIndependent_eq_gt_embeddingTheorem {x : Fin n → Fin n → K} (hx : LinearIndependent K x)
    (w : InfinitePlace K) : LinearIndependent ℂ fun l => embeddingTheoremImpImp w (x l) := by
  have h1 : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr (h1.map w.embedding.mapMatrix)

def FinImpFinLeImp (M : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → Fin n → ℂ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
    ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • X i) (π j)‖ ≤
      2 ^ (j.val - k) *
        ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • X l) (π i)‖ else 0

theorem FinImpFinLeImp.norm_mul_norm_le {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (h : FinImpFinLeImp M X π) {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ spanAbsLt X k) (j : Fin n) (hj : k ≤ j.val) :
    ‖(M *ᵥ u) (π j)‖ ≤
      2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ u) (π i)‖ else 0 := by
  obtain ⟨c, hc, rfl⟩ := fin_le_imp_eq hu
  exact h k c hc j hj

theorem aux108 {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (hM : IsUnit M) (hX : LinearIndependent ℂ X)
    (hπ : FinImpFinLeImp M X π) (J : Fin n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ r, ‖(M *ᵥ X J) r‖ ≤ μ) :
    ∃ u ∈ spanAbsLt X J.val, (∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0) ∧
      ∀ i : Fin n, ‖(M *ᵥ (X J + u)) (π i)‖ ≤ (1 + 2 ^ n * n) * μ := by
  have hj : J.val ≤ n := J.isLt.le
  let e : Fin J.val → Fin n := Fin.castLE hj
  let Q : Matrix (Fin J.val) (Fin J.val) ℂ := fun i l => (M *ᵥ X (e l)) (π (e i))
  have hQ : ∀ (c : Fin J.val → ℂ) (i : Fin J.val),
      (Q *ᵥ c) i = (M *ᵥ ∑ l, c l • X (e l)) (π (e i)) := by
    intro c i
    show ∑ l, Q i l * c l = _
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ c : Fin J.val → ℂ, ∑ l, c l • X (e l) ∈ spanAbsLt X J.val := fun c =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e l, l.isLt, rfl⟩)
  have hz : ∀ c : Fin J.val → ℂ, Q *ᵥ c = 0 → c = 0 := by
    intro c hc
    set u := ∑ l, c l • X (e l)
    have h0 : ∀ i : Fin n, i.val < J.val → (M *ᵥ u) (π i) = 0 := by
      intro i hi
      have h8 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← h8, ← hQ, hc, Pi.zero_apply]
    have h1 : ∀ i : Fin n, (M *ᵥ u) (π i) = 0 := by
      intro i
      by_cases hi : i.val < J.val
      · exact h0 i hi
      · have hle := hπ.norm_mul_norm_le (hmem c) i (not_lt.mp hi)
        have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) = 0 :=
          Finset.sum_eq_zero fun i' _ => by by_cases h : i'.val < J.val <;> simp [h, h0]
        rw [hs, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
    have h2 : M *ᵥ u = 0 := by
      funext r
      rw [← π.apply_symm_apply r]
      exact h1 _
    have h3 : u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [h2, mulVec_zero])
    funext i
    exact Fintype.linearIndependent_iff.mp (hX.comp e (Fin.castLE_injective hj)) c h3 i
  have hinj : Function.Injective Q.mulVec := fun c c' h =>
    sub_eq_zero.mp (hz _ (by rw [mulVec_sub, h, sub_self]))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)) (fun i => -(M *ᵥ X J) (π (e i)))
  set u := ∑ l, c l • X (e l)
  have h9 : ∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0 := by
    intro i hi
    have h8 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
    have h := congr_fun hc ⟨i.val, hi⟩
    rw [hQ, h8] at h
    rw [mulVec_add, Pi.add_apply, h, add_neg_cancel]
  refine ⟨u, hmem c, h9, fun i => ?_⟩
  have hC : 0 ≤ (1 + 2 ^ n * n : ℝ) * μ := by positivity
  by_cases hi : i.val < J.val
  · rw [h9 i hi, norm_zero]; exact hC
  have hs :
      (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) ≤ n * μ := by
    calc (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0)
        ≤ ∑ _i' : Fin n, μ := by
          refine Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h
          · have h' := h9 i' h
            rw [mulVec_add, Pi.add_apply, add_eq_zero_iff_neg_eq] at h'
            rw [← h', norm_neg]; exact hμ _
          · exact hμ0
      _ = n * μ := by simp
  have hp : (2 : ℝ) ^ (i.val - J.val) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hu' := hπ.norm_mul_norm_le (hmem c) i (not_lt.mp hi)
  rw [mulVec_add, Pi.add_apply]
  calc ‖(M *ᵥ X J) (π i) + (M *ᵥ u) (π i)‖ ≤ μ + 2 ^ n * (n * μ) := by
        refine (norm_add_le _ _).trans (add_le_add (hμ _) (hu'.trans ?_))
        exact mul_le_mul hp hs (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)
          (by positivity)
    _ = (1 + 2 ^ n * n) * μ := by ring

theorem mul_add_sum_smul {M : Matrix (Fin n) (Fin n) ℂ} {Y : Fin n → ℂ}
    {V : Fin n → Fin n → ℂ} (τ : Fin n → ℂ) (hM : ∀ r k, (M r k).im = 0)
    (hY : ∀ k, (Y k).im = 0) (hV : ∀ l k, (V l k).im = 0) (r : Fin n) :
    (M *ᵥ (Y + ∑ l, ((τ l).re : ℂ) • V l)) r =
      (((M *ᵥ (Y + ∑ l, τ l • V l)) r).re : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Complex.mul_re, Complex.mul_im, hM, hY,
      hV, Complex.re_sum, Complex.im_sum]

end ExplicitBounds2.SubspaceTheorem2.NSFinImpFin
