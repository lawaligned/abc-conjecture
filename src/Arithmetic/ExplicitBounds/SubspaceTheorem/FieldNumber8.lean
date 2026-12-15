import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber11
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldAbsolute
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberFieldFin
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix Height Height.AdmissibleAbsValues

section Admissible

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem nonarchAbsVal_eq_iSup_hasFiniteMulSupport {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i, (Function.mulSupport fun v : nonarchAbsVal (K := F) ↦
      if x i = 0 then (1 : ℝ) else v.val (x i)).Finite := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simp only [if_neg h]
      exact AdmissibleAbsValues.hasFiniteMulSupport h
  refine (Set.finite_iUnion hfin).subset fun v fn94 => ?_
  rw [Set.mem_iUnion]
  by_contra! H
  apply fn94
  have H1 : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi => by
    have := H i
    rw [Function.notMem_mulSupport, if_neg hi] at this
    exact this
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le i₀ (H1 i₀ hi₀).ge)
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le_one
  · exact (H1 i hi).le

private theorem mulHeight_le_mulHeight {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → F} {X : ι'
    → F}
    (hX : X ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (h11 : ∀ v ∈ archAbsVal (K := F), ⨆ i, v (x i) ≤ c * ⨆ i, v (X i))
    (hna : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v (x i) ≤ ⨆ i, v (X i)) :
    mulHeight x ≤ c ^ totalWeight F * mulHeight X := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mulHeight X)
  rw [mulHeight_eq hx, mulHeight_eq hX]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤
      c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v ↦ c * ⨆ i, v (X i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) h11
      _ = c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hF : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) :=
    finprod_le_finprod₀ (nonarchAbsVal_eq_iSup_hasFiniteMulSupport hx)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (nonarchAbsVal_eq_iSup_hasFiniteMulSupport hX)
      fun v => hna v.1 v.2
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  have h6 : 0 ≤ c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha
        exact Real.iSup_nonneg_of_nonnegHomClass v _)
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod * ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)
      ≤ (c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod) *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) := mul_le_mul hA hF hF0 h6
    _ = c ^ totalWeight F * ((archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i)) := by ring

theorem mulHeight_cons_one_zero (n : ℕ) : mulHeight (Fin.cons (1 : F) (0 : Fin n → F)) = 1 := by
  have h8 : (Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp⟩
  have h1 : ∀ v : AbsoluteValue F ℝ, ⨆ t, v ((Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F)
      t) = 1 :=
    fun v => le_antisymm
      (ciSup_le fun t => Fin.cases (by simp) (fun t => by simp) t)
      (Finite.le_ciSup_of_le 0 (by simp))
  rw [mulHeight_eq h8]
  simp only [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, finprod_one, mul_one]

end Admissible

variable {K : Type} [Field K] [NumberField K]

theorem eq_single_one_and {n R k : ℕ} {L : Fin R → Fin n → K}
    {ω : Fin (n.choose k) → K} (hω : ω ≠ 0) (hR : carrierEqAbsFinImp L ω = K ∙ ω) :
    ∃ (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K) (i₀ j₀ : Fin (n.choose k)) (c : K),
      A i₀ = Pi.single j₀ 1 ∧ (∀ i, i ≠ i₀ → ∃ J : Fin k → Fin R, A i = eqGtDefFinImp L J) ∧
      c ≠ 0 ∧ c • ω = A.cramer (Pi.single i₀ 1) := by
  classical
  let N := n.choose k
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => eqGtDefFinImp L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => eqGtDefFinImp L J.1
  have hmem : ∀ z, z ∈ carrierEqAbsFinImp L ω ↔
      ∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ ω = 0 → eqGtDefFinImp L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have h11 : LinearMap.ker F.mulVecLin = carrierEqAbsFinImp L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J tendstoAtTop
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tendstoAtTop⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have h14 : Module.finrank K (carrierEqAbsFinImp L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [h11, h14, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, h15, x2⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card x2
    rw [Subtype.range_coe, h15] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, h16⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨x2, by rw [Subtype.range_coe, h15]; exact h16⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have h9 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have h17 : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [h17, Equiv.apply_symm_apply] at h1
    have h8 : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, h8] using h1
  have h18 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [h17, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have h10 : v ≠ 0 := fun h => h9 (by rw [← h18, h, Pi.zero_apply])
  have h19 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h20 : v ∈ carrierEqAbsFinImp L ω := by
    rw [hmem]
    intro J tendstoAtTop
    apply h19
    rw [h15]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tendstoAtTop⟩⟩, rfl⟩
  rw [hR] at h20
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h20
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h10 (by rw [← hc, zero_smul])
  refine ⟨A, e.symm none, j₀, c, ?_, fun i hi => ?_, hc0, hc⟩
  · show g (e (e.symm none)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · have hsome : e i ≠ none := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rcases h22 : e i with _ | ⟨r, hr⟩
    · exact absurd h22 hsome
    · obtain ⟨J, tendstoAtTop⟩ := hsF hr
      refine ⟨J.1, ?_⟩
      show g (e i) = _
      rw [h22]
      exact tendstoAtTop.symm

omit [NumberField K] in
theorem eqGt_le_mul_prod {n R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R)
    (I : Fin (n.choose k)) (v : AbsoluteValue K ℝ) (C : ℝ)
    (hC : C = k.factorial ∨ (C = 1 ∧ IsNonarchimedean v)) :
    v (eqGtDefFinImp L J I) ≤
      C * ∏ a, ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) := by
  let M : Matrix (Fin k) (Fin k) K := (Matrix.of fun a b => L (J b) (fn207 n k I a))ᵀ
  have hM : ∀ a b, v (M a b) ≤ ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) :=
    fun a b => Finite.le_ciSup_of_le (fn207 n k I b).succ (by simp [M])
  have h9 : eqGtDefFinImp L J I = M.det := (Matrix.det_transpose _).symm
  rw [h9]
  rcases hC with rfl | ⟨rfl, fn94⟩
  · have := fieldAbsolute2 K v k M (fun a => ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t))
      (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun a => Real.iSup_nonneg_of_nonnegHomClass v _) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun a b => by simpa using hM a b)
    simpa using this
  · rw [one_mul]
    exact fieldAbsolute7 K v fn94 k M _ hM

private theorem affineHeight2_eq_log_mulHeight_div_finrank {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    affineHeight2 x = Real.log (mulHeight x) / Module.finrank ℚ K := by
  unfold affineHeight2
  rw [relativeLogHeight2_eq_mulHeight2 hx]

private theorem zero_le_formHeight2_2 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight2 l := by
  have h8 : (Fin.cons 1 l : Fin (n + 1) → K) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  unfold formHeight2
  rw [affineHeight2_eq_log_mulHeight_div_finrank h8]
  exact div_nonneg (Real.log_nonneg (one_le_mulHeight _)) (Nat.cast_nonneg _)

theorem fieldNumber41 : FieldNumberFieldFin12 := by
  intro n R K _ _ L T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := fn44 (finBasisOfFinrankEqFinImp T) with h11
  have h14 : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have h15 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos h14
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h16 : 0 ≤ listHeight2 L := Real.iSup_nonneg fun r => zero_le_formHeight2_2 (L r)
  have hbound : 0 ≤ (4 : ℝ) ^ n * n * (listHeight2 L + n) := by positivity
  unfold affineHeight2FinBasisDef
  rw [← h11]
  by_cases hω : ω = 0
  · rw [hω]
    have h17 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    refine (affineHeight2_le_log le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [h17]; exact zero_le_one
    · rw [Real.log_one]; exact hbound
  obtain ⟨A, i₀, j₀, c, h6, x2, hc0, hc⟩ := eq_single_one_and hω hR
  choose J tendstoAtTop using x2
  let b : Fin N → K := Pi.single i₀ 1
  let v : Fin N → K := A.cramer b
  have h10 : v ≠ 0 := by
    intro h
    apply hω
    have h' : c • ω = 0 := hc.trans h
    exact (smul_eq_zero.mp h').resolve_left hc0
  rw [← affineHeight2_smul_eq_affineHeight2 hω hc0, hc]
  let ℓ : Fin N → Fin k → Fin n → K := fun i a => if h : i = i₀ then 0 else L (J i h a)
  let y : Fin N × Fin k → Fin (n + 1) → K := fun p => Fin.cons 1 (ℓ p.1 p.2)
  have hy0 : ∀ p, y p ≠ 0 := fun p => Function.ne_iff.mpr ⟨0, by simp [y]⟩
  let X : (Fin N × Fin k → Fin (n + 1)) → K := fun I => ∏ p, y p (I p)
  have h18 : X ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 0, by simp [X, y]⟩
  have h19 : ∀ w : AbsoluteValue K ℝ, ⨆ I, w (X I) = ∏ p, ⨆ t, w (y p t) := fun w => by
    simp_rw [X, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w
  have h20 : mulHeight X = ∏ p, mulHeight (y p) := mulHeight_fun_prod_eq hy0
  have hloc : ∀ (w : AbsoluteValue K ℝ) (r3 r4 : ℝ), 1 ≤ r3 → 0 ≤ r4 →
      (∀ (J : Fin k → Fin R) (I : Fin N), w (eqGtDefFinImp L J I) ≤
        r3 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t)) →
      (∀ (P : Matrix (Fin N) (Fin N) K) (β : Fin N → ℝ), (∀ i, 0 ≤ β i) →
        (∀ i j, w (P i j) ≤ β i) → w P.det ≤ r4 * ∏ i, β i) →
      ⨆ j, w (v j) ≤ r4 * r3 ^ N * ⨆ I, w (X I) := by
    intro w r3 r4 x3 x4 hfw h9
    have h22 : ∀ p, 1 ≤ ⨆ t, w (y p t) := fun p => Finite.le_ciSup_of_le 0 (by simp [y])
    let β : Fin N → ℝ := fun i => r3 * ∏ a, ⨆ t, w (y (i, a) t)
    have h24 : ∀ i, 1 ≤ β i := fun i => one_le_mul_of_one_le_of_one_le x3
      ((Finset.prod_const_one).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => h22 (i, a)))
    have h25 : ∀ (i : Fin N) (x : K), (x = 0 ∨ x = 1) → w x ≤ β i := by
      rintro i x (rfl | rfl)
      · rw [map_zero]; exact zero_le_one.trans (h24 i)
      · rw [map_one]; exact h24 i
    have hrows : ∀ j i j', w (A.updateCol j b i j') ≤ β i := by
      intro j i j'
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply h25
        by_cases hi : i = i₀
        · right; simp [b, hi]
        · left; simp [b, hi]
      · by_cases hi : i = i₀
        · apply h25
          rw [hi, h6]
          by_cases hj : j' = j₀
          · right; simp [hj]
          · left; simp [hj]
        · have hy : ∀ a, y (i, a) = Fin.cons 1 (L (J i hi a)) := fun a => by simp [y, ℓ, hi]
          calc w (A i j') = w (eqGtDefFinImp L (J i hi) j') := by rw [tendstoAtTop i hi]
            _ ≤ r3 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J i hi a)) : Fin (n + 1) → K) t) := hfw _ _
            _ = β i := by
              show _ = r3 * ∏ a, ⨆ t, w (y (i, a) t)
              congr 1
              refine Finset.prod_congr rfl fun a _ => ?_
              rw [hy a]
    have x5 : ∏ i, β i = r3 ^ N * ⨆ I, w (X I) := by
      rw [h19, Fintype.prod_prod_type]
      show ∏ i, (r3 * ∏ a, ⨆ t, w (y (i, a) t)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h26 : 0 ≤ r4 * r3 ^ N * ⨆ I, w (X I) :=
      mul_nonneg (mul_nonneg x4 (pow_nonneg (zero_le_one.trans x3) _))
        (Real.iSup_nonneg_of_nonnegHomClass w _)
    refine Real.iSup_le (fun j => ?_) h26
    show w (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply, mul_assoc, ← x5]
    exact h9 _ β (fun i => zero_le_one.trans (h24 i)) (hrows j)
  have hk! : (1 :
      ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hN! : (1 :
      ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc1 : (1 : ℝ) ≤ (N.factorial : ℝ) * (k.factorial : ℝ) ^ N :=
    one_le_mul_of_one_le_of_one_le hN! (one_le_pow₀ hk!)
  have hH : mulHeight v ≤ ((N.factorial : ℝ) * (k.factorial : ℝ) ^
      N) ^ totalWeight K * mulHeight X := by
    refine mulHeight_le_mulHeight h18 hc1 (fun w _ => ?_) (fun w hw => ?_)
    · refine hloc w k.factorial N.factorial hk! (Nat.cast_nonneg _)
        (fun J I => eqGt_le_mul_prod L J I w _ (Or.inl rfl)) fun P β hβ hP => ?_
      have h := fieldAbsolute2 K w N P β (fun _ => 1) (fun _ => 1) 1 zero_le_one hβ
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i j => by simpa using hP i j)
      simpa using h
    · have h27 := isNonarchimedean w hw
      have h := hloc w 1 1 le_rfl zero_le_one
        (fun J I => eqGt_le_mul_prod L J I w _ (Or.inr ⟨rfl, h27⟩))
        fun P β _ hP => by rw [one_mul]; exact fieldAbsolute7 K w h27 N P β hP
      simpa using h
  have hd' : (totalWeight K : ℝ) = Module.finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have h28 : Real.log (mulHeight v) ≤ Module.finrank ℚ K *
      Real.log ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) + ∑ p, Real.log (mulHeight (y p)) := by
    calc Real.log (mulHeight v)
        ≤ Real.log (((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X) :=
          Real.log_le_log (mulHeight_pos _) hH
      _ = _ := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hc1) _).ne' (mulHeight_ne_zero _),
            Real.log_pow, h20, Real.log_prod fun p _ => mulHeight_ne_zero _, hd']
  have h29 : ∀ p, Real.log (mulHeight (y p)) = Module.finrank ℚ K * formHeight2 (ℓ p.1 p.2) := by
    intro p
    have h := affineHeight2_eq_log_mulHeight_div_finrank (hy0 p)
    have h2 : formHeight2 (ℓ p.1 p.2) = affineHeight2 (y p) := rfl
    rw [h2, h]
    field_simp
  have hF : ∀ p : Fin N × Fin k, formHeight2 (ℓ p.1 p.2) ≤ listHeight2 L := by
    rintro ⟨i, a⟩
    by_cases hi : i = i₀
    · have h8 : (Fin.cons (1 : K) (0 : Fin n → K) : Fin (n + 1) → K) ≠ 0 :=
        Function.ne_iff.mpr ⟨0, by simp⟩
      have h0 : formHeight2 (ℓ i a) = 0 := by
        simp only [ℓ, dif_pos hi]
        unfold formHeight2
        rw [affineHeight2_eq_log_mulHeight_div_finrank h8, mulHeight_cons_one_zero, Real.log_one, zero_div]
      rw [h0]
      exact h16
    · simp only [ℓ, dif_neg hi]
      exact Finite.le_ciSup_of_le (J i hi a) le_rfl
  have hsum : ∑ p : Fin N × Fin k, formHeight2 (ℓ p.1 p.2) ≤ (N * k : ℝ) * listHeight2 L := by
    calc ∑ p : Fin N × Fin k, formHeight2 (ℓ p.1 p.2) ≤ ∑ _p : Fin N × Fin k, listHeight2 L :=
          Finset.sum_le_sum fun p _ => hF p
      _ = (N * k : ℝ) * listHeight2 L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  simp only [h29] at h28
  rw [← Finset.mul_sum, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h28
  have hfin := log_factorial_mul_factorial h15 h14 hN1 hN2 h16
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hfin
  rw [affineHeight2_eq_log_mulHeight_div_finrank h10, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hsum hd.le
  have h2 := mul_le_mul_of_nonneg_left hfin hd.le
  nlinarith [h1, h2, h28]

end ExplicitBounds2.SubspaceTheorem2
