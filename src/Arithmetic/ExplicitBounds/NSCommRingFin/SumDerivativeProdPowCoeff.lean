import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffTeichmullerCoeffZero
import Arithmetic.ExplicitBounds.NSCommRingFin.ExistsFact
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime2
import Arithmetic.ExplicitBounds.NSCommRingFin.SumMemWtLE
import Arithmetic.ExplicitBounds.NSAddVerschiebungPow.EvalCoeffEqEval

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem pow_coeff_zero_eq_coeff_zero_pow2 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev mapEvalRingHomFin (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev mapConstRingHomFin : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_eq_coeff3 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (mapEvalRingHomFin i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem eq263 {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, mapEvalRingHomFin i a = mapEvalRingHomFin i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_eq_coeff3, coeff_eq_coeff3, h]

private theorem mapEval_mapConst_eq (i : Fin N) (a : WittVector p Ω) :
    mapEvalRingHomFin i (mapConstRingHomFin a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem mapEval_eq_gt_coeff (i : Fin N) (f : Fin N → WittVector p Ω) :
    mapEvalRingHomFin i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem mapEval_map_mapConst_eval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    mapEvalRingHomFin i ((q.map mapConstRingHomFin).eval t) = q.eval (mapEvalRingHomFin i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (mapEvalRingHomFin (p := p) (Ω := Ω) i).comp mapConstRingHomFin = RingHom.id _ :=
    RingHom.ext (mapEval_mapConst_eq i)
  rw [this, Polynomial.map_id]

private theorem sum_fin_add_one_mul_pow {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), mapConstRingHomFin (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_fin_add_one_mul_inv_pow {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem sum_derivativeProd_pow_coeff (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : Alg K fun _ : ζ => n) (y : Ω),
      (∀ i, (derivativeProdSub ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ wtLE p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivativeProdSub ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ wtLEEqGt p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := existsFact N 2 n
  obtain ⟨c₄, hc₄⟩ := existsFact 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx eqGt5 x2 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      LtCoeffMem p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact ltCoeff_one K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h6 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, fn94⟩ : ∃ v : Fin N → Ω, v = fun i => (derivativeProdSub ε i).coeff 0 := ⟨_, rfl⟩
  have h8 : ∀ i, v i = d i * e i := fun i => by
    simp only [fn94, hd, he, derivativeProdSub, ← hg, WittVector.mul_coeff_zero]
  have h9 : ∀ i, v i ≠ 0 := fun i => by rw [fn94]; exact hw i
  have h10 : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (h8 i ▸ h9 i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (h8 i ▸ h9 i)
  obtain ⟨u₀, h11⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h11]; exact mul_inv_cancel₀ (h9 i)
  have h14 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, LtCoeffMem p K n F ((1 : ℕ) : ℝ) (mapConstRingHomFin (x l))) →
        ∀ m, LtCoeffMem p K n F ((1 : ℕ) : ℝ) ((g.map mapConstRingHomFin).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from h6 ▸ hgm.coeff_natDegree, map_one]
      simpa using (ltCoeff_zero_wittVector K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (h6 ▸ hm), map_zero]; exact ltCoeff_zero K n F _
  have h15 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, LtCoeffMem p K n F ((1 : ℕ) : ℝ) (mapConstRingHomFin (x l))) →
        ∀ m, LtCoeffMem p K n F ((1 : ℕ) : ℝ) (((derivative g).map mapConstRingHomFin).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : LtCoeffMem p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using ltCoeff_zero_wittVector K n F (m + 1)
    simpa using (h14 F hF (m + 1)).mul h1
  have h16 : (g.map (mapConstRingHomFin (N := N))).natDegree ≤ N := natDegree_map_le.trans h6.le
  have h17 : ((derivative g).map (mapConstRingHomFin (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h6]; exact Nat.sub_le N 1))
  have h18 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      LtCoeffMem p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, LtCoeffMem p K n F ((1 : ℕ) : ℝ) (mapConstRingHomFin (x l))) →
        LtCoeffMem p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map mapConstRingHomFin).eval (WittVector.teichmuller p e)) :=
    fun F x3 hF => LtCoeffMem.eval _ (h15 F hF) x3 h17
  have h19 : (((derivative g).map mapConstRingHomFin).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [coeff_eq_coeff3, mapEval_map_mapConst_eval]
      simp only [mapEvalRingHomFin, WittVector.map_teichmuller, hd]
      exact ExplicitBounds2.NSAddVerschiebungPow.eval_coeff_zero_eq_eval_coeff_zero _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map mapConstRingHomFin).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h19, WittVector.teichmuller_coeff_zero]
    funext i; exact (h8 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => mapConstRingHomFin (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have l2 : LtCoeffMem p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have l3 : LtCoeffMem p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have l4 : LtCoeffMem p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have h20 : ∀ l, LtCoeffMem p K n F₁ ((1 : ℕ) : ℝ) (mapConstRingHomFin (x l)) := fun l => gen F₁ (some l)
  have h22 : ∀ l, LtCoeffMem p K n F₂ ((1 : ℕ) : ℝ) (mapConstRingHomFin (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : LtCoeffMem p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((h18 F₁ l2 h20).mul l2).ltCoeff_teichmuller_coeff_zero
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set x4 := ((derivative g).map mapConstRingHomFin).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with h24
  have hI : LtCoeffMem p K n F₂ ((N + 2 : ℕ) : ℝ) x4 :=
    ((h18 F₂ l4 h22).mul l3).mono (Nat.cast_le.2 (by omega))
  have hI0 : x4.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h24, WittVector.mul_coeff_zero, h19, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h11]
    rw [h8 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (h10 i), one_mul]
  set x5 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h25
  have hε0 : x5.coeff 0 = e := by rw [h25, WittVector.coeff_mk, he]
  have h26 : (((derivative g).map mapConstRingHomFin).eval x5).coeff 0 = d := funext fun i => by
    rw [coeff_eq_coeff3, mapEval_map_mapConst_eval, h25, mapEval_eq_gt_coeff, hd]
  have l5 : LtCoeffMem p K n F₂ c₂ x5 := by
    refine hc₂ p K _ _ F₂ (g.map mapConstRingHomFin) x5 (e * u₀) h16
      (fun m => (h14 F₂ h22 m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq263 fun i => ?_
      rw [mapEval_map_mapConst_eval, h25, mapEval_eq_gt_coeff, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h26]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h11]
      rw [h8 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (h10 i)]
    · rw [hε0]; exact l4.mono (by norm_num)
    · rw [map_mul]; exact (l4.mul l3).mono (by norm_num)
  set x6 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with h27
  have h28 : ∀ w, (∑ j : Fin (M + 1), mapConstRingHomFin (x (a w j)) * x4 ^ (j : ℕ)).coeff 0 =
      (x6 w).coeff 0 := fun w => by
    funext i
    rw [sum_fin_add_one_mul_pow, hI0]
    simp only [h27, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (eqGt5 i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact sum_fin_add_one_mul_inv_pow _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, LtCoeffMem p K n F₂ c₄ (x6 w) := fun w => by
    have hA : LtCoeffMem p K n F₂ (M * c₂ : ℕ) (x5 ^ M) := l5.pow M
    have hB : LtCoeffMem p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), mapConstRingHomFin (x (a w j)) * x5 ^ (M - j))) :=
      LtCoeffMem.sub6 <| ltCoeff_sum_mem2 _ _ fun j _ => ((h22 _).mul (l5.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : LtCoeffMem p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), mapConstRingHomFin (x (a w j)) * x4 ^ (j : ℕ)) :=
      ltCoeff_sum_mem2 _ _ fun j _ => ((h22 _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (x5 ^ M) * X + C (-(∑ j : Fin (M + 1), mapConstRingHomFin (x (a w j)) * x5 ^ (M - j))))
      (x6 w) ((x4 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine LtCoeffMem.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact ltCoeff_zero K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact ltCoeff_zero K n F₂ _
    · refine eq263 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h25, h27, mapEval_eq_gt_coeff,
        mapEval_mapConst_eq]
      rw [eqGt5 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [pow_coeff_zero_eq_coeff_zero_pow2, pow_coeff_zero_eq_coeff_zero_pow2, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h28 w]
      exact hΨ.ltCoeff_teichmuller_coeff_zero.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).ltCoeff_teichmuller_coeff_zero.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have h29 : ev K (fun _ : ζ => n) x6 R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ x6 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ wtLEEqGt p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := wtLE_le_wtLE_mul hZc k (Submodule.mem_map_of_mem x2)
    rw [AlgHom.toLinearMap_apply, h29] at h
    exact monotone_wtLE p K n F₂ (by push_cast; linarith) h
  have x7 := factPrime36 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have h30 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, derivativeProdSub ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, fn94]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert sum_mem_wtLE2 x e hn h30 x7 using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end ExplicitBounds2.NSCommRingFin
