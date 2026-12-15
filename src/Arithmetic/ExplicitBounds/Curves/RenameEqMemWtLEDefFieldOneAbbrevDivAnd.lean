import Arithmetic.ExplicitBounds.Curves.IsLtDefRenameEq

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial CoreLib.JetTheory.Jet

theorem weight_mapDomain_eq_eq {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem rename_zero_fin_isWeightedHomogeneous_oneDef {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (oneDefEqZero a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : oneDefEqZero a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_mapDomain_eq_eq, ← hq hu, hw]

theorem isWeightedHomogeneous_oneDef_mul {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : MonicNatDegree_eqNatDegree a N G) : (fn53 G).IsWeightedHomogeneous (oneDefEqZero a)
      (a * N) := by
  rw [fn53, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (rename_zero_fin_isWeightedHomogeneous_oneDef a _ (hG.leCoeffIsHomogeneous i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (oneDefEqZero a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem map_eq_map4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (fn53 G) = fn53 (G.map (MvPolynomial.map f)) := by
  rw [fn53, fn53, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem rename_zeroOne_eq_eval₂RenameZero {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename zeroOneDef (fn53 G) = eval₂RenameZero G := by
  change (MvPolynomial.rename zeroOneDef).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : zeroOneDef ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [zeroOneDef]

section Sec114
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem map_renameEq_toRingHom_comp :
    (WittVector.map (renameEqGt K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* mvPolynomialFinDefEqGtCommRing K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* Alg K defFieldFact) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, renameEqGt]

private theorem truncate_eval_eq_truncate {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem map_renameEq_toRingHom_eqGt (j : Fin 3) :
    WittVector.map (renameEqGt K).toRingHom (eqGtEqZeroEq p K j) = genPt p defFieldFact K
      (zeroOneDef j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [eqGtEqZeroEq, genPt, renameEqGt, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [eqGtEqZeroEq, genPt, renameEqGt, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [eqGtEqZeroEq, genPt]

theorem renameEq_eval₂MapEqGt_eq_eval₂MapGenPt (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    renameEqGt K (eval₂MapEqGt p K G i) = (eval₂MapGenPt p K G m0 0).coeff i := by
  have hu : WittVector.map (renameEqGt K).toRingHom ∘ eqGtEqZeroEq p K =
      genPt p defFieldFact K ∘ zeroOneDef :=
    funext map_renameEq_toRingHom_eqGt
  have h : renameEqGt K (eval₂MapEqGt p K G i) = (WittVector.map (renameEqGt K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K)
        (fn53 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, map_renameEq_toRingHom_comp, hu, eval₂MapGenPt,
    ← MvPolynomial.eval₂_rename, rename_zeroOne_eq_eval₂RenameZero]
  rfl

theorem eval₂MapGenPt_one_coeff_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (eval₂MapGenPt p K G m0 1).coeff 0 = MvPolynomial.C (field10 m0) -
      (MvPolynomial.X (isLtDefRenameEq 3 0) * MvPolynomial.X (isLtDefRenameEq 0 0) + MvPolynomial.X
        (isLtDefRenameEq 4 0) * MvPolynomial.X (isLtDefRenameEq 2 0)) := by
  have hc : ∀ x : WittVector p (Alg K defFieldFact), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : eval₂RenameZeroSubMul G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [eval₂MapGenPt, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem defField_renameEq_eq_eval (ζ : Fin 5 → WittVector p K) (P : mvPolynomialFinDefEqGtCommRing K) :
    ev K defFieldFact ζ (renameEqGt K P) = MvPolynomial.eval (oneCoeffDef ζ) P := by
  rw [ev, renameEqGt, MvPolynomial.aeval_rename]
  rfl

theorem eval_oneCoeff_eval₂MapEqGt_eq (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (eval₂RenameZeroSubMul G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (oneCoeffDef ζ) (eval₂MapEqGt p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (oneCoeffDef ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* mvPolynomialFinDefEqGtCommRing K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (oneCoeffDef ζ) (eval₂MapEqGt p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (oneCoeffDef ζ)) (eqGtEqZeroEq p K j))
      (fn53 G)).coeff i := by
    rw [eval₂MapEqGt, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ zeroOneDef) (fn53 G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_zeroOne_eq_eval₂RenameZero]
    exact hζ
  have x2 := truncate_eval_eq_truncate 2 (fn53 G)
    (fun j => WittVector.map (MvPolynomial.eval (oneCoeffDef ζ)) (eqGtEqZeroEq p K j))
    (ζ ∘ zeroOneDef) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [eqGtEqZeroEq, oneCoeffDef]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, x2, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end Sec114

private theorem oneAbbrev_zeroOne_one_mul (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    oneAbbrevFin a (zeroOneDef v.1) * varWt p (isLtDefRenameEq (zeroOneDef v.1) v.2) =
      (eqZeroOneMulOne a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [oneAbbrevFin, oneDefEqZero, eqZeroOneMulOne, zeroOneDef, isLtDefRenameEq, varWt] <;>
    field_simp

private theorem one_fin_imp_zeroOne (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (zeroOneDef v.1) * varWt p (isLtDefRenameEq (zeroOneDef v.1) v.2) ≤
      (eqZeroOneMulOne a p v : ℝ) / p := by
  rw [← oneAbbrev_zeroOne_one_mul a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold varWt; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [oneAbbrevFin, zeroOneDef, ha']

theorem renameEq_mem_wtLE_defField {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (zeroOneDef v.1) * CoreLib.JetTheory.Jet.varWt p (isLtDefRenameEq
        (zeroOneDef v.1) v.2) ≤ (eqZeroOneMulOne a p v : ℝ) / p)
    {e : ℕ} {P : mvPolynomialFinDefEqGtCommRing K} (hP : P.IsWeightedHomogeneous (eqZeroOneMulOne a p) e) :
    renameEqGt K P ∈ wtLE p defFieldFact K ω ((e : ℝ) / p) := by
  rw [wtLE, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, wdeg, weight_mapDomain_eq_eq, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem renameEq_mem_wtLE_defField_oneAbbrev_div_and {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : mvPolynomialFinDefEqGtCommRing K} (hP : P.IsWeightedHomogeneous (eqZeroOneMulOne a p) e) :
    renameEqGt K P ∈ wtLE p defFieldFact K (oneAbbrevFin a) ((e : ℝ) / p) ∧
      renameEqGt K P ∈ wtLE p defFieldFact K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨renameEq_mem_wtLE_defField _ (fun v => (oneAbbrev_zeroOne_one_mul a p hp v).le) hP,
    renameEq_mem_wtLE_defField _ (one_fin_imp_zeroOne a p hp ha) hP⟩

theorem inclOf_defField_zero_eq {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    inclOf p defFieldFact K (MvPolynomial.X 0) = renameEqGt K (MvPolynomial.X (0, 0)) ^ p := by
  rw [inclOf, MvPolynomial.aeval_X, renameEqGt, MvPolynomial.rename_X]
  simp [genPt]
  rfl

end ExplicitBounds2.Curves

