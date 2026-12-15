import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.Zero.MapTheoremMonic

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
  NS393.Zero4.NSAlgFinEq
open CoreLib.ModP (Fbar)

section NSAlgFinEq
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit)
  (c : γ → WittVector p (Fbar p)) (n : ℕ) (hn : 0 < n)

private theorem fact_irreducible_factorsTo_fbar (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜
    c)).length) :
    Fact (Irreducible (NSAlgFinEq.factorsToMapTheorem (Fbar p) s n (NSAlgFinEq.mapTheoremMonic 𝓜 c) hn i)) :=
  ⟨NSAlgFinEq.irreducible_factorsTo2 (Fbar p) s n (NSAlgFinEq.mapTheorem_monic 𝓜 c) hn i⟩

private abbrev AdjoinRootFactorsToFbar (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜
    c)).length) : Type :=
  AdjoinRoot (NSAlgFinEq.factorsToMapTheorem (Fbar p) s n (NSAlgFinEq.mapTheoremMonic 𝓜 c) hn i)

private def ofIdFbarRestrictScalars (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜 c)).length) :
    NSAlgFinEq.AlgFinEqGtAbbrev (Fbar p) s n →ₐ[Fbar p] AdjoinRootFactorsToFbar 𝓜 c n hn i :=
  ((Algebra.ofId (NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s n) (AdjoinRootFactorsToFbar 𝓜 c n hn i)).restrictScalars (Fbar
      p)).comp
    (IsScalarTower.toAlgHom (Fbar p) (NSAlgFinEq.AlgFinEqGtAbbrev (Fbar p) s n) (NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s
        n))

private def eqGtLtZeroTheorem (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜 c)).length)
    :
    WittPt p (Fin s) (AdjoinRootFactorsToFbar 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then ofIdFbarRestrictScalars 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem fbar_fin_eq_gt_eqGt_eq_ofId (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜
    c)).length) :
    ev (Fbar p) (fun _ : Fin s => n) (eqGtLtZeroTheorem 𝓜 c n hn i) = ofIdFbarRestrictScalars 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, eqGtLtZeroTheorem, w.2]
    rfl

private theorem injective_ofId (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜
    c)).length) :
    Function.Injective (ofIdFbarRestrictScalars 𝓜 c n hn i) := by
  have := fact_irreducible_factorsTo_fbar 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (NSAlgFinEq.AlgFinEqGtAbbrev (Fbar p) s n) (NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s
      n)
  exact (algebraMap (NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s n) (AdjoinRootFactorsToFbar 𝓜 c n hn i)).injective h

private theorem aevalEq_eqGt_eq_ofId (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜
    c)).length) :
    NSAlgFinEq.aevalEqGtCoeffZero (eqGtLtZeroTheorem 𝓜 c n hn i) = (ofIdFbarRestrictScalars 𝓜 c n hn i).comp
        (NSAlgFinEq.fn146 (Fbar p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [NSAlgFinEq.aevalEqGtCoeffZero, eqGtLtZeroTheorem, hn, NSAlgFinEq.fn146,
        NSAlgFinEq.zeroDefZero]

private theorem factorsTo_mapTheorem_map_aevalEq (i : Fin (NSAlgFinEq.factorsToListDef (NSAlgFinEq.mapTheoremMonic 𝓜
    c)).length) :
    ((NSAlgFinEq.factorsToGetMul (NSAlgFinEq.mapTheoremMonic 𝓜 c) i).map
      (NSAlgFinEq.aevalEqGtCoeffZero (eqGtLtZeroTheorem 𝓜 c n hn i) :
        MvPolynomial (Fin s) (Fbar p) →+* AdjoinRootFactorsToFbar 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (NSAlgFinEq.aevalEqGtCoeffZero (eqGtLtZeroTheorem 𝓜 c n hn i) :
      MvPolynomial (Fin s) (Fbar p) →+* AdjoinRootFactorsToFbar 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (NSAlgFinEq.algebraMapCompToRingHom (Fbar p) s n hn) := by
    rw [aevalEq_eqGt_eq_ofId]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end NSAlgFinEq

theorem imp10 : Imp9 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : NSAlgFinEq.eq46 𝓜 c = 0
  · refine ⟨0, fun _ => Fbar p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' field60 v' h _ => ?_⟩
    exfalso
    have h0 : (field3 (NSAlgFinEq.mapAlgebraMapFbarTheoremCommRing c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [NSAlgFinEq.field_coeff_zero_eq]
      change NSAlgFinEq.aevalEqGtCoeffZero T' (NSAlgFinEq.eq46 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := NSAlgFinEq.mapTheoremMonic 𝓜 c with h6
  have hq : q.Monic := NSAlgFinEq.mapTheorem_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (NSAlgFinEq.factorsToMapTheorem (Fbar p) s n q hn i)) :=
      fact_irreducible_factorsTo_fbar 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (AdjoinRootFactorsToFbar 𝓜 c n hn i))
      (v : WittPt p Φ (AdjoinRootFactorsToFbar 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        Struct2 𝓜 p c (eqGtLtZeroTheorem 𝓜 c n hn i) Θ v := fun i =>
    NSAlgFinEq.coeff_zero_eq_and 𝓜 hM hc _ _
      (by
        rw [aevalEq_eqGt_eq_ofId, AlgHom.comp_apply]
        intro h0
        have h1 : NSAlgFinEq.fn146 (Fbar p) s n hn (NSAlgFinEq.eq46 𝓜 c) = 0 :=
          injective_ofId 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (NSAlgFinEq.injective8 (Fbar p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (NSAlgFinEq.mapTheoremMonic 𝓜 c).map (NSAlgFinEq.aevalEqGtCoeffZero (eqGtLtZeroTheorem 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (Fbar p) →+* AdjoinRootFactorsToFbar 𝓜 c n hn i) =
              (NSAlgFinEq.factorsToGetMul q i * NSAlgFinEq.prodMemErase q i).map (NSAlgFinEq.aevalEqGtCoeffZero
                  (eqGtLtZeroTheorem 𝓜 c n hn i) :
                MvPolynomial (Fin s) (Fbar p) →+* AdjoinRootFactorsToFbar 𝓜 c n hn i)
                    by rw [NSAlgFinEq.factorsTo_mul_prodMem_eq hq i],
          Polynomial.map_mul, Polynomial.eval_mul, factorsTo_mapTheorem_map_aevalEq, zero_mul])
  choose Θ v h8 x2 using hex
  let G : Option (Fin s) → MvPolynomial Φ (Fbar p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have h9 : ∀ i, MemAevalEq I (NSAlgFinEq.mapAlgebraMapFbarTheoremCommRing c (AdjoinRootFactorsToFbar 𝓜 c n hn i)) :=
      fun i =>
    NSAlgFinEq.memAeval_comp (WittVector.map (algebraMap (Fbar p) (AdjoinRootFactorsToFbar 𝓜 c n hn i))) hc
  have h10 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (Fbar p) (Fin s)).symm (NSAlgFinEq.prodMemErase q i))) =
        ((NSAlgFinEq.prodMemErase q i).map (NSAlgFinEq.aevalEqGtCoeffZero (eqGtLtZeroTheorem 𝓜 c n hn j) :
          MvPolynomial (Fin s) (Fbar p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (h9 j) (x2 j).1 (x2 j).2.1 (x2 j).2.2
    have x3 := (hCe _ _ _ _ _ (h9 j) (x2 j).1 (x2 j).2.1 (x2 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (eqGtLtZeroTheorem 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff x3
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, NSAlgFinEq.aeval_optionEquivLeft_symm_eq]
    rfl
  refine ⟨(NSAlgFinEq.factorsToListDef q).length, AdjoinRootFactorsToFbar 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, eqGtLtZeroTheorem 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (Fbar p) (Fin s)).symm (NSAlgFinEq.prodMemErase q i)),
    fun i => ⟨x2 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [fbar_fin_eq_gt_eqGt_eq_ofId]; exact injective_ofId 𝓜 c n hn i
  · refine (NSAlgFinEq.aeval_totalDegree_le_totalDegree2 G hG _).trans ?_
    have hsym := NSAlgFinEq.optionEquivLeft_fin_symm_totalDegree q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h6, NSAlgFinEq.mapTheoremMonic, Polynomial.coeff_map]
        exact (NSAlgFinEq.field_eq_gt_imp _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (Fbar p) (Fin s)).symm (NSAlgFinEq.factorsToGetMul q i) ≠ 0 := fun h =>
      (NSAlgFinEq.factorsTo_monic hq i).ne_zero
        ((optionEquivLeft (Fbar p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (Fbar p) (Fin s)).symm (NSAlgFinEq.prodMemErase q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => NSAlgFinEq.factorsTo_monic hq k).ne_zero
        ((optionEquivLeft (Fbar p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← NSAlgFinEq.factorsTo_mul_prodMem_eq hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [h10]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (h9 i) (x2 i).1 (x2 i).2.1 (x2 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, NSAlgFinEq.field_mapAlgebra_coeff_zero, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← NSAlgFinEq.factorsTo_mul_prodMem_eq hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h8 i, factorsTo_mapTheorem_map_aevalEq] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [NSAlgFinEq.prodMemErase, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h8 j]
      exact factorsTo_mapTheorem_map_aevalEq 𝓜 c n hn j
  · intro Ω' _ _ T' field60 v' h hinj
    have m2 : MemAevalEq I (NSAlgFinEq.mapAlgebraMapFbarTheoremCommRing c Ω') :=
      NSAlgFinEq.memAeval_comp (WittVector.map (algebraMap (Fbar p) Ω')) hc
    obtain ⟨x4, v'', h'', x5, hv''⟩ := NSAlgFinEq.aux448 𝓜 hM hc hn h
    let μ : NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s n →ₐ[Fbar p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (NSAlgFinEq.AlgFinEqGtAbbrev (Fbar p) s n) (NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s
        n) x) =
        ev (Fbar p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (Fbar p)
        (fun _ : Fin s => n) T').comp (NSAlgFinEq.fn146 (Fbar p) s n hn) =
            NSAlgFinEq.aevalEqGtCoeffZero T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, NSAlgFinEq.fn146, rename_X, NSAlgFinEq.aevalEqGtCoeffZero, aeval_X, ev]
        exact aeval_X _ _
    have x6 : (q.map (NSAlgFinEq.aevalEqGtCoeffZero T' : MvPolynomial (Fin s) (Fbar p) →+* Ω')).eval
        (field60.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (NSAlgFinEq.field_mapAlgebra_coeff_zero c T' field60 𝓜.W).symm
    rw [← NSAlgFinEq.prod_factorsTo_eq hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at x6
    obtain ⟨i, -, hi⟩ := x6
    have hcomp : (μ : NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s n →+* Ω').comp (NSAlgFinEq.algebraMapCompToRingHom (Fbar p)
        s n hn) =
        (NSAlgFinEq.aevalEqGtCoeffZero T' : MvPolynomial (Fin s) (Fbar p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have e3 : Polynomial.eval₂ (μ : NSAlgFinEq.FractionRingDefZeroDef (Fbar p) s n →+* Ω') (field60.coeff 0)
        (NSAlgFinEq.factorsToMapTheorem (Fbar p) s n q hn i) = 0 := by
      rw [NSAlgFinEq.factorsToMapTheorem, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (NSAlgFinEq.factorsToMapTheorem (Fbar p) s n q hn i) μ (field60.coeff 0) e3
    have h11 : ∀ x, χ (ofIdFbarRestrictScalars 𝓜 c n hn i x) = ev (Fbar p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of e3
    have h14 : χ (AdjoinRoot.root _) = field60.coeff 0 := AdjoinRoot.lift_root e3
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : AdjoinRootFactorsToFbar 𝓜 c n hn i →+* Ω') ∘
        NSAlgFinEq.mapAlgebraMapFbarTheoremCommRing c (AdjoinRootFactorsToFbar 𝓜 c n hn i) = NSAlgFinEq.mapAlgebraMapFbarTheoremCommRing c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : AdjoinRootFactorsToFbar 𝓜 c n hn i →+* Ω') ∘ eqGtLtZeroTheorem 𝓜 c n hn i =
        NSAlgFinEq.eqGtLtCoeffZero n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, eqGtLtZeroTheorem, NSAlgFinEq.eqGtLtCoeffZero]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h11, ev]
        exact aeval_X _ _
      · simp [hk]
    have h15 := NSAlgFinEq.isUnit_comp 𝓜 (WittVector.map (χ : AdjoinRootFactorsToFbar 𝓜 c n hn i →+* Ω'))
        (x2 i)
    rw [hP, hT] at h15
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (Fbar p) Ω').injective p
    have h16 : WittVector.map (χ : AdjoinRootFactorsToFbar 𝓜 c n hn i →+* Ω') (Θ i) = x4 := by
      refine NSAlgFinEq.eq102 (𝓜.W.map (field3 (NSAlgFinEq.mapAlgebraMapFbarTheoremCommRing c Ω')
          (NSAlgFinEq.eqGtLtCoeffZero n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h15.2.1
      · rw [WittVector.map_coeff, h8 i, x5]
        exact h14.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ m2 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h17 : WittVector.map (χ : AdjoinRootFactorsToFbar 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← h16]
      exact h15.2.2 f
    rw [← hv'' f j hj, ← h17, WittVector.map_coeff]
    rfl

end ExplicitBounds2.NS393.Zero4
