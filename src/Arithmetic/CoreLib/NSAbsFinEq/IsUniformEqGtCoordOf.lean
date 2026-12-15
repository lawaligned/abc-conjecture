module

public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace CoreLib.NSAbsFinEq.NSAux24
open ModP (coordIdx coordOf)

theorem isUniform_eq_gt_coordOf {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : IsUniform fun ω p => coordOf (q p) (idx p) ω := by
  have h₁ : ∀ p, IsUniform (coordOf (q p) (idx p)) := fun p =>
    (ModP.isUniform_eq_gt_iff.1 (ModP.isUniform_eq_gt_coordOf2 (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine ModP.isUniform_eq_gt_iff.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => coordIdx (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : CoordIdx) (ω : Omega) => ω n) eqGt12 :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [prOf, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg eqGt12 ?_) h)
  ext ω
  simp [coordOf]

theorem map_eq_gt_eq_gt_uniformOn {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : Omega → ∀ α, ZMod (q α)} (h : IsUniform E) :
    eqGt12.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => uniformOnIcoZero (q α) := by
  have := fun α => isProbabilityMeasure_uniformOn2 (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable2 l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, uniformOn_real_eq_mem (Set.finite_Ico _ _), hc]
  by_cases h6 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (h6 α).1 (h6 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [h6]
  · obtain ⟨α, hα⟩ := not_forall.1 h6
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (fn170 : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem of_exists_omega (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : Omega → σ → ℤ, Loc F ∧ (eqGt12.map F = Measure.pi fun α => uniformOnIcoZero (∏ b with c b = fn170 α, Q b : ℕ)) ∧
      ∀ b α, fn170 α = c b → ∀ ω ω' : Omega, ω (coordIdx (Q b) (idx (b, α))) = ω' (coordIdx (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = fn170 α, Q b = ∏ b : {b // c b = fn170 α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = fn170 α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let x2 := fun α => ZMod.prodEquivPi (fun b : {b // c b = fn170 α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let h6 : (Σ α, {b // c b = fn170 α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (isUniform_eq_gt_coordOf (fun p : Σ α, {b // c b = fn170 α} => Q p.2) (fun p => hQ _) h6).comp (ModP.cardDiv
    ((Equiv.piCurry fun α (b : {b // c b = fn170 α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (x2 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), map_eq_gt_eq_gt_uniformOn hE, fun b α hb ω ω' h => ?_⟩
  have h8 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = x2 α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = fn170 α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : Omega, ((((x2 α).symm fun b => coordOf (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coordOf (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((x2 α).apply_symm_apply fun b => coordOf (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (h8 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordOf, h]

theorem aux178 {Z : σ → Omega → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : RenamingGroup, ∀ b α, fn170 α = c b → ∀ h : RenamingGroup,
      (∀ ω, (g⁻¹ * h * g : RenamingGroup).1 ω (coordIdx (Q b) (idx (b, α))) = ω (coordIdx (Q b) (idx (b, α)))) →
      eqGt12.real {ω | ¬ Z α ω ≡ permute h (Z α) ω [ZMOD Q b]} ≤
        2 * iSupSetAbs (eqGt12.map fun ω α => Z α ω % (∏ b with c b = fn170 α, Q b : ℕ))
          (Measure.pi fun α => uniformOnIcoZero (∏ b with c b = fn170 α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := of_exists_omega fn170 c hQ hc idx
  have h6 : Loc fun ω α => Z α ω % (∏ b with c b = fn170 α, Q b : ℕ) :=
    (ModP.Loc.piProd l).comp fun x α => x α % (∏ b with c b = fn170 α, Q b : ℕ)
  obtain ⟨g, hg⟩ := real_abs_permute_ne lF h6
  rw [hF, iSup_eq_iSup6] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set fn136 : Omega → Prop := fun ω => permute g F ω ≠ fun α => Z α ω % (∏ b with c b = fn170 α, Q b : ℕ) with x2
  have l2 : Loc fn136 := ((lF.permute g).paired h6).comp fun v => v.1 ≠ v.2
  have h8 : ∀ ω, ¬ fn136 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ permute h (Z α) ω [ZMOD Q b]} ⊆ {ω | fn136 ω} ∪ {ω | permute h fn136 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((h8 ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (h8 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have h9 : eqGt12.real {ω | permute h fn136 ω} = eqGt12.real {ω | fn136 ω} := ModP.prOf_permute_eq_prOf h l2
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [h9, two_mul]
  exact add_le_add hg hg

end CoreLib.NSAbsFinEq.NSAux24
