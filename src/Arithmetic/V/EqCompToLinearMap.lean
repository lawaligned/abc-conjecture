module
public import Arithmetic.V.Genus2ExistsGenus

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

variable (k F) in
def carrierEqAbsExistsMem : Submodule F (fn3 k F → F) where
  carrier := {α | ∃ D, α ∈ firstCoords D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - varWt k f, fun P => by
        simpa [P.one_eq10 h, varWt_eq, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [Struct69 k F] in
theorem smul_mem_firstCoords_add {D E : impVariableDef k F} {f : F} {α} (hf : f ∈ eqGtEq4 D) (h : α ∈ firstCoords E) : f • α ∈ firstCoords (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [Struct69 k F] in
theorem firstCoords_le_firstCoords2 {D E : impVariableDef k F} (h : D ≤ E) : firstCoords D ≤ firstCoords E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem eq_gt_mem_carrierEq (f : F) : (fun _ => f) ∈ carrierEqAbsExistsMem k F := by
  simpa [Pi.smul_def] using (carrierEqAbsExistsMem k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def firstCoordsRangeEq (D : impVariableDef k F) : Submodule k (carrierEqAbsExistsMem k F) :=
  (firstCoords D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((carrierEqAbsExistsMem k F).subtype.restrictScalars k)

theorem mem_firstCoords_iff_exists {D : impVariableDef k F} {α : carrierEqAbsExistsMem k F} : α ∈ firstCoordsRangeEq D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ firstCoords D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem firstCoords_add_pointOf_eq (D : impVariableDef k F) (P : fn3 k F) : ∃ e, firstCoordsRangeEq (D + pointOf P) = firstCoordsRangeEq D ⊔ k ∙ e ∧
    finrankVariableDef (D + pointOf P) = finrankVariableDef D + (if e ∈ firstCoordsRangeEq D then 1 else 0) := by
  classical
  have fn94 : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.one_eq_exp_sub_one_and_eq.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ firstCoords (D + pointOf P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, fn94]
      simp
    · simp [c]
  have sp : ∀ α ∈ firstCoords (D + pointOf P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : fn3 k F → F) ∈ firstCoords D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.one_eq_exp_sub_one_and_eq.2.2
        have := Q.one_sub_algebraMap_lt_one (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, fn94, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, fn94, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + pointOf P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (firstCoords_le_firstCoords2 le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_firstCoords_iff_exists.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := mem_firstCoords_iff_exists.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (mem_firstCoords_iff_exists.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := finrankVariable_sub_pointOf_le_finrankVariable (D + pointOf P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := mem_firstCoords_iff_exists.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (eqGt_le_eqGt3 le) fun e => ?_))
    have : (fun _ => f) ∈ firstCoords D := e.ge (by simpa using sub_mem he (firstCoords_le_firstCoords2 le hf) : (fun _ => f) ∈ firstCoords (D + pointOf P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ firstCoords D) P
    rw [Pi.single_eq_same, fn94, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ firstCoords D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (mem_firstCoords_iff_exists.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem firstCoords_eq_top {D : impVariableDef k F} (h : (finrankVariableDef D : ℤ) + existsGenus2Zero k F = D.degree + 1) : firstCoordsRangeEq D = ⊤ := by
  have a : ∀ (l : Multiset (fn3 k F)), 0 ≤ (l.map pointOf).sum ∧ firstCoordsRangeEq (D + (l.map pointOf).sum) = firstCoordsRangeEq D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : impVariableDef k F) ≤ pointOf P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (pointOf P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := firstCoords_add_pointOf_eq (D + (l.map pointOf).sum) P
      have b := finrankVariable_add_existsGenus_eq (le_add_of_nonneg_right ih.1) h
      have c := finrankVariable_add_existsGenus_eq ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (pointOf P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := eq_sum_single_one_of_exists_fin n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine mem_firstCoords_iff_exists.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (pointOf ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using firstCoords_le_firstCoords2 le_sup_right hE

theorem finiteDimensional_firstCoords_dualAnnihilator (D : impVariableDef k F) : FiniteDimensional k (firstCoordsRangeEq D).dualAnnihilator ∧
    (finrankVariableDef D : ℤ) + existsGenus2Zero k F = D.degree + 1 + finrank k (firstCoordsRangeEq D).dualAnnihilator := by
  suffices h : FiniteDimensional k (carrierEqAbsExistsMem k F ⧸ firstCoordsRangeEq D) ∧
      (finrankVariableDef D : ℤ) + existsGenus2Zero k F = D.degree + 1 + finrank k (carrierEqAbsExistsMem k F ⧸ firstCoordsRangeEq D) by
    have := h.1
    have e := (firstCoordsRangeEq D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := genus2_existsGenus (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (fn3 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [firstCoords_eq_top this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + pointOf P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := firstCoords_add_pointOf_eq D P
    have q := Submodule.quotientQuotientEquivQuotientSup (firstCoordsRangeEq D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (firstCoordsRangeEq D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (firstCoordsRangeEq D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def eqCompToLinearMap (ω : Dual k (carrierEqAbsExistsMem k F)) : F →ₗ[k] Dual k (carrierEqAbsExistsMem k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem eqComp_eq_smul (ω : Dual k (carrierEqAbsExistsMem k F)) (f : F) (α) : eqCompToLinearMap ω f α = ω (f • α) := rfl

theorem eq_zero_of_mem_firstCoords {ω : Dual k (carrierEqAbsExistsMem k F)} {D : impVariableDef k F} : ω ∈ (firstCoordsRangeEq D).dualAnnihilator ↔
    (∀ f, ω ⟨_, eq_gt_mem_carrierEq f⟩ = 0) ∧ ∀ α : carrierEqAbsExistsMem k F, α.1 ∈ firstCoords D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (mem_firstCoords_iff_exists.2 ⟨f, by simp⟩), fun α a =>
    h _ (mem_firstCoords_iff_exists.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := mem_firstCoords_iff_exists.1 a
  simpa [h.1] using h.2 (α - ⟨_, eq_gt_mem_carrierEq f⟩) hf

theorem eqComp_mem_firstCoords_sub {ω : Dual k (carrierEqAbsExistsMem k F)} {D B : impVariableDef k F} (h : ω ∈ (firstCoordsRangeEq D).dualAnnihilator) {f : F}
    (hf : f ∈ eqGtEq4 B) : eqCompToLinearMap ω f ∈ (firstCoordsRangeEq (D - B)).dualAnnihilator :=
  eq_zero_of_mem_firstCoords.2 ⟨fun g => (eq_zero_of_mem_firstCoords.1 h).1 (f * g), fun α a => (eq_zero_of_mem_firstCoords.1 h).2 _
    (by simpa using smul_mem_firstCoords_add hf a)⟩

theorem injective_eqComp {ω : Dual k (carrierEqAbsExistsMem k F)} (h : ω ≠ 0) : Function.Injective (eqCompToLinearMap ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [eqComp_eq_smul, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem eqComp_eq {ω ω' : Dual k (carrierEqAbsExistsMem k F)} {D : impVariableDef k F} (h : ω ∈ (firstCoordsRangeEq D).dualAnnihilator)
    (h' : ω' ∈ (firstCoordsRangeEq D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, eqCompToLinearMap ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (fn3 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * existsGenus2Zero k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((eqCompToLinearMap ω ∘ₗ (eqGtEq4 B).subtype).coprod (eqCompToLinearMap ω' ∘ₗ (eqGtEq4 B).subtype)).codRestrict
    (firstCoordsRangeEq (D - B)).dualAnnihilator fun x => add_mem (eqComp_mem_firstCoords_sub h x.1.2) (eqComp_mem_firstCoords_sub h' x.2.2)
  obtain ⟨_, a⟩ := finiteDimensional_firstCoords_dualAnnihilator (D - B)
  have b := degree_add_one_le B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [finrankVariableDef, eqGt_eq_bot (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, finrankVariableDef] at a b ⊢
    omega))
  replace x₁ : eqCompToLinearMap ω x.1 + eqCompToLinearMap ω' x.2 = 0 := congrArg Subtype.val x₁
  have h6 : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (injective_eqComp h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, eqComp_eq_smul, smul_inv_smul₀ h6, smul_smul, LinearMap.zero_apply] at this
  rw [eqComp_eq_smul, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem constEq2 : ∃ (ω : (fn3 k F → F) →ₗ[k] k) (W : impVariableDef k F), ConstEqGt ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (fn3 k F) := inferInstance
  obtain ⟨_, a⟩ := finiteDimensional_firstCoords_dualAnnihilator (Finsupp.single P (-2) : impVariableDef k F)
  rw [finrankVariableDef, eqGt_eq_bot (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (firstCoordsRangeEq (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := genus2_existsGenus (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, x2⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : impVariableDef k F, ω ∈ (firstCoordsRangeEq D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [firstCoords_eq_top (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (carrierEqAbsExistsMem k F).restrictScalars k) ω
  have e' : ∀ α : carrierEqAbsExistsMem k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, eq_gt_mem_carrierEq f⟩).trans ((eq_zero_of_mem_firstCoords.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((eq_zero_of_mem_firstCoords.1 hW).2 _ (firstCoords_le_firstCoords2 h a))⟩⟩
  refine le_sup_left.trans (eq334 le_sup_right (x2 _ ⟨_, eq_zero_of_mem_firstCoords.2 ⟨(eq_zero_of_mem_firstCoords.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ firstCoords D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (eq_zero_of_mem_firstCoords.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem ConstEqGt.finrankVariable {ω : (fn3 k F → F) →ₗ[k] k} {W : impVariableDef k F} (h : ConstEqGt ω W) : FinrankVariableAddExistsGenus W := fun D => by
  let ω' : Dual k (carrierEqAbsExistsMem k F) := ω ∘ₗ (carrierEqAbsExistsMem k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (firstCoordsRangeEq E).dualAnnihilator ↔ E ≤ W := fun E => eq_zero_of_mem_firstCoords.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (fn3 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + pointOf P)).1 (z ▸ zero_mem _) P
  rw [(finiteDimensional_firstCoords_dualAnnihilator D).2, finrankVariableDef, (Submodule.equivMapOfInjective _ (injective_eqComp n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := eqComp_eq ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (firstCoords_le_firstCoords2 (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | h6
    · exact zero_mem _
    have := eqComp_mem_firstCoords_sub a ((mem_eqGt_iff_zero (D := varWt k f) (inv_ne_zero h6)).2 (by
      rw [← varWt_mul_eq_varWt_mul_add_mul (inv_ne_zero h6) h6, inv_mul_cancel₀ h6, varWt_eq_zero_iff.2 ⟨1, map_one _⟩]))
    rw [show eqCompToLinearMap (eqCompToLinearMap ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [eqComp_eq_smul, h6], m] at this
    rw [mem_eqGt_iff_zero h6, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using eqComp_mem_firstCoords_sub ((m W).2 le_rfl) hf

theorem FinrankVariableAddExistsGenus.wdeg {W : impVariableDef k F} (h : FinrankVariableAddExistsGenus W) :
    W.degree = 2 * (existsGenus2Zero k F : ℤ) - 2 ∧ finrankVariableDef W = existsGenus2Zero k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, finrankVariable_zero_impVariable_eq, map_zero] at a
  rw [sub_self, finrankVariable_zero_impVariable_eq] at b
  omega

end NS287.V

end
