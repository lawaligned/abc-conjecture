module
public import Arithmetic.V.RingHomEquivAdd.AbsEqFinite

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [Struct69 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [Struct69 k'' G]

omit [IsAlgClosed k] [Struct69 k F] in
theorem finiteDimensional_iff_finiteDimensional (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem RingHomEquivAdd.eqEqEq3 {m : RingHomEquivAdd k F k' E} (h : m.wdeg = 1) : m.Pred22 ∧ Function.Bijective m.eq52 ∧
    existsGenus2Zero k F = existsGenus2Zero k' E ∧ (∀ Q, m.pull (pointOf (m.eq52 Q)) = pointOf Q) ∧
    ∀ D, finrankVariableDef (m.pull D) = finrankVariableDef D := by
  classical
  have actOnTheoremStruct : m.Pred22 := fun Q => by
    have s := m.sum_eq_wdeg (m.eq52 Q)
    have f := m.abs_eq_finite (m.eq52 Q)
    rw [h, show (∑ᶠ (Q') (_ : m.eq52 Q' = m.eq52 Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.zero_lt9 i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.zero_lt9 Q
    omega
  have inj : Function.Injective m.eq52 := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((actOnTheoremStruct.card (m.eq52 Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have x2 := m.wdeg_eq_one_iff.1 h
  have hh : ∀ D, finrankVariableDef (m.pull D) = finrankVariableDef D := fun D => by
    let j : eqGtEq4 D →+ eqGtEq4 (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.mem_eqGt_pull_iff D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have h6 : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (x2 g).elim fun f hf => ⟨⟨f, (m.mem_eqGt_pull_iff D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j h6) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨actOnTheoremStruct, ⟨inj, m.surjective5⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := genus2_existsGenus (k := k') (F := E)
    refine (Genus2.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.pull_degree_eq_wdeg, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.pull_eq_mul, actOnTheoremStruct Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem RingHomEquivAdd.eq205 {m n : RingHomEquivAdd k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.eq52 Q = n.eq52 Q}.Infinite) :
    m = n := by
  refine RingHomEquivAdd.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((finite3 (k := k') ((map_ne_zero m.φ).2 hf)).union
    (finite3 (k := k') ((map_ne_zero n.φ).2 hf))).union
    (finite3 (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.one_sub_algebraMap_lt_one q.1.1.le
  have b := Q.one_sub_algebraMap_lt_one q.1.2.le
  rw [m.map_eq3, hσ, show m.eq52 Q = n.eq52 Q from hQ, ← n.map_eq3] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem Struct69.aux36 (L : IntermediateField k F) (hL : L ≠ ⊥) : Struct69 k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := transcendental_iff_not_mem_range.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (finiteDimensional_iff_finiteDimensional (k := k) F (⟨t, t1⟩ : L)).2 (finiteDimensional4 tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem Struct69.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : Struct69 k L := by
  obtain ⟨t, t1, t2⟩ := Struct69.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (finiteDimensional_iff_finiteDimensional L t).1 (Module.Finite.trans F L)⟩

end NS287.V

end
