module

public import Arithmetic.CoreLib.Networks.LogAddLogSub
public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BitIdx} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem eq150 (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × CMFieldProperties I j => absInlFalse4 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from CMFieldProperties.injective_bot_cMFieldProperties_imp h2, show r = r' from Sum.inr.inj h3]

def eqCMFieldPropertiesEq (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) : Struct28 (BoolAbbrevFinset E) where
  U := ρ × κ × CMFieldProperties I j
  X := StructVariableDef ρ κ I j
  c u := s.v u.1 u.2.1
  l u := absInlFalse4 s I E j u.1 u.2.1 u.2.2
  inj := eq150 s I E j

theorem eqCM_inl_false_absInl (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) :
    (eqCMFieldPropertiesEq s I E j).val φ (.inl false) (absInlFalse5 s I E j (.inl false)) = φ.sSupAbsExistsImpZero (eq21 s I E j) (absInlFalse5 s I E j) := by
  have h1 : (eqCMFieldPropertiesEq s I E j).fn161 = eq21 s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ite_eq_ite Iff.rfl
  refine congrArg₂ φ.sSupAbsExistsImpZero h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [absInlFalse5]

def eqCMAbsInlInl (φ : ImpFintypeImp (BoolAbbrevFinset E)) (v : Matrix ρ κ ℤ) (s' : ImpImp4 BitIdx ρ' κ') (I : Finset BitIdx) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (eqCMFieldPropertiesEq s' I E j).c u ≠ 0) : Struct51 ρ κ E :=
  ⟨φ, v, eqCMFieldPropertiesEq s' I E j, absInlFalse5 s' I E j (.inl false), h⟩

theorem sSup_aux_absInl_aux (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (eqCMFieldPropertiesEq s' I E j).c u ≠ 0) :
    φ.sSupAbsExistsImpZero (eq21 (s.aux16 s') I E j) (absInlFalse5 (s.aux16 s') I E j) =
      (eqCMAbsInlInl φ s.v s' I j h).fn247 (absNoneEqGtBot s.x I E j) fun i => s.β i - logRatioDivMul (s.x i) I j := by
  have := CMFieldProperties.nonempty6 hj
  rw [← eqCM_inl_false_absInl]
  refine (Struct28.eq147 (N := eqCMFieldPropertiesEq (s.aux16 s') I E j) (N' := (eqCMAbsInlInl φ s.v s' I j h).eq44 (absNoneEqGtBot s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (Struct51.ne_zero9 ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (Struct51.eqGt_inl_eq_eqGt ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [eqCMFieldPropertiesEq, absInlFalse4, fn248]) CMFieldProperties.injective_bot_cMFieldProperties_imp.eq_iff
      · exact and_congr (by simp [eqCMFieldPropertiesEq, absInlFalse4, fn248]) CMFieldProperties.injective_bot_cMFieldProperties_imp.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [eqCMFieldPropertiesEq, absInlFalse4, fn248]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [eqCMAbsInlInl, eqCMFieldPropertiesEq, absInlFalse4, ImpImp4.aux16, ImpImp4.fn246]
  · rintro (_ | _) <;> rfl

theorem tendsto_eq_gt_one (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (logRatio p.2 * (p.2 + 1)) + K' / p.1) fn242 (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => logRatio j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [logRatio, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem zero_lt_one_and (j₀ : ℕ) : ∀ᶠ p in fn242, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end CoreLib.Networks.NSFinsetInlFalse
