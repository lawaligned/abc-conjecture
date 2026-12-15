module

public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2
import Arithmetic.CoreLib.NSAbsFinEq.AbsExpLtAbs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace CoreLib.NSAbsFinEq.NSAux24

section Sec49
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem iSup_map_eq_gt {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : iSupSetAbs (p.map f) q ≤ ε) (h' : iSupSetAbs (q.map g) r ≤ ε') : iSupSetAbs (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := iSup_map_le_iSup (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (iSup_le_iSup_add _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem uniformOn_map_eq_uniformOn {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniformOn_real_eq_inter hA,
    uniformOn_real_eq_inter (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem iSup_prod_map_prod (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    iSupSetAbs ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ iSupSetAbs (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using iSup_prod_le_iSup (p.map f) p' q q

theorem iSup_prod_map_prod_le_iSup_map (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    iSupSetAbs ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ iSupSetAbs (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using iSup_prod_le_iSup p p (q.map f) q'

theorem prod_map_eq_gt_one_eq_prod (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end Sec49

theorem uniformOn_map_eq_gt {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (uniformOnIcoZero Q).map (fun r => (a * r + m) % Q) = uniformOnIcoZero Q := by
  have h6 : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ h6.ne', Int.emod_lt_of_pos _ h6⟩
  rw [uniformOnIcoZero, uniformOn_map_eq_uniformOn (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem iSup_map_eq_gt_sub_mod_uniformOn (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    iSupSetAbs (p.map fun x => (m - x) % Q) (uniformOnIcoZero Q) ≤ iSupSetAbs (p.map fun x => x % Q) (uniformOnIcoZero Q) := by
  have := isProbabilityMeasure_uniformOn2 hQ
  have h := iSup_map_eq_gt (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (iSupSetAbs · _) (uniformOn_map_eq_gt hQ (a := -1) isCoprime_one_right.neg_right m)).trans (iSup_eq_zero2 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem iSup_prod_map_eq_gt_one_mod (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    iSupSetAbs ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((uniformOnIcoZero Q).prod (uniformOnIcoZero Q')) ≤
      iSupSetAbs (p.map fun x => x % Q) (uniformOnIcoZero Q) + iSupSetAbs (q.map fun x => x % Q') (uniformOnIcoZero Q') := by
  have := isProbabilityMeasure_uniformOn2 hQ
  have := isProbabilityMeasure_uniformOn2 hQ'
  have h₀ : iSupSetAbs ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, iSup_eq_zero2]
  have h₁ := iSup_prod_map_eq q (uniformOnIcoZero Q') p (fun v x => (g v - x) % Q') ∅ (zero_le_iSup3 _ _)
    fun v _ => iSup_map_eq_gt_sub_mod_uniformOn q hQ' (g v)
  have h₂ : iSupSetAbs (((uniformOnIcoZero Q').prod p).map Prod.swap) (p.prod (uniformOnIcoZero Q')) ≤ 0 := by rw [Measure.prod_swap, iSup_eq_zero2]
  have h := iSup_map_eq_gt (iSup_map_eq_gt (iSup_map_eq_gt h₀ h₁) h₂) (iSup_prod_map_prod p (uniformOnIcoZero Q) (uniformOnIcoZero Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem aux90 {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (fn94 : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem iSup_prod_map_eq2 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    iSupSetAbs (((fn34 x).prod (fn34 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((fn34 (x + Real.log c)).prod (fn34 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbabilityMeasure_uniformOn2 hc1
  have h₁ := iSup_prod_map_eq (fn34 x) (fn34 x) (fn34 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v fn94 =>
      (iSup_map_add_le x _).trans (by gcongr; exact aux90 hc (not_lt.1 fn94))
  rw [measureReal_def, NSAbsExpLt.abs_exp_lt_abs, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (iSup_prod_map_prod_le_iSup_map (fn34 x) (fn34 y) (subLogProd y c) _).trans (iSup_map_eq_gt_div_mod_subLog y hc)
  have h₃ : iSupSetAbs (((fn34 x).prod (subLogProd y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((fn34 x).prod (subLogProd y c)) ≤ 0 := by
    refine (iSup_prod_map_prod_le_iSup_map _ _ _ _).trans ((iSup_prod_map_prod_le_iSup_map _ _ _ _).trans ?_)
    rw [uniformOn_map_eq_gt hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), iSup_eq_zero2]
  have h₄ : iSupSetAbs (((fn34 x).prod (subLogProd y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((subLogProd (x + Real.log c) c).prod (fn34 (y - Real.log c))) ≤ 0 := by
    rw [prod_map_eq_gt_one_eq_prod, subLogProd, add_sub_cancel_right, iSup_eq_zero2]
  have h₅ := (iSup_prod_map_prod _ _ (fn34 (y - Real.log c)) _).trans (iSup_subLog_map_eq (x + Real.log c) hc)
  have h := iSup_map_eq_gt (iSup_map_eq_gt (iSup_map_eq_gt (iSup_map_eq_gt h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem iSup_prod_map_eq_gt_mul_one (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    iSupSetAbs (((fn34 x).prod (fn34 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (fn34 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : iSupSetAbs (((fn34 (x + Real.log c)).prod (fn34 (y - Real.log c))).map Prod.fst)
      (fn34 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, iSup_eq_zero2]
  simpa only [add_zero] using iSup_map_eq_gt (iSup_prod_map_eq2 x y hc hac) h₁

theorem iSup_prod_map_eq3 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    iSupSetAbs (((fn34 x).prod (fn34 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((uniformOnIcoZero Q).prod (uniformOnIcoZero Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (iSupSetAbs ((fn34 (x + Real.log u)).map fun t => t % Q) (uniformOnIcoZero Q) +
          iSupSetAbs ((fn34 (y - Real.log u)).map fun t => t % Q') (uniformOnIcoZero Q')) := by
  have := isProbabilityMeasure_uniformOn2 hQ
  have := isProbabilityMeasure_uniformOn2 hQ'
  have h := iSup_map_eq_gt (iSup_prod_map_eq2 x y hu (Nat.coprime_one_left u)) (iSup_prod_map_eq_gt_one_mod _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section ImpFieldNumberImp
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def fn43 (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem eq_gt_inl_prod (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      fn43 = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : fn43 ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [fn43, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem iSup_map_eq_gt_eq_gt_inl (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    iSupSetAbs ((Measure.pi μ).map fun v =>
             fn43 (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, iSupSetAbs (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, iSupSetAbs ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := iSup_map_le_iSup
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) fn43
  rw [eq_gt_inl_prod, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← eq_gt_inl_prod μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (iSup_prod_le_iSup _ _ _ _).trans (add_le_add (iSup_le_sum_iSup _ _) (iSup_le_sum_iSup _ _))
end ImpFieldNumberImp

end CoreLib.NSAbsFinEq.NSAux24
