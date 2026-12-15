module

public import Arithmetic.CoreLib.NSPred.OfCoordsLeComapApprox
public import Arithmetic.CoreLib.NSPred.DistLeMul

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace CoreLib.NSPred3
open VarPath ImpAbbrevAbbrevAux
set_option warn.classDefReducibility false

section Sec49
variable {N N' : Type} [Alphabet N] [DecidableEq N] [Alphabet N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : VarPath N} {A A' : Sample N' → Sample N}

def zeroEqGtComapOmit (A : Sample N' → Sample N) (x : VarPath N) : VarPath N' := zero3 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem aux293 (A : Sample N' → Sample N) : Monotone (Setoid.comap A : VarT N → VarT N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem zeroEq_posPath_and_zeroEq (h : x.Tame I) (hA : ofCoords J ≤ Setoid.comap A (ofCoords I)) :
    (zeroEqGtComapOmit A x).PosPath ∧ (zeroEqGtComapOmit A x).Tame J := by
  refine zero_posPath_and_zero ((aux293 A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (aux293 A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem extend2_eq2 (I : Finset N) (b : (n : I) → Fin (Alphabet.size (n : N))) :
    (fun n : I => extend2 I b n) = b := funext fun n => dite_eq_left n.2

theorem ofCoords_extend2_iff_eq {ω : Sample N} {b : (n : I) → Fin (Alphabet.size (n : N))} :
    ofCoords I ω (extend2 I b) ↔ (fun n : I => ω n) = b := by
  rw [ofCoords, Setoid.ker_def, extend2_eq2]

theorem ofCoords_extend2_eq_gt (I : Finset N) (ω : Sample N) : ofCoords I ω (extend2 I fun n => ω n) :=
  ofCoords_extend2_iff_eq.2 rfl

omit [DecidableEq N] in
theorem entropy_comap_eq_gt (J : Finset N') (A : Sample N' → Sample N) (Y : VarT N) :
    entropy J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend2 J a)) := by
  rw [fin_size_eq_gt_of_entropy_eq]
  exact eq204 fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem entropy_comap_sub_entropy (J : Finset N') (A A' : Sample N' → Sample N) (Y : VarT N) :
    entropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - entropy J (Setoid.comap A' Y) =
      eqGtSubSectionTheorem (fun a => Quotient.mk Y (A (extend2 J a))) fun a => Quotient.mk Y (A' (extend2 J a)) := by
  rw [eqGtSubSectionTheorem, entropy_comap_eq_gt J A', fin_size_eq_gt_of_entropy_eq]
  congr 1
  refine eq204 fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem field_comap_le (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Sample N' → Sample N) (Y : VarT N), Y.Supported I → prOfImpFinSize J (fun ω => ¬ ofCoords I (A ω) (A' ω)) ≤ δ →
      field32 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := eqGt_le (Fintype.card ((n : I) → Fin (Alphabet.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have fn230 : ∀ A A' : Sample N' → Sample N, prOfImpFinSize J (fun ω => ¬ ofCoords I (A ω) (A' ω)) ≤ δ →
      √(entropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - entropy J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, entropy_comap_sub_entropy]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extend2 I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (ofCoords_extend2_eq_gt I _))).symm⟩)
      ((prOf_le_prOf fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := fn230 A A' hp
  have h₂ := fn230 A' A ((prOf_le_prOf fun a ne e => ne ((ofCoords I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [field32]
  linarith

theorem dist_zeroEq_le (m : FinSystemZeroMass N') (h : x.Tame I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Sample N' → Sample N), ofCoords J ≤ Setoid.comap A (ofCoords I) → ofCoords J ≤ Setoid.comap A' (ofCoords I) →
      prOfImpFinSize J (fun ω => ¬ ofCoords I (A ω) (A' ω)) ≤ δ → dist (m.F (zeroEqGtComapOmit A x)) (m.F (zeroEqGtComapOmit A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := field_comap_le (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_le_mul2 m (zeroEq_posPath_and_zeroEq h hA).1 (zeroEq_posPath_and_zeroEq h hA').1 (zeroEq_posPath_and_zeroEq h hA).2 (zeroEq_posPath_and_zeroEq h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [zeroEqGtComapOmit, zeroEqGtComapOmit, zero_eq3 _ (pos.trans ht), zero_eq3 _ (pos.trans ht), this]
    rfl
  · rw [zeroEqGtComapOmit, zeroEqGtComapOmit, zero_eq3 _ ht, zero_eq3 _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem zeroEq_move_eq_zeroEq (A : Sample N' → Sample N) (g : Equiv.Perm (Sample N')) (x : VarPath N) :
    (zeroEqGtComapOmit A x).move g = zeroEqGtComapOmit (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [VarPath.move, zeroEqGtComapOmit, zero3, ht, ite_true]
    exact (NeZeroImp.toOrderIsoMoveSymm g).map_bot
  · rw [VarPath.move, zeroEqGtComapOmit, zeroEqGtComapOmit, zero_eq3 _ ht, zero_eq3 _ ht]; rfl

theorem entropy_comap_le_log (J : Finset N') (A : Sample N' → Sample N) {Y : VarT N} (hY : Y.Supported I) :
    entropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (Alphabet.size (n : N)))) := by
  rw [entropy_comap_eq_gt]
  refine (le131 (Z := fun a (n : I) => A (extend2 J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact le_log_card2 _

theorem innerOn_eq_integral_ioc (hx : x.PosPath) (h : x.Tame I) {x' : VarPath N} (hx' : x'.PosPath) (h' : x'.Tame I) {L : ℝ}
    (hL : ∀ t, 0 < t → entropy I (x t) ≤ L) :
    innerOn I x x' = ∫ r in Set.Ioc 0 L, sSup (fn216 I x r) * sSup (fn216 I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → entropy I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (fn216 I x r) * sSup (fn216 I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (fn216 I x r) * sSup (fn216 I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : fn216 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => entropy_le_entropy I (h.pos t ht), innerOn,
    intervalIntegral.integral_of_le (zero_le_entropy _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [aux198 hx h hr.1, aux198 hx' h' hr.1]

theorem antitoneOn_eq_gt_sSup (h : x.Tame I) : AntitoneOn (fun r => sSup (fn216 I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (bddAbove2 h hr) ⟨ht.1, le.trans ht.2⟩) (zero_le_sSup r)

theorem sSup_le4 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (fn216 I x r) ≤ T := Real.sSup_le (fun _ ht => le102 h hT hr ht) h₀

theorem fin_size_abs_prOf (A : Sample N' → Sample N) (hA' : ofCoords J ≤ Setoid.comap A' (ofCoords I)) :
    ∃ h, Renaming h J ∧ prOfImpFinSize J (fun ω => ¬ ofCoords I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (Alphabet.size (n : N)), |prOf (fun a => (fun n : I => A (extend2 J a) n) = b) -
        prOf fun a => (fun n : I => A' (extend2 J a) n) = b| := by
  obtain ⟨e, he⟩ := prOf_eq_gt_ne (fun a (n : I) => A (extend2 J a) n) fun a (n : I) => A' (extend2 J a) n
  obtain ⟨h, eq_gt_eq_gt2, hh⟩ := eq428 J e
  have key : ∀ a, ¬ ofCoords I (A (extend2 J a)) (A' (h (extend2 J a))) →
      (fun n : I => A' (extend2 J (e a)) n) ≠ fun n : I => A (extend2 J a) n := fun a ne eq => by
    have h₁ : ofCoords J (h (extend2 J a)) (extend2 J (e a)) :=
      ofCoords_extend2_iff_eq.2 (funext fun n => by rw [hh, extend2_eq2])
    have h₂ : ofCoords I (A' (extend2 J (e a))) (A (extend2 J a)) := eq
    exact ne ((ofCoords I).symm ((ofCoords I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, eq_gt_eq_gt2.inv2, (prOf_le_prOf key).trans he⟩
end Sec49

variable {I : Finset CoordIdx} {x x' : VarPath CoordIdx}

theorem pull_eq_eq (k : ℕ) (x : VarPath CoordIdx) : x.pull k = zeroEqGtComapOmit (CoordIdx.approx k) x := rfl

theorem pull_posPath_and_pull_tame (k : ℕ) (h : x.Tame I) : (x.pull k).PosPath ∧ (x.pull k).Tame (CoordIdx.fn190 k I) :=
  zeroEq_posPath_and_zeroEq h (ofCoords_le_comap_approx subset_rfl)

theorem tendsto_eq_gt_prOf2 (I : Finset CoordIdx) (b : (n : I) → Fin (Alphabet.size (n : CoordIdx))) :
    Tendsto (fun k => prOf fun a => (fun n : I => CoordIdx.approx k (extend2 (CoordIdx.fn190 k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (Alphabet.size (n : CoordIdx))))) :=
  (tendsto_eq_gt_prOf_eq_gt_ofCoords I (extend2 I b)).congr fun _ => prOf_eq_prOf2 fun _ => ofCoords_extend2_iff_eq

theorem tendsto_eq_gt_prOf_eq_gt_eq {g : Equiv.Perm (Sample CoordIdx)} (hg : Renaming g I)
    (b : (n : I) → Fin (Alphabet.size (n : CoordIdx))) :
    Tendsto (fun k => prOf fun a => (fun n : I => g.symm (CoordIdx.approx k (extend2 (CoordIdx.fn190 k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (Alphabet.size (n : CoordIdx))))) := by
  refine (tendsto_eq_gt_prOf_eq_gt_ofCoords I (g (extend2 I b))).congr fun k => prOf_eq_prOf2 fun a => .trans ?_ ofCoords_extend2_iff_eq
  exact ⟨fun e => by simpa using hg.inv2.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_eq_gt_entropy {Y : VarT CoordIdx} (hY : Y.Supported I) :
    Tendsto (fun k => entropy (CoordIdx.fn190 k I) (Setoid.comap (CoordIdx.approx k) Y)) atTop (𝓝 (entropy I Y)) := by
  rw [fin_size_eq_gt_of_entropy_eq I Y]
  refine (tendsto_eq_gt11 _ (tendsto_eq_gt_prOf2 I) fun b => Quotient.mk Y (extend2 I b)).congr fun k => ?_
  rw [entropy_comap_eq_gt]
  congr 1
  exact funext fun a => (Quotient.sound (hY (ofCoords_extend2_eq_gt I _))).symm

theorem pull_eq4 (h : x.Tame I) {r : ℝ} (hr : r ∉ entropy I '' Set.range x) :
    ∀ᶠ k in atTop, fn216 (CoordIdx.fn190 k I) (x.pull k) r = fn216 I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, VarT.Supported Y I →
      (r ≤ entropy (CoordIdx.fn190 k I) (Setoid.comap (CoordIdx.approx k) Y) ↔ r ≤ entropy I Y) := fun Y hY => by
    by_cases on : VarT.Supported Y I
    · rcases lt_or_gt_of_ne (show r ≠ entropy I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_eq_gt_entropy on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_eq_gt_entropy on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k field137 => absurd field137 on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pull_eq_eq, zeroEqGtComapOmit, zero_eq3 _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem zero_and_eq (h : x.Tame I) (h' : x'.Tame I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_eq_gt_innerOn_pull_atTop_innerOn (hx : x.PosPath) (hx' : x'.PosPath) (h : x.Tame I) (h' : x'.Tame I) :
    Tendsto (fun k => innerOn (CoordIdx.fn190 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (innerOn I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (Alphabet.size (n : CoordIdx))))
  obtain ⟨T, hT, top, top'⟩ := zero_and_eq h h'
  have bound : ∀ {y : VarPath CoordIdx}, y.Tame I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (fn216 (CoordIdx.fn190 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (zero_le_sSup r)]
    exact sSup_le4 (pull_posPath_and_pull_tame k hy).2.mono hT.le (by rw [pull_eq_eq, zeroEqGtComapOmit, zero_eq3 _ hT, e]; rfl) hr
  have field91 : ∀ {y : VarPath CoordIdx}, y.Tame I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (fn216 (CoordIdx.fn190 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneOn_eq_gt_sSup (pull_posPath_and_pull_tame k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [innerOn_eq_integral_ioc (L := L) hx h hx' h' fun t ht => entropy_comap_le_log I id (h.pos t ht)]
  simp only [fun k => innerOn_eq_integral_ioc (L := L) (pull_posPath_and_pull_tame k h).1 (pull_posPath_and_pull_tame k h).2 (pull_posPath_and_pull_tame k h').1
    (pull_posPath_and_pull_tame k h').2 fun t ht => by rw [pull_eq_eq, zeroEqGtComapOmit, zero_eq3 _ ht]; exact entropy_comap_le_log _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (field91 h k).mul (field91 h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (entropy I)).union (h'.finite.image (entropy I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [pull_eq4 h hr.1, pull_eq4 h' hr.2] with k e e'
    rw [e, e']

theorem perm_sample_bitIdx_renaming {g : Equiv.Perm (Sample CoordIdx)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (Sample BitIdx), (∀ k, Renaming (h k) (CoordIdx.fn190 k I)) ∧
      Tendsto (fun k => prOfImpFinSize (CoordIdx.fn190 k I) fun ω =>
        ¬ ofCoords I (g.symm (CoordIdx.approx k ω)) (CoordIdx.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h eq_gt_eq_gt2 le using fun k => fin_size_abs_prOf (g.symm ∘ CoordIdx.approx k)
    (ofCoords_le_comap_approx (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_eq_gt_prOf_eq_gt_eq hg b).sub (tendsto_eq_gt_prOf2 I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, eq_gt_eq_gt2, squeeze_zero (fun k => zero_le_prOf2 _) le lim⟩

end CoreLib.NSPred3
