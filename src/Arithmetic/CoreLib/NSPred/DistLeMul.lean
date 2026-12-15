module

public import Arithmetic.CoreLib.NSPred.PredPosPathAndPred

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.NSPred3
open MetricCone VarPath

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x x' : VarPath N}

def field32 (I : Finset N) (Y Y' : VarT N) : ℝ := √(entropy I (Y ⊓ Y') - entropy I Y') + √(entropy I (Y ⊓ Y') - entropy I Y)

theorem zero_le_field3 (I : Finset N) (Y Y' : VarT N) : 0 ≤ field32 I Y Y' := by unfold field32; positivity

theorem field_eq_zero4 (I : Finset N) (Y : VarT N) : field32 I Y Y = 0 := by simp [field32]

theorem dist_eq_sqrt_entropy (m : FinSystemZeroMass N) {Z Y : VarT N} (eqGt5 : Z.Supported I) (le : Z ≤ Y) :
    dist (m.F (VarPath.F Z)) (m.F (VarPath.F Y)) = √(entropy I Z - entropy I Y) := by
  have hY : Y.Supported I := eqGt5.trans le
  rw [((FinsetVarPathImp.inner__eq_innerOn_and m.mass plusImp_posPath_varPath_imp m.normal).2.2 I _ _ (posPath eqGt5) (posPath hY)
    (tameAnd_and_innerOn_eq eqGt5 le).1).2.1]
  have sq := distOn_pow_eq_innerOn (tame4 eqGt5) (tame4 hY)
  rw [(tameAnd_and_innerOn_eq eqGt5 le_rfl).2, (tameAnd_and_innerOn_eq hY le_rfl).2, (tameAnd_and_innerOn_eq eqGt5 le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ distOn I (VarPath.F Z) (VarPath.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem dist_le_sqrt (m : FinSystemZeroMass N) {Y Y' : VarT N} (hY : Y.Supported I) (hY' : Y'.Supported I) :
    dist (m.F (VarPath.F Y)) (m.F (VarPath.F Y')) ≤ field32 I Y Y' := by
  have eqGt5 : (Y ⊓ Y').Supported I := le_inf hY hY'
  rw [field32, ← dist_eq_sqrt_entropy m eqGt5 inf_le_left, ← dist_eq_sqrt_entropy m eqGt5 inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def ZeroLtImp6 (x : VarPath N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem ZeroLtImp6.mono {B B' : Finset ℝ} (h : ZeroLtImp6 x B) (le : B ⊆ B') : ZeroLtImp6 x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem mem_zero_lt_and (h : x.Tame I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ ZeroLtImp6 x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun x2 => ne (le_antisymm (h.mono hst) ((h.mono x2).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have h6 : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h6⟩) with hlt | hle
  · exact hlt.not_ge h6
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, x3⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨x3, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem ZeroLtImp6.Pred41 {B : Finset ℝ} (h : ZeroLtImp6 x B) {a : ℝ} (ha : 0 ≤ a) :
    ZeroLtImp6 (Pred41 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [NSPred3.Pred41, zero_eq3 _ hs, zero_eq3 _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b x2 => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, x2⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem ZeroLtImp6.eq_top4 (h : ZeroLtImp6 x ∅) (on : x.Tame I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem integrableOn_ioi_zero_and_integral_ioi_zero {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem integrableOn_eq_gt_field (m : FinSystemZeroMass N) (n : ℕ) : ∀ {x x' : VarPath N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.PosPath → x'.PosPath → x.Tame I → x'.Tame I → ZeroLtImp6 x B → ZeroLtImp6 x' B →
    IntegrableOn (fun t => field32 I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, field32 I (x t) (x' t) := by
  have base : ∀ {x x' : VarPath N}, x.PosPath → x'.PosPath → x.Tame I → x'.Tame I → ZeroLtImp6 x ∅ → ZeroLtImp6 x' ∅ →
      IntegrableOn (fun t => field32 I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, field32 I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.eq_top4 h ht, hB'.eq_top4 h' ht]
    simp [this, field_eq_zero4]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : VarPath N}, ZeroLtImp6 y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht h6 =>
      hy t a ht h6 fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (pred_posPath_and_pred h ha.le).1 (pred_posPath_and_pred h' ha.le).1 (pred_posPath_and_pred h ha.le).2 (pred_posPath_and_pred h' ha.le).2
      (hB.Pred41 ha.le) (hB'.Pred41 ha.le)
    obtain ⟨integralIn2, eq⟩ := integrableOn_ioi_zero_and_integral_ioi_zero (f := fun t => field32 I (x t) (x' t)) (c := field32 I (x a) (x' a)) ha
      (fun t ht h6 => by rw [first hB t ht h6, first hB' t ht h6])
      (fun t ht => by rw [Pred41, Pred41, zero_eq3 _ ht, zero_eq3 _ ht]) int
    refine ⟨integralIn2, ?_⟩
    rw [eq, eq_smul_pred m hx h (a := ⟨a, ha.le⟩) ha (first hB), eq_smul_pred m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (dist_dist2 _ _ _ _).trans (add_le_add ?_ le)
    exact (MetricCone.dist_smul_eq_mul_dist _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (dist_le_sqrt m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem dist_le4 (m : FinSystemZeroMass N) (hx : x.PosPath) (hx' : x'.PosPath) (h : x.Tame I) (h' : x'.Tame I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, field32 I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := mem_zero_lt_and h
  obtain ⟨B', pos', hB'⟩ := mem_zero_lt_and h'
  exact (integrableOn_eq_gt_field m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem dist_le_mul2 (m : FinSystemZeroMass N) (hx : x.PosPath) (hx' : x'.PosPath) (h : x.Tame I) (h' : x'.Tame I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → field32 I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (dist_le4 m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, field32 I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => zero_le_field3 _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, field_eq_zero4]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end CoreLib.NSPred3
