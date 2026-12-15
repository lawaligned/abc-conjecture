module

public import Arithmetic.CoreLib.JetTheory.ExistsAtSingleOne

@[expose] public section

open Filter
noncomputable section
namespace CoreLib.JetTheory.NSAddLapplyMem
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem eq_zero_of_mem_supportedAbs {k : ℕ →₀ ℤ} {c : ℤ} {v : VecPow p m} : v ∈ supportedAbsEq p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem addLapply_mem_supportedAbs {k : ℕ →₀ ℤ} {a : ℕ} {u : VecPow p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : VecPow p m}
    (fn94 : v ∈ supportedAbsEq p m k c) : addLapplySmulRight a u v ∈ supportedAbsEq p m k c := by
  rw [eq_zero_of_mem_supportedAbs] at fn94 ⊢
  intro l hl
  rw [addLapply_eq_add_smul, Finsupp.add_apply, Finsupp.smul_apply, fn94 l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [fn94 a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem eqEq_invFun {k : ℕ →₀ ℤ} {a : ℕ} {u : VecPow p m} (hu : ∀ l, k l ≠ k a → u l = 0) : EqEqSupportedAbsEq (invFunEqSub a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v fn94 => addLapply_mem_supportedAbs hu fn94) fun v fn94 => ?_
  refine ⟨addLapplySmulRight a (-u) v, addLapply_mem_supportedAbs (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) fn94, ?_⟩
  have := addLapply_sub_addLapply_eq a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem orAt2 (v : VecPow p m) : OrAtTopDef (fn287 v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem eqEq_eq_one (g : fn85 p m) (v : VecPow p m) : eqEq9 g (fn287 v) = fn287 (g.1 v) := by
  rw [eqEq9, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem pred50 {a : ℕ} {v : VecPow p m} (fn94 : v a = 0) : Pred35 (Finsupp.single a 1) (fn287 v) := by
  have h : fn287 v ≤ supportedAbsEq p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, eq_zero_of_mem_supportedAbs]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem existsAt {L : Type*} [ValLattice L] {q : ℕ} {x y : ℕ → ι → RFiltration L} (P : ι → Prop)
    (h : ExistsAtTopDiv q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : ExistsAtTopDiv q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : ExistsAtTopDiv q x y := by
  refine ExistsAtTopDiv.aux207 P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem existsAt_eq_gt_inv {L : Type*} [ValLattice L] {q : ℕ} {x x' : ℕ → ι → RFiltration L} {T S U : ℕ → ι → carrierEqAbs L} {E : carrierEqAbs L}
    (A : ExistsAtTopDiv q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : ExistsAtTopDiv q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    ExistsAtTopDiv q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (ExistsAtTopDiv.aux409 fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((ExistsAtTopDiv.aux409 fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (ExistsAtTopDiv.aux409 fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem existsAt_singleOne_eq_gt {a : ℕ} {v : ι → VecPow p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    ExistsAtTopNamespace (X.singleOneTheoremImpEq a) p fun _ i => X.ζ (fn287 (v i)) := by
  have := fin.to_subtype
  refine ExistsAtTopNamespace.aux207 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (fn287 (v i))) =
      fun _ _ => X.ζ (fn287 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.existsAt_single_one (h i₀)).eq37 _

theorem eqMap_tor_smul_eq2 {N : Struct66 Ω} {y : Ω.F} (h : N.Pred64 y) (D : ℕ) (t : (Fbar p)ˣ) : eqMapEndOne (N.tor p D t) • y = y :=
  eqMap_smul_eq fun a => Struct66.stab_aux2 (h a) _

theorem commute_eqMap_toLp_tor {g : fn85 p m} {k : ℕ →₀ ℤ} (h : EqEqSupportedAbsEq g k k) (D : ℕ) (t : (Fbar p)ˣ) :
    Commute (X.a g) (eqMapEndOne ((X.toLpDefSingleOne k).tor p D t)) := by
  rw [commute_iff_eq, X.mul_eqMap_tor_eq_eqMap_theorem_tor, X.theorem_toLp_eq_toLp h]

theorem aux29 {a : ℕ} (ha : a ≠ 0) (t : ι → (Fbar p)ˣ) {s : ℕ → ι → (LabelledNetwork Ω)ˣ} {v : ι → VecPow p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.singleOneTheoremImpEq 0).CommuteAuxDef (s D i).1) (field77 : ∀ D i, (X.singleOneTheoremImpEq a).CommuteAuxDef (s D i).1)
    (h6 : ∀ D i, Commute (X.a (invFunEqSub 0 (basisVec a))) (eqMapEndOne (s D i))) :
    ExistsAtTopDiv p (fun D i => (eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (t i))⁻¹ * X.a (invFunEqSub 0 (basisVec a)) * eqMapEndOne ((X.singleOneTheoremImpEq 0).tor p D (t i))) •
            eqMapEndOne (s D i) • X.ζ (fn287 (basisVec 0 + v i)))
      fun D i => eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D (t i) * s D i) • X.ζ (fn287 (basisVec 0 + (basisVec a + v i))) := by
  have h8 : ExistsAtTopNamespace (X.singleOneTheoremImpEq 0) p fun D i => eqMapEndOne (s D i) • X.ζ (fn287 (basisVec 0 + v i)) :=
    (existsAt_singleOne_eq_gt X (v := fun i => basisVec 0 + v i)
      ((fin.image (basisVec 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).twistBy s0
  have h9 : ∀ D i, (X.singleOneTheoremImpEq a).Pred64 (eqMapEndOne (s D i) • X.ζ (fn287 (basisVec 0 + v i))) := fun D i =>
    (field77 D i).pred5 (X.toLp_pred (orAt2 _) (pred50 (by simp [va, ha])))
  have h10 : (Set.range fun i => basisVec 0 + (basisVec a + v i)).Finite :=
    (fin.image fun w => basisVec 0 + (basisVec a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have x2 := (existsAt_singleOne_eq_gt X (a := 0) h10 fun i => by simp [v0, ha]).twistBy s0
  have addOne2 := (existsAt_singleOne_eq_gt X (a := a) h10 fun i => by simp [va, ha]).twistBy field77
  have hE : ∀ D i, X.a (invFunEqSub 0 (basisVec a)) • eqMapEndOne (s D i) • X.ζ (fn287 (basisVec 0 + v i)) =
      eqMapEndOne (s D i) • X.ζ (fn287 (basisVec 0 + (basisVec a + v i))) := fun D i => by
    rw [← mul_smul, (h6 D i).eq, mul_smul, X.smul_eq_eqEq _ (orAt2 _), eqEq_eq_one, invFun_one_eq_add]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (invFunEqSub 0 (basisVec a)))
      (eqMapEndOne ((X.toLpDefSingleOne (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine commute_eqMap_toLp_tor X (eqEq_invFun fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := ActSysActionStruct.existsAt_eq_gt_eqMap_toLp_add_tor h8 (ExistsAtTopNamespace.aux313 h9) t
  have B := ActSysActionStruct.existsAt_eq_gt_eqMap_toLp_add_tor x2 addOne2 t
  simp only [map_mul, map_inv] at A B ⊢
  exact (existsAt_eq_gt_inv A B (fun D i => eqMap_tor_smul_eq2 (h9 D i) D (t i)) hE fun D i => hT D (t i)).trans
    (ExistsAtTopDiv.aux409 fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def mapEqGtEqZero (𝔞 : List (ℕ × (ι → Fbar p))) (D : ℕ) (i : ι) : (LabelledNetwork Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.singleOneTheoremImpEq l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def fn118 (m : ℕ) (𝔞 : List (ℕ × (ι → Fbar p))) (i : ι) : VecPow p m := (𝔞.map fun l => if l.2 i = 0 then 0 else basisVec l.1).sum
def rhs (𝔞 : List (ℕ × (ι → Fbar p))) (D : ℕ) (i : ι) : Ω.F := eqMapEndOne (mapEqGtEqZero X 𝔞 D i) • X.ζ (fn287 (basisVec 0 + fn118 m 𝔞 i))

variable {𝔞 arg29 : List (ℕ × (ι → Fbar p))} {l : ℕ × (ι → Fbar p)} {i : ι}
theorem mapEq_eq_mapEq2 (h : l.2 i = 0) (D : ℕ) : mapEqGtEqZero X (l :: 𝔞) D i = mapEqGtEqZero X 𝔞 D i := by simp [mapEqGtEqZero, h]
theorem mapEq_eq_singleOne_one (h : l.2 i ≠ 0) (D : ℕ) :
    mapEqGtEqZero X (l :: 𝔞) D i = (X.singleOneTheoremImpEq l.1).tor p D (Units.mk0 _ h) * mapEqGtEqZero X 𝔞 D i := by simp [mapEqGtEqZero, h]
theorem eq456 (h : l.2 i = 0) : fn118 m (l :: 𝔞) i = fn118 m 𝔞 i := by simp [fn118, h]
theorem eq_basisVec_one_add (h : l.2 i ≠ 0) : fn118 m (l :: 𝔞) i = basisVec l.1 + fn118 m 𝔞 i := by simp [fn118, h]

theorem range_finite (𝔞 : List (ℕ × (ι → Fbar p))) : (Set.range (fn118 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (basisVec l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (eq456 h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (eq_basisVec_one_add h).symm⟩

theorem eq_zero45 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : fn118 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [eq456 hl]
    · rw [eq_basisVec_one_add hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem mapEq {P : (LabelledNetwork Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.singleOneTheoremImpEq l.1).tor p D t)) (i : ι) : P (mapEqGtEqZero X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem singleOne_commuteAux_mapEq_one (a D : ℕ) (i : ι) : (X.singleOneTheoremImpEq a).CommuteAuxDef (mapEqGtEqZero X 𝔞 D i).1 :=
  mapEq X (P := fun u => (X.singleOneTheoremImpEq a).CommuteAuxDef u.1) (fun _ => Commute.one_right _) (fun _ _ => Struct66.CommuteAuxDef.mul)
    (fun _ _ _ => X.toLp_commuteAux_toLp_aux _ _ _) i

theorem commute_invFun_zero_basisVec {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (invFunEqSub 0 (basisVec a))) (eqMapEndOne (mapEqGtEqZero X 𝔞 D i)) := by
  refine mapEq X (P := fun u => Commute (X.a (invFunEqSub 0 (basisVec a))) (eqMapEndOne u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commute_eqMap_toLp_tor X (eqEq_invFun fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem existsAt_singleOne_zero_rhs (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : ExistsAtTopNamespace (X.singleOneTheoremImpEq 0) p (rhs X 𝔞) :=
  (existsAt_singleOne_eq_gt X (v := fun i => basisVec 0 + fn118 m 𝔞 i)
    (((range_finite 𝔞).image (basisVec 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [eq_zero45 h0]).twistBy fun D i => singleOne_commuteAux_mapEq_one X 0 D i

theorem rhs_eq_rhs2 (h : 𝔞.Perm arg29) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X arg29 D i := by
  have fn94 : fn118 m 𝔞 i = fn118 m arg29 i := (h.map _).sum_eq
  have ht : mapEqGtEqZero X 𝔞 D i = mapEqGtEqZero X arg29 D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.toLp_commuteAux_toLp_aux _ _ _ _)
  rw [rhs, rhs, fn94, ht]

theorem existsAt_eq_gt_zero (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    ExistsAtTopDiv p (fun D i => X.fn231 0 (basisVec l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h6 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine existsAt (fun i => l.2 i = 0) (ExistsAtTopDiv.aux409 fun D i => ?_) ?_
  · rw [rhs, rhs, mapEq_eq_mapEq2 X i.2, eq456 i.2, i.2, X.zero_eq_one6, one_smul]
  · have S := aux29 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => mapEqGtEqZero X 𝔞 D i) (v := fun i => fn118 m 𝔞 i)
      ((range_finite 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => eq_zero45 h6 _)
      (fun i => eq_zero45 ha _) (fun D i => singleOne_commuteAux_mapEq_one X _ D _) (fun D i => singleOne_commuteAux_mapEq_one X _ D _)
      fun D i => commute_invFun_zero_basisVec X h6 ha D _
    refine (ExistsAtTopDiv.aux409 fun D i => ?_).trans (S.trans (ExistsAtTopDiv.aux409 fun D i => ?_))
    · rw [ActSysActionStruct.fn231, dite_eq_right i.2, rhs]
    · rw [rhs, mapEq_eq_singleOne_one X i.2, eq_basisVec_one_add i.2]
end Right

end CoreLib.JetTheory.NSAddLapplyMem
