module

public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSAbsPrOf

variable {Γ Δ Θ : Type}

theorem zero_le_prOf2 (A : Omega → Prop) : 0 ≤ prOf A := measureReal_nonneg
theorem prOf_le_one2 (A : Omega → Prop) : prOf A ≤ 1 := measureReal_le_one
theorem prOf_le_prOf {A B : Omega → Prop} (h : ∀ ω, A ω → B ω) : prOf A ≤ prOf B := measureReal_mono h
theorem prOf_eq_prOf2 {A B : Omega → Prop} (h : ∀ ω, A ω ↔ B ω) : prOf A = prOf B := congrArg prOf (funext fun ω => propext (h ω))
theorem prOf_eq_zero4 {A : Omega → Prop} (h : ∀ ω, ¬A ω) : prOf A = 0 := by
  rw [prOf, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prOf_eq_gt_true : prOf (fun _ => True) = 1 := by simp [prOf]
theorem prOf_eq_gt_not_le {A B : Omega → Prop} {τ : ℝ} (hB : prOf (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    prOf (fun ω => ¬A ω) ≤ τ := (prOf_le_prOf fun ω => mt (h ω)).trans hB
theorem prOf_le_prOf_add_prOf {A B C : Omega → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : prOf A ≤ prOf B + prOf C :=
  calc prOf A ≤ prOf fun ω => B ω ∨ C ω := prOf_le_prOf fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ prOf B + prOf C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem prOf_eq_gt_le (Z Z' : Omega → Γ) (P : Γ → Prop) :
    prOf (fun ω => P (Z ω)) ≤ prOf (fun ω => P (Z' ω)) + prOf fun ω => Z ω ≠ Z' ω :=
  prOf_le_prOf_add_prOf fun _ h h' => not_not.1 h' ▸ h
theorem aux278 (Z Z' : Omega → Γ) (P : Γ → Prop) :
    |prOf (fun ω => P (Z ω)) - prOf fun ω => P (Z' ω)| ≤ prOf fun ω => Z ω ≠ Z' ω := by
  have h := prOf_eq_gt_le Z' Z P
  rw [prOf_eq_prOf2 (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [prOf_eq_gt_le Z Z' P], by linarith⟩

theorem loc_eq_gt2 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.paired h').comp fun c => f c.1 c.2
theorem loc_omega_eq_gt (c : Γ) : Loc fun _ : Omega => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurableSet_abs {A : Omega → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem prOf_eq_prOf_eq (A : Omega → Prop) {B : Omega → Prop} (hB : Loc B) :
    prOf A = prOf (fun ω => A ω ∧ B ω) + prOf fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurableSet_abs hB)).symm
theorem prOf_eq_sum_mem {A : Omega → Prop} {W : Omega → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    prOf A = ∑ w ∈ s, prOf fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [prOf, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ h6 => Set.disjoint_left.2 fun ω h h' => h6 (h.2.symm.trans h'.2)
  · exact fun w _ => measurableSet_abs (loc_eq_gt2 hA hW fun a b => a ∧ b = w)
theorem and10 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CoordIdx, DependsOn Z (I : Set CoordIdx) ∧ DependsOn Z' (I : Set CoordIdx) :=
  let ⟨I, hI⟩ := h.paired h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem indep_eq_gt2 {Z : Omega → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, loc_omega_eq_gt _, fun _ _ => by simp [prOf]⟩
theorem indep7 {Z : Omega → Γ} {Z' : Omega → Δ} {Y : Omega → Θ} (h : Indep Z Z') (hY : FactorsThru Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem indep4 {Z : Omega → Γ} {Z' : Omega → Δ} {Y : Omega → Θ} (h : Indep Z Z') (hY : FactorsThru Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem prOf_eq_gt_and2 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    prOf (fun ω => P (Z ω) ∧ Z' ω = z) = prOf (fun ω => P (Z ω)) * prOf fun ω => Z' ω = z := by
  simpa using (indep7 h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem prOf_eq_gt_eq_prOf_eq_gt [Fintype Γ] {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    prOf (fun ω => P (Z ω) (E ω)) = 𝔼 c, prOf fun ω => P (Z ω) c := by
  rw [prOf_eq_sum_mem (loc_eq_gt2 h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prOf_eq_prOf2 (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    prOf_eq_gt_and2 h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem prOf_eq_gt_eq_one_zero [Fintype Γ] {E : Omega → Γ} (hE : IsUniform E) (P : Γ → Prop) :
    prOf (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [prOf_eq_gt_eq_prOf_eq_gt hE (indep_eq_gt2 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [prOf, hc]
open Classical in
theorem prOf_eq_gt_le_div_card [Fintype Γ] {E : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    prOf (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.range_finite2.toFinset := fun ω => by simp
  have h8 := prOf_eq_sum_mem (loc_omega_eq_gt True) h.2.1 hs
  rw [prOf_eq_gt_true] at h8
  rw [prOf_eq_sum_mem (loc_eq_gt2 h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), h8, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨h9, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [prOf_eq_prOf2 (B := fun ω => P (Z h9) (E ω) ∧ Z ω = Z h9) fun ω => and_congr_left fun e => by rw [e],
    prOf_eq_gt_and2 h, prOf_eq_gt_eq_one_zero hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact zero_le_prOf2 _
  · exact hm h9

open Classical in
theorem permute_eq_and_prOf {Z : Omega → Δ} {V V' : Omega → Γ} (eqGt5 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), prOf (fun ω => (Z ω, V ω) ∈ A) - prOf (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : Ren, permute k Z = Z ∧ prOf (fun ω => permute k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := and10 (eqGt5.paired hV) (eqGt5.paired hV')
  obtain ⟨g, -, hg⟩ := renaming_one_and_prOf hI hI' h
  obtain ⟨good, h8⟩ : ∃ good : Omega → Prop, good = fun ω => permute g (paired Z V) ω = paired Z V' ω := ⟨_, rfl⟩
  have l2 : Loc good := h8 ▸ loc_eq_gt2 ((eqGt5.paired hV).permute g) (eqGt5.paired hV') Eq
  set x2 : Omega → Prop := permute g⁻¹ good
  have l3 : Loc x2 := l2.permute g⁻¹
  have move : ∀ P : Δ × Γ → Prop, prOf (fun ω => P (Z ω, V' ω) ∧ good ω) = prOf fun ω => P (Z ω, V ω) ∧ x2 ω := by
    intro P
    rw [← prOf_permute_eq_prOf g⁻¹ (loc_eq_gt2 (eqGt5.paired hV') l2 fun c b => P c ∧ b)]
    refine prOf_eq_prOf2 fun ω => and_congr_left fun e => ?_
    have e' : paired Z V (g.1.symm (g.1 ω)) = paired Z V' (g.1 ω) := by
      rw [h8] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : EqGt (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if x2 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := prOf_eq_prOf_eq (fun ω => Z ω = z) l2
      have h₂ := prOf_eq_prOf_eq (fun ω => Z ω = z) l3
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (loc_eq_gt2 (eqGt5.paired hV') l2 fun c b => (c.1, if b then some c.2 else none))
    (loc_eq_gt2 (eqGt5.paired hV) l3 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have h9 : prOf (fun ω => ¬x2 ω) ≤ τ := (prOf_permute_eq_prOf g⁻¹ (l2.comp Not)).trans_le (h8 ▸ hg)
  refine prOf_eq_gt_not_le h9 fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show x2 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem and_and3 [Fintype Γ] [Nonempty Γ] {Z : Omega → Δ} {V : Omega → Γ} (eqGt5 : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), prOf (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, prOf fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : Omega → Γ, IsUniform E ∧ Indep E Z ∧ prOf (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := isUniform_and_indep_of_exists_omega Γ eqGt5
  obtain ⟨k, hk, hτ⟩ := permute_eq_and_prOf eqGt5 hV hE.1 (τ := τ) fun A => by
    rw [prOf_eq_gt_eq_prOf_eq_gt hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨permute k E, hE.permute k, hk ▸ hi.permute k, hτ⟩

theorem isUniform_and_indep_and [Fintype Γ] [Nonempty Γ] {L L' : Omega → Δ} {V E : Omega → Γ} (hL : Loc L) (hV : Loc V)
    (hE : IsUniform E) (hi : Indep E L') : ∃ E' : Omega → Γ, IsUniform E' ∧ Indep E' L ∧
      prOf (fun ω => E' ω ≠ V ω) ≤ prOf (fun ω => E ω ≠ V ω) + 2 * prOf fun ω => L ω ≠ L' ω := by
  refine and_and3 hL hV fun A => ?_
  have h₁ : prOf (fun ω => (L ω, V ω) ∈ A) ≤ prOf (fun ω => (L' ω, V ω) ∈ A) + prOf fun ω => L ω ≠ L' ω :=
    prOf_le_prOf_add_prOf fun _ h h' => not_not.1 h' ▸ h
  have h₂ : prOf (fun ω => (L' ω, V ω) ∈ A) ≤ prOf (fun ω => (L' ω, E ω) ∈ A) + prOf fun ω => E ω ≠ V ω :=
    prOf_le_prOf_add_prOf fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, prOf fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((prOf fun ω => (L ω, c) ∈ A) + prOf fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => prOf_le_prOf_add_prOf fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [prOf_eq_gt_eq_prOf_eq_gt hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem disjoint_and_isUniform_and_indep_and_prOf [Fintype Γ] {Z : Omega → Δ} {V E₀ : Omega → Γ} (hV : Loc V) (h₀ : IsUniform E₀) (hi : Indep E₀ Z)
    (I : Finset CoordIdx) : ∃ (E : Omega → Γ) (U : Finset CoordIdx), Disjoint I U ∧ IsUniform E ∧ Indep E Z ∧
      prOf (fun ω => E ω ≠ V ω) ≤ prOf (fun ω => E₀ ω ≠ V ω) ∧ FactorsThru E (paired (paired Z V) (coordsOn U)) := by
  have hW := hi.2.1.paired hV
  have hc : LocAndLoc (paired Z V) E₀ (paired Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | h6
    · rw [prOf_eq_prOf2 (B := fun ω => E₀ ω = z ∧ paired Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [prOf_eq_zero4 fun ω h => h6 (h.1.symm.trans h.2.2),
        prOf_eq_zero4 (A := fun ω => paired Z V ω = c ∧ paired Z V ω = e) fun ω h => h6 (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.permute_eq5 (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have eqGt5 : permute g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have h8 : permute g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨permute g E₀, U, hU.mono_left Finset.subset_union_left, h₀.permute g, eqGt5 ▸ hi.permute g, ?_, hf⟩
  rw [← prOf_permute_eq_prOf g (loc_eq_gt2 h₀.1 hV Ne)]
  exact prOf_le_prOf fun ω h e => h (e.trans (congrFun h8 ω))

end CoreLib.ModP.NSAbsPrOf
