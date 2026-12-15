module

public import Arithmetic.CoreLib.ModP.ToInt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

variable {Γ Δ Θ : Type}

theorem zero_le_prOf2 (A : Omega → Prop) : 0 ≤ prOf A := measureReal_nonneg
theorem prOf_le_prOf {A B : Omega → Prop} (h : ∀ ω, A ω → B ω) : prOf A ≤ prOf B := measureReal_mono h
theorem prOf_eq_prOf2 {A B : Omega → Prop} (h : ∀ ω, A ω ↔ B ω) : prOf A = prOf B := congrArg prOf (funext fun ω => propext (h ω))
theorem prOf_eq_zero4 {A : Omega → Prop} (h : ∀ ω, ¬A ω) : prOf A = 0 := by
  rw [prOf, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prOf_le_prOf_add_prOf {A B C : Omega → Prop} {b c : ℝ} (hb : prOf B ≤ b) (hc : prOf C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    prOf A ≤ b + c :=
  calc prOf A ≤ prOf fun ω => B ω ∨ C ω := prOf_le_prOf fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ prOf B + prOf C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem prOf_eq_gt_or {B C : Omega → Prop} {b c : ℝ} (hb : prOf B ≤ b) (hc : prOf C ≤ c) : prOf (fun ω => B ω ∨ C ω) ≤ b + c :=
  prOf_le_prOf_add_prOf hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem prOf_eq_gt_ne2 (Z Z' : Omega → Γ) : prOf (fun ω => Z ω ≠ Z' ω) = prOf fun ω => Z' ω ≠ Z ω := prOf_eq_prOf2 fun _ => ne_comm

macro "tac4" : tactic =>
  `(tactic| (intro ω ω' h; simp only [paired, fn210, toInt, zModDefOmega, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem factorsThru3 (Z : Omega → Γ) : FactorsThru Z Z := fun _ _ h => h
theorem factorsThru_paired3 (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z (paired Z Z') := fun _ _ h => congrArg Prod.fst h
theorem factorsThru_paired (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z' (paired Z Z') := fun _ _ h => congrArg Prod.snd h
theorem factorsThru2 {Z : Omega → Γ} {Z' : Omega → Δ} {Z'' : Omega → Θ} (h : FactorsThru Z Z') (h' : FactorsThru Z' Z'') : FactorsThru Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem factorsThru_paired4 {Z : Omega → Γ} {Z' : Omega → Δ} {Z'' : Omega → Θ} (h : FactorsThru Z Z'') (h' : FactorsThru Z' Z'') :
    FactorsThru (paired Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem eq_of_exists2 [Nonempty Γ] {f : Omega → Γ} {Z : Omega → Δ} (h : FactorsThru f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem factorsThru_toInt2 {q : ℕ} [NeZero q] (X : Omega → ZMod q) : FactorsThru X (toInt X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem indep7 {Z : Omega → Γ} {Z' : Omega → Δ} {Y : Omega → Θ} (h : Indep Z Z') (hY : FactorsThru Y Z) : Indep Y Z' :=
  h.mono hY (factorsThru3 _)
theorem indep4 {Z : Omega → Γ} {Z' : Omega → Δ} {Y : Omega → Θ} (h : Indep Z Z') (hY : FactorsThru Y Z') : Indep Z Y :=
  h.mono (factorsThru3 _) hY
theorem indep_paired {Z₁ : Omega → Γ} {Z₂ : Omega → Δ} {Z₃ : Omega → Θ} (h : Indep Z₁ (paired Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (paired Z₁ Z₂) := (h.eq520 h').1.symm
theorem isUniform_paired3 [Fintype Γ] [Fintype Δ] {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform E) (h' : IsUniform E') (hi : Indep E E') :
    IsUniform (paired E E') := isUniform_paired_iff_isUniform.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z)
    (hf : FactorsThru f Z) : IsUniform (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := eq_of_exists2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.eq_gt hE fun z => Equiv.addRight (κ z)
theorem isUniform_eq_gt_sub [Fintype Γ] [AddCommGroup Γ] {E f : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z)
    (hf : FactorsThru f Z) : IsUniform (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem isUniform_and_indep {q : ℕ} [NeZero q] {X : Omega → ZMod q} {V : Omega → ℤ} {Z : Omega → Δ} (hX : IsUniform X) (h : Indep X Z)
    (hV : FactorsThru V Z) : IsUniform (fn210 X V) ∧ Indep (fn210 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem eqGt32 [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : EqGt E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem locAnd_paired {A : Omega → Γ} {B : Omega → Δ} {E : Omega → Θ} (h : Indep B A) (hE : FactorsThru E A) :
    LocAndLoc A (paired B E) E := by
  have lE := h.2.1.aux405 hE
  refine ⟨h.2.1, h.1.paired lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | x2
  · have h₁ := (indep4 h (factorsThru_paired4 (factorsThru3 A) hE)).2.2 b (c, e')
    have h₂ := (indep4 h hE).2.2 b e'
    simp only [paired, Prod.mk.injEq] at h₁ ⊢
    rw [prOf_eq_prOf2 (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      prOf_eq_prOf2 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [paired, Prod.mk.injEq]
    rw [prOf_eq_zero4 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => x2 (h.2.1.2.symm.trans h.2.2),
      prOf_eq_zero4 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => x2 (h.1.2.symm.trans h.2)]
    ring

theorem isUniform_and_indep_paired [Fintype Γ] {A : Omega → Δ} {B : Omega → Θ} {V E₀ : Omega → Γ} (h : Indep A B) (hV : FactorsThru V A)
    (h₀ : IsUniform E₀) : ∃ E : Omega → Γ, IsUniform E ∧ Indep (paired E A) B ∧
      prOf (fun ω => E ω ≠ V ω) ≤ prOf fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.paired h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [prOf]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := disjoint_and_isUniform_and_indep_and_prOf (h.1.aux405 hV) h₀ triv I
  have hT : Indep (coordsOn U) (paired A B) :=
    indep11 (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indep7 (hT.eq520 h).1 (factorsThru_paired4 (factorsThru2 hf ?_) (factorsThru_paired _ _)), hpr⟩
  exact factorsThru_paired4 (factorsThru_paired4 (fun _ _ _ => rfl) (factorsThru2 hV (factorsThru_paired _ _))) (factorsThru_paired3 _ _)

theorem toInt_zMod_eq {q : ℕ} [NeZero q] (X : Omega → ZMod q) (ω : Omega) : ((toInt X ω : ℤ) : ZMod q) = X ω := by simp [toInt]
theorem zero_le_toInt {q : ℕ} (X : Omega → ZMod q) (ω : Omega) : (0 : ℝ) ≤ (toInt X ω : ℝ) := by simp [toInt]
theorem toInt_le {q : ℕ} [NeZero q] (X : Omega → ZMod q) (ω : Omega) : (toInt X ω : ℝ) ≤ q := by
  rw [toInt, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_toInt_abs_le2 {q : ℕ} [NeZero q] (X : Omega → ZMod q) (ω : Omega) : |(toInt X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (zero_le_toInt X ω)]
  exact toInt_le X ω

end CoreLib.ModP.NSLam
