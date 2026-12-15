module

public import Arithmetic.CoreLib.ModP.PermutePairedEqPaired

@[expose] public section

noncomputable section
namespace CoreLib.ModP.NSOneAndImp

variable {Γ Δ Θ : Type}

theorem existsImp_and_disjoint_union (I₁ A : Finset CoordIdx) : ∃ (σ : ℕ → Ren) (J : ℕ → Finset CoordIdx),
    (∀ i, ExistsImpPerm (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J aux55 aux65 using disjoint_union_and_existsImp I₁
  let used : ℕ → Finset CoordIdx := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((aux55 (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => aux65 _, fun i => ?_, fun i i' h => ?_⟩
  · exact (aux55 (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem prOf_eq_prOf2 {A B : Omega → Prop} (h : ∀ ω, A ω ↔ B ω) : prOf A = prOf B :=
  congrArg prOf (funext fun ω => propext (h ω))

private theorem prOf_eq_zero4 {A : Omega → Prop} (h : ∀ ω, ¬A ω) : prOf A = 0 := by
  rw [prOf_eq_prOf2 (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [prOf]

theorem locAnd_paired2 {V : Omega → Θ} {Z : Omega → Γ} {W : Omega → Δ} (h : Indep W V) (eqGt5 : FactorsThru Z V) :
    LocAndLoc V (paired Z W) Z := by
  have l2 : Loc Z := h.2.1.aux405 eqGt5
  refine ⟨h.2.1, l2.paired h.1, l2, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := paired V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (eqGt5 _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) eqGt5).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [prOf_eq_prOf2 (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      prOf_eq_prOf2 (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(paired Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [prOf_eq_zero4 none, prOf_eq_zero4 fun ω h => none ω h.2, zero_mul, mul_zero]

theorem locAnd_eq_gt {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') : LocAndLoc Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [prOf] using h.2.2 c z⟩

def fn152 (Z : Omega → Γ) (W : ℕ → Omega → Δ) (i N : ℕ) : Omega → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  paired Z fun ω l => W l ω

theorem factorsThru_paired2 {Z : Omega → Γ} {W : ℕ → Omega → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    FactorsThru (paired Z (W j)) (fn152 Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem indep3 {Z : Omega → Γ} {W : ℕ → Omega → Δ} (h : ∀ i, Indep (W i) (paired Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (fn152 Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (paired (W i) (fn152 Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.eq520 ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end CoreLib.ModP.NSOneAndImp
