module

public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

noncomputable section
namespace CoreLib.NSImpFinSize2
open NeZeroImp
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def memTheoremMem (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem memTheorem_eq4 {n : α} (hn : n ∈ J) : memTheoremMem J f n = f n := ite_eq_left hn

theorem memTheorem_eq2 {n : α} (hn : n ∉ J ∪ J.image f) : memTheoremMem J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [memTheoremMem, ite_eq_right hn.1, ite_eq_right hn.2]

theorem memTheorem_eq (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    memTheoremMem J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [memTheoremMem, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem involutive_memTheorem (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (memTheoremMem J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [memTheorem_eq4 hn, memTheorem_eq hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [memTheorem_eq hf hd hm, memTheorem_eq4 hm]
  · rw [memTheorem_eq2 hn, memTheorem_eq2 hn]

theorem eq_and_mul_eq {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(involutive_memTheorem hf hd).toPerm, fun n => ?_, Equiv.ext (involutive_memTheorem hf hd),
    fun n hn => memTheorem_eq4 hn, fun n hn => memTheorem_eq2 hn⟩
  change label (memTheoremMem J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [memTheorem_eq4 hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [memTheorem_eq hf hd hm, hl m hm]
  · rw [memTheorem_eq2 hn]

end Swap

section SysAction
variable {N : Type} [Alphabet N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq_size (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n) (n : N) :
    Alphabet.size (σ.symm n) = Alphabet.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem eq273 (ω : Sample N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def eqSymmCast (σ : Equiv.Perm N) (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n) : Equiv.Perm (Sample N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm_eq_size hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (eq273 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (eq273 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n)

theorem eqSymm_eq (ω : Sample N) (n : N) : (eqSymmCast σ hσ ω (σ n) : ℕ) = ω n :=
  eq273 ω (σ.symm_apply_apply n)

theorem eqSymm_symm_eq_eqSymm {a b : Sample N} {n : N} :
    (eqSymmCast σ hσ).symm a n = (eqSymmCast σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem renaming_eqSymm {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (eqSymmCast σ hσ) S := by
  refine ⟨fun ω => offPart_iff_not_mem_eq.2 fun n hn => Fin.ext ?_, fun ω ω' e => ofCoords_iff_mem_eq.2 fun n hn => ?_⟩
  · exact eq273 ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (size_symm_eq_size hσ n)) (ofCoords_iff_mem_eq.1 e _ mem)

theorem ofCoords_move_eqSymm_eq (I : Finset N) : (ofCoords I).move (eqSymmCast σ hσ) = ofCoords (I.image σ) := by
  ext a b
  simp only [move_iff_symm, ofCoords_iff_mem_eq, eqSymm_symm_eq_eqSymm, Finset.forall_mem_image]

theorem offPart_move_eqSymm_eq (I : Finset N) : (offPart I).move (eqSymmCast σ hσ) = offPart (I.image σ) := by
  ext a b
  simp only [move_iff_symm, offPart_iff_not_mem_eq, eqSymm_symm_eq_eqSymm]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end SysAction

instance : Nonempty CoordIdx := ⟨(0, 0)⟩

theorem eq_of_exists_perm (J A : Finset CoordIdx) : ∃ σ : Equiv.Perm CoordIdx, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : CoordIdx → CoordIdx := fun n => (n.1, n.2 + B)
  have aux55 : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : CoordIdx => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, eq571, h6, fix⟩ := eq_and_mul_eq (fun n : CoordIdx => n.1) inj
    (aux55.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr h6
  exact ⟨σ, keep, eq571, image ▸ aux55, image ▸ fix⟩

theorem one_eq_one_and_mem_eq_and (I : Finset CoordIdx) (f : CoordIdx → CoordIdx) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm CoordIdx) (S : Finset CoordIdx), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, eq571, aux55, fix⟩ := eq_of_exists_perm I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm CoordIdx => e n) eq571
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset CoordIdx) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, h8, -, h6, fix'⟩ := eq_and_mul_eq (fun n : CoordIdx => n.1) inj
    (image ▸ (aux55.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (h8 _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, h6 _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end CoreLib.NSImpFinSize2
