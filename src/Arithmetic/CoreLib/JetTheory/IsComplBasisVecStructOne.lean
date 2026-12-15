module

public import Arithmetic.CoreLib.JetTheory.SingleOneTheoremImpEq
public import Arithmetic.CoreLib.JetTheory.AtTop

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory.NSAddMulLe
open CoreLib.ModP

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem eq130 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem eq128 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : Struct50 p m} {a : ℕ}

theorem eq_span_zMod_pow {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have field49 : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ field49, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem eq_addMul {v : VecPow p m} (h : N ≤ fn287 v) : ∃ j ≤ m + 1, N = addMul v j := by
  obtain ⟨i, hi, e⟩ := eq_span_zMod_pow (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, addMul,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem addMul_le (v : VecPow p m) (j : ℕ) : addMul v j ≤ fn287 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjoint_addMul_addMul {g : fn85 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (addMul (ModP.absEqGt g l) j) :=
  (isCompl_span_absEq g l).disjoint.symm.mono h (addMul_le _ j)

theorem le178 (g : fn85 p m) {l l' : ℕ} (h : l' ≠ l) : fn287 (ModP.absEqGt g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem isCompl_basisVec_struct_one (a : ℕ) : IsCompl (fn287 (basisVec a) : Struct50 p m) (hyp 1 a) := isCompl_span_absEq 1 a

theorem map_subLsingle_eq_basisVec (B : Struct50 p m) (a : ℕ) : B.map (subLsingleComp a) = (B ⊔ fn287 (basisVec a)) ⊓ hyp 1 a := by
  have h6 : ∀ v : VecPow p m, subLsingleComp a v = v - v a • basisVec a := fun v => by simp [subLsingleComp]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • basisVec a ∈ (fn287 (basisVec a) : Struct50 p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, mem_one_iff_eq_zero]
  constructor
  · rintro ⟨v, fn94, rfl⟩
    rw [h6]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left fn94) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, fn94, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, fn94, by rw [h6, hr, neg_smul, sub_eq_add_neg]⟩

theorem pred_single (h : N ≤ hyp 1 a) (h' : N' ≤ fn287 (basisVec a)) (c : ℤ) : Pred35 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v fn94 => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact mem_one_iff_eq_zero.1 (h fn94)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem andLe_one_basisVec_struct {l : ℕ} (h : l ≠ a) : AndLeOr 1 a (fn287 (basisVec l) : Struct50 p m) ∧ AndLeOr 1 a (hyp 1 l : Struct50 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, le178 1 h⟩, .inr ⟨atTop4 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end CoreLib.JetTheory.NSAddMulLe
