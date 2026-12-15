module
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2

@[expose] public section
noncomputable section
namespace CoreLib.JetTheory.NSBaerZMod
open ModP
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : Omega → A}

theorem prOf_eq_gt_sub (hT : IsUniform T) (K : AddSubgroup A) (x : A) : prOf (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have isUniform := hT.comp (cardDiv2 (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← isUniform.2 (QuotientAddGroup.mk' K x)]
  exact NSImpFinSize.prOf_eq_prOf2 fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem index_mul_index_eq (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem locAnd_comp (hT : IsUniform T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (h6 : e.ker = f.ker ⊔ f'.ker) :
    LocAndLoc (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have h8 : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (h6 ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have h9 : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (h6 ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : prOf (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← prOf_eq_gt_sub hT _ x]
      refine NSImpFinSize.prOf_eq_prOf2 fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (h8 h)
    have h₂ : prOf (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← prOf_eq_gt_sub hT _ x, ← h6]
      exact NSImpFinSize.prOf_eq_prOf2 fun ω => e.sub_mem_ker_iff.symm
    have h₃ : prOf (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← prOf_eq_gt_sub hT _ x]
      exact NSImpFinSize.prOf_eq_prOf2 fun ω => (and_iff_left_of_imp h8).trans f.sub_mem_ker_iff.symm
    have h₄ : prOf (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← prOf_eq_gt_sub hT _ x]
      exact NSImpFinSize.prOf_eq_prOf2 fun ω => (and_iff_left_of_imp h9).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      index_mul_index_eq]
  ·
    rw [NSImpFinSize.prOf_eq_zero fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (NSImpFinSize.prOf_eq_zero h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (NSImpFinSize.prOf_eq_zero h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (h6 ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (h8 hf).trans ht⟩

end CoreLib.JetTheory.NSBaerZMod
