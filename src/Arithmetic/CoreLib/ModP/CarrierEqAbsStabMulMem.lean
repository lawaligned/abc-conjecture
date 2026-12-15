module

public import Arithmetic.CoreLib.ModP.ISupGeDef

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
open LatticeSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem mapEnd_smul_le_mapEnd2 (c : K) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : mapEndTopDef (c • f) ≤ mapEndTopDef f := Sub.mapEnd_smul_le_mapEnd c f ⊤

theorem mapEnd_zero_carrierEq_eq : mapEndTopDef (0 : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') = ⊥ := Sub.mapEnd_zero_eq_bot ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Stab f ⊤ := le_top

theorem bot_bot (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Stab f ⊥ := (Sub.bot_sub_mapEnd_eq f).le

theorem mapEnd_one_eq2 {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} (h : Stab u.1 S) : S.mapEnd u.1 = S :=
  FinSystem.eq282 h (dimOf_eq_mapEnd_one u S).ge

theorem inv2 {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.mapEnd_one_eq2]
  rw [← Sub.mapEnd_mul_eq_mapEnd, Units.inv_mul, Sub.mapEnd_one_eq]
end Stab

def carrierEqAbsStabMul_mem' (S : M.Sub Unit) : Subalgebra K M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one_one S).smul c

namespace ImpIdemMulEqNe
variable (G : ImpIdemMulEqNe M) {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem eq336 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.eq220 fun a => G.eq309 (h a)

theorem mul_aux_mul_eq_smul_mul (φ : ℤ → K) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (a b : ℤ) :
    G.π a * (G.aux43 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.mul_aux_eq_smul, smul_mul_assoc, smul_mul_assoc]

theorem mul_aux_mul_eq (φ : ℤ → K) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (a b : ℤ) :
    G.π a * (f * G.aux43 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.aux_mul_eq_smul, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem mul_eq_sum_mem (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.aux43 χ := G.eq309 fun m => by rw [mul_assoc, G.aux_mul_eq_smul, mul_smul_comm, hχ]
  have h₂ : G.aux43 χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.eq220 fun k => by
    simp only [← mul_assoc, G.mul_aux_eq_smul, Finset.mul_sum, mul_smul_comm, G.mul_eq_zero5, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.aux43 χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem mul_eq_mul6 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.eq336 fun a c => ?_
  rw [mul_assoc, mul_assoc, G.mul_eq_zero5, ← mul_assoc (G.π a) (G.π (σ b)), G.mul_eq_zero5]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def fn237 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, mapEndTopDef (G.π l)

theorem iSup_eq_ici (i : ℤ) : G.iSupGeDef i = G.fn237 (Set.Ici i) := rfl

theorem ltLt_eq_iio (i : ℤ) : G.ltLt i = G.fn237 (Set.Iio i) := rfl

theorem mapEnd_eq_iSup_mem (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (s : Set ℤ) : (G.fn237 s).mapEnd f = ⨆ l ∈ s, mapEndTopDef (f * G.π l) := by
  simp only [fn237, FinSystem.iSup_sub_mapEnd_eq, mapEnd_mul_eq_mapEnd2]

theorem mapEnd_le3 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : mapEndTopDef (G.π l) ≤ G.fn237 s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => mapEndTopDef (G.π l)) l h

theorem mapEnd_le_iff_not_mem_mul_eq_zero {s : Set ℤ} : mapEndTopDef f ≤ G.fn237 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have fn170 : ∀ a, G.π a * (G.prOf s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, prOf, G.mul_aux_eq_smul, smul_mul_assoc]
  rw [fn237, ← G.mapEnd_prOf_eq, mapEnd_le_mapEnd_iff (G.prOf_mul_prOf_eq_prOf s)]
  refine ⟨fun h a ha => ?_, fun h => G.eq220 fun a => ?_⟩
  · rw [← h, fn170, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [fn170, ha, h a]

theorem mapEnd_le_iff_not_mem {s t : Set ℤ} :
    (G.fn237 s).mapEnd f ≤ G.fn237 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.mapEnd_eq_iSup_mem, iSup_le_iff, G.mapEnd_le_iff_not_mem_mul_eq_zero, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem iSup_mapEnd_le_iSup {i j : ℤ} :
    (G.iSupGeDef i).mapEnd f ≤ G.iSupGeDef j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [iSup_eq_ici, mapEnd_le_iff_not_mem, Set.mem_Ici, not_le, ge_iff_le]

theorem ltLt_mapEnd_le_ltLt {i j : ℤ} :
    (G.ltLt i).mapEnd f ≤ G.ltLt j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [ltLt_eq_iio, mapEnd_le_iff_not_mem, Set.mem_Iio, not_lt, ge_iff_le]

theorem stab_aux (φ : ℤ → K) (s : Set ℤ) : Stab (G.aux43 φ) (G.fn237 s) :=
  G.mapEnd_le_iff_not_mem.2 fun a ha b hb => by
    rw [G.mul_aux_eq_smul, smul_mul_assoc, G.neImpImp a b (by rintro rfl; exact ha hb), smul_zero]

def LeImpMul (g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem leImp_iff_iSup_mapEnd : G.LeImpMul g ↔ ∀ i, (G.iSupGeDef i).mapEnd (g - 1) ≤ G.iSupGeDef (i + 1) := by
  simp only [iSup_mapEnd_le_iSup, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem LeImpMul.fn26 (h : G.LeImpMul g) (i : ℤ) : Stab g (G.iSupGeDef i) :=
  G.iSup_mapEnd_le_iSup.2 fun a ha b hb => by rw [h a b (by omega), G.neImpImp a b (by omega)]

theorem LeImpMul.mul (hf : G.LeImpMul f) (hg : G.LeImpMul g) : G.LeImpMul (f * g) := by
  refine leImp_iff_iSup_mapEnd.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.mapEnd_add_le_mapEnd _ _ _).trans (sup_le ?_ (leImp_iff_iSup_mapEnd.1 hg i))
  rw [Sub.mapEnd_mul_eq_mapEnd]
  exact (Sub.mapEnd_le_mapEnd _ (hg.fn26 i)).trans (leImp_iff_iSup_mapEnd.1 hf i)

theorem LeImpMul.eq_one12 (h : G.LeImpMul g) (h' : ∀ i, Stab g (G.ltLt i)) : g = 1 := by
  refine G.eq336 fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.ltLt_mapEnd_le_ltLt.1 (h' a) a le_rfl b hab, G.neImpImp a b hab.ne']
end ImpIdemMulEqNe
end CoreLib.ModP
