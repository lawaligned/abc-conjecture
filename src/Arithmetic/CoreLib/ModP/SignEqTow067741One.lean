module

public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.ModP.CarrierEqAbsStabMulMem

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
open LatticeSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem eq_zero10 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure SignEqOne (G : ImpIdemMulEqNe M) (ε : ℤ) (U : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (u : K → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  fn170 : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem ImpIdem.signEq_tow067741_one (S : ImpIdem M) : SignEqOne S.toImpIdemMulEqNe 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.mulEqMul]
  fn170 α i l := by rw [one_mul, S.mulAddEq]
  off α i j h := S.ltImpMulEqZero α i j (by omega)
  add := S.addEqMul3

theorem ImpIdem.signEq_tow067741_sub_one (S : ImpIdem M) : SignEqOne S.toImpIdemMulEqNe (-1) S.V S.v where
  sign := .inr rfl
  zero := S.zeroEqOne2
  deg i l := by simpa using S.addMulEqMul (i + -1 * l) l
  fn170 α i l := by simpa using S.addMulEq α (i + -1 * l) l
  off α i j h := S.ltImpMul α i j (by omega)
  add := S.addEqMul2

namespace SignEqOne
variable {G : ImpIdemMulEqNe M} {ε : ℤ} {U : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {u : K → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : SignEqOne G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | h6
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg h6]
    rcases h.sign with rfl | rfl <;> ring

theorem fn264 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.fn170 α i 0

theorem zero_eq6 : u 0 = 1 := by
  refine G.eq336 fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.neImpImp i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.fn264, G.idem]
    · rw [h.fn170, zero_pow l.succ_ne_zero, zero_smul, G.neImpImp]
      rcases h.sign with rfl | rfl <;> omega

def twistBy (α : K) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.zero_eq6]
  inv_val := by rw [← h.add, neg_add_cancel, h.zero_eq6]

theorem twistBy_add_eq_twistBy_mul_twistBy (α β : K) : h.twistBy (α + β) = h.twistBy α * h.twistBy β := Units.ext (h.add α β)

theorem twistBy_zero_eq_one : h.twistBy 0 = 1 := Units.ext h.zero_eq6

theorem twistBy_sub_eq_twistBy (α : K) : h.twistBy (-α) = (h.twistBy α)⁻¹ := Units.ext rfl

theorem aux_mul_eq_mul_aux {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.aux43 τ * u (α * t) = u α * G.aux43 τ := by
  refine G.eq336 fun i j => ?_
  rw [G.mul_aux_mul_eq_smul_mul, G.mul_aux_mul_eq]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.fn170, h.fn170, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem fn26 {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.stab3 (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.trivObj T
  · rw [h.fn170]
    exact ((hU l).mul (hπ _)).smul _

theorem mul_add_mul_eq (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.mul_eq_sum_mem ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.fn170, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.fn170, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.eq309 fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := eq_zero10 (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.mul_add_mul_eq α 1 i (l + m)
    rw [← h.add, h.fn170, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem iSup_mapEnd_one_mapEnd (s : Set ℤ) :
    ⨆ i, ((G.fn237 s).mapEnd (u 1)).mapEnd (G.π i) = ⨆ l ∈ s, ⨆ m, mapEndTopDef (U m * G.π l) := by
  simp only [← Sub.mapEnd_mul_eq_mapEnd]
  simp only [G.mapEnd_eq_iSup_mem]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, mapEnd_zero_carrierEq_eq]
      exact bot_le
    · rw [h.fn170]
      exact (mapEnd_smul_le_mapEnd2 _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => mapEndTopDef (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.fn170, one_pow, one_smul]

theorem stab_iSup_mem_iSup [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, mapEndTopDef (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, mapEndTopDef (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, mapEndTopDef (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, mapEndTopDef (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => mapEndTopDef (U m * G.π l)) m)
  simp only [Stab, FinSystem.iSup_sub_mapEnd_eq, ← mapEnd_mul_eq_mapEnd2]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.mul_eq_zero5]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, mapEnd_zero_carrierEq_eq]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (mapEnd_smul_le_mapEnd2 _ _).trans (le l hl _)
end SignEqOne
end CoreLib.ModP
