module

public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.ProjLine.AntiAntitoneEqGtStep
public import Arithmetic.CoreLib.ModP.LtLtEqISupSub

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSAntiAntitoneMap
open ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

structure AntiAntitoneMapEnd (G : ImpIdemMulEqNe M) (P : ℤ → M.Sub Unit) (u w : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop where
  anti : Antitone P
  mulAdd_sub_one : ∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.iSupGeDef i).mapEnd u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  ltImpMul2 : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def sumMemAntidiagonal (G : ImpIdemMulEqNe M) (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (n : ℕ) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.aux43 (mulAddModP K (-1) 0 p.1) * u * G.aux43 (mulAddModP K 1 0 p.2)

variable {G : ImpIdemMulEqNe M} {P : ℤ → M.Sub Unit} {u w : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem mul_sumMem_mul_eq_sub_smul_mul (n : ℕ) (a b : ℤ) :
    G.π a * sumMemAntidiagonal G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [sumMemAntidiagonal, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [mul_aux_mul_aux, mulAddModP, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace AntiAntitoneMapEnd
variable (h : AntiAntitoneMapEnd G P u w)
include h

theorem mul_sumMem_mul_eq (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * sumMemAntidiagonal G u n * G.π b = 0 := by
  rw [mul_sumMem_mul_eq_sub_smul_mul]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem iSup_mapEnd_mul_sumMem (n : ℕ) (j : ℤ) : (G.iSupGeDef j).mapEnd (w * sumMemAntidiagonal G u n) ≤ G.iSupGeDef (j - n) := by
  have le : (G.iSupGeDef j).mapEnd (sumMemAntidiagonal G u n) ≤ P (j - n) := LatticeSystem.Sub.mapEnd_sum_mem_le fun p hp => by
    rw [LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]
    refine (LatticeSystem.Sub.mapEnd_le_mapEnd _ ((LatticeSystem.Sub.mapEnd_le_mapEnd _ (stab_iSup G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.mulAdd_sub_one p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]
  refine (LatticeSystem.Sub.mapEnd_le_mapEnd w le).trans ?_
  rw [← h.flag, ← LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, h.inv_mul, LatticeSystem.Sub.mapEnd_one_eq]

theorem mul_sumMem_mul_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * sumMemAntidiagonal G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine mul_eq_zero8 G ?_ hab
    rw [mapEnd_mul_eq_mapEnd2]
    exact (LatticeSystem.Sub.mapEnd_le_mapEnd _ (G.mapEnd_le_iSup2 le_rfl)).trans (h.iSup_mapEnd_mul_sumMem n b)
  · rw [mul_assoc, ← mul_assoc]
    refine mul_eq_zero12 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.ltImpMul2 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.mul_sumMem_mul_eq n (hab.trans_le hd), mul_zero]

theorem mul_mul_eq_mul (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have h6 : ∀ c, G.π c * sumMemAntidiagonal G u n * G.π b = G.π c * u * G.π (b - n) * (w * sumMemAntidiagonal G u n * G.π b) := fun c => by
    rw [← mul_eq_mul10 G (b - n) fun d hd => by rw [mul_assoc, h.mul_sumMem_mul_eq_zero n hd, mul_zero]]
    calc G.π c * sumMemAntidiagonal G u n * G.π b = G.π c * (u * w) * sumMemAntidiagonal G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := h6 (b - n)
  rw [h.diag, mul_sumMem_mul_eq_sub_smul_mul, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← mul_sumMem_mul_eq_sub_smul_mul, h6, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem aux112 (α : K) : ∃ f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.neImpImp a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.neImpImp a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.aux43 (fun i => α ^ (-i)) * u * G.aux43 fun i => α ^ i, fun a b => ?_⟩
    rw [mul_aux_mul_aux]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem add_eq {f : K → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine eq336 G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, mul_eq_zero12 G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [mul_eq_sum_mem G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.mul_mul_eq_mul n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end AntiAntitoneMapEnd

structure Zero2 (G : ImpIdemMulEqNe M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (u : K → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.iSupGeDef i).mapEnd (u 1) = P i
  fn26 : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, Pred54 (P i) (G.ltLt i) T) → ∀ l, Stab (U l) T

theorem zero13 (G : ImpIdemMulEqNe M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.ltLt i))
    (k : ∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, Zero2 G P U u := by
  obtain ⟨G', ge, lt⟩ := eq_and G anti c
  obtain ⟨u, hu⟩ := G.eq_eq_eq G'.π
  obtain ⟨w, hw⟩ := G'.eq_eq_eq G.π
  have h : AntiAntitoneMapEnd G P u w := ⟨anti, k, fun i => (iSup_mapEnd_eq_iSup lt hu i).trans (ge i),
    mul_eq_one (fun i => (lt i).symm) hw hu, mul_eq_one lt hu hw, fun _ _ => mul_eq_zero7 lt hu,
    fun _ _ => mul_eq_zero3 lt hw, mul_eq8 lt hu⟩
  choose f hf using h.aux112
  choose U hU using fun l : ℕ => G.eq_eq_eq fun j => G.π (j - l) * u
  refine ⟨U, f, G.eq309 fun j => ?_, fun i l => G.eq309 fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.add_eq hf, fun i => ?_, fun T hT hP l => G.stab fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.neImpImp _ _ hj, G.neImpImp i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, eq336 G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stab_iff_eq_iSup T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end CoreLib.ModP.NSAntiAntitoneMap
