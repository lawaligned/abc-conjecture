module
public import Support.NSAux.NSEqGtEq.TruncateAddOnePowEqTruncateAdd
public import Support.NSAux.NSActOnMem.ActOnMemSupportedAbs

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

namespace NSFn6
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def mulSub (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (oneEqAnd p i0 v : ℤ) - ∑ i, (e i : ℤ) * (field7 i v : ℤ)

theorem weight_mulSub_eq_weight (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (mulSub p e i0) a =
      (Finsupp.weight (oneEqAnd p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (field7 i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, mulSub, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem mulSub_zero_eq_sub (e : Fin n → ℕ) (i0 i : Fin n) : mulSub p e i0 (i, 0) = -(e i : ℤ) := by
  simp [mulSub, oneEqAnd, field7]

theorem mulSub_eq_oneEq (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (fn94 : v.2 ≠ 0) :
    mulSub p e i0 v = (oneEqAnd p i0 v : ℤ) := by
  have : ∀ i : Fin n, field7 i v = 0 := fun i => by
    simp only [field7]; rw [if_neg]; rintro rfl; exact fn94 rfl
  simp [mulSub, this]

theorem fn68 {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : RFiltration K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : Struct26 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (eqGt5 : LeCoeffMemMulPow Φ 0 m Z) (h6 : Z.coeff 0 = τ) (hS : ∀ i, LeCoeffMemMulPow Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, LeCoeffMemMulPow Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (actOn (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, h8, x2⟩ := zero_mem_sub_and hΦ he hE eqGt5 h6 hS hS0 hη
  rw [eq152 hP.supp (z' := actOn (B' b) (fn282 p e i0 y))
    (fun i => truncate_actOn_eq_truncate (B' b) (z := fun i => Z ^ e i * S i + η i) x2 i)]
  set Q := ev k (actOn (B' b) (fn282 p e i0 (X : V n → MvPolynomial (V n) k))) P with h9
  have h1 : ev k (actOn (B' b) (fn282 p e i0 y)) P = aeval y Q := by
    rw [h9, eq_map_ringHom]
    congr 2
    funext i
    rw [map_ringHom_actOn_eq]
    congr 2
    funext i'
    rw [map_eq_map3]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    actOn_mem_supported_abs (fun i => imp_mvPolynomial_coeff_mem m e i0 i) (B' b) hP.supp
  refine RFiltration.aeval_mem3 Φ hΦ.mono hk (mulSub p e i0) y _ Q ?_ ?_
  · intro v fn94
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) fn94
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [mulSub_zero_eq_sub]; exact hy0 i
    · rw [mulSub_eq_oneEq e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact h8 i j hj hvm
  · intro a ha
    rw [weight_mulSub_eq_weight]
    have h10 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (field7 i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have h11 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (field7 i) a : ℤ) := by
      exact_mod_cast hlo
    have h14 : (Finsupp.weight (oneEqAnd p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast h10
    rw [Nat.cast_sub hM]
    linarith

end NSFn6

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end NSAux32
