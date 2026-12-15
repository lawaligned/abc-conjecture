module

public import Arithmetic.CoreLib.JetTheory.Fpbar
public import Arithmetic.CoreLib.JetTheory.EqMapRangeMapZero

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAlong
open FinSystem LatticeSystem MvPolynomial

section eqCarrierEq3
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type} (G : Eq6 M ι)

theorem eq_sum_mem_support_sum_mem_support (t : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem eq_zero69 {t : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [eq_sum_mem_support_sum_mem_support G t]
  simp only [h, Finset.sum_const_zero]

theorem mul_ne_zero_and {a b : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {h' h : ι} (h6 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at h6
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h6
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mul_prOf_eq_prOf {t : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.prOf S = G.prOf S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.prOf S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [Eq6.prOf, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.prOf S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Eq6.prOf, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end eqCarrierEq3

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FinSystem.{0} (Fpbar p)} {c : ℕ}
  (w : Zero3 M j c)

abbrev zero3 (l r : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' →ₗ[Fpbar p] M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  LinearMap.mulRight (Fpbar p) r ∘ₗ LinearMap.mulLeft (Fpbar p) l

theorem zero_eq_mul2 (l r a : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : zero3 l r a = l * a * r := rfl

theorem le165 {ε : Jet.WittPt p B (Fpbar p)} {h h' : B → ℕ} (h6 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at h6
  refine h6 (mem49 (N := ⊥) (zero3 (w.G.π h') (w.G.π h)) (x := w.imp9) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def along (I : Jet.Mon (oneAddOne j)) : Jet.Mon (oneAddOne j) →₀ Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  ∑ a ∈ w.imp9.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : Fpbar p)) (w.imp9 a * w.co b)

theorem along_eq_eqEq_add (I : Jet.Mon (oneAddOne j)) (ξ ε : Jet.WittPt p B (Fpbar p)) :
    fn255 ξ (fn255 ε (along w I)) = eqEq9 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [along, map_sum, shift_eq_eqEq_mul, fn219, Jet.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : Jet.Alg (Fpbar p) (oneAddOne j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem mul_pow_add_pdeg {I J I' : Jet.Mon (oneAddOne j)} {h h' : B → ℕ} (h6 : w.G.π h' * along w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + Jet.pdeg p I β = h β * p ^ j β + Jet.pdeg p I' β + Jet.pdeg p J β := by
  simp only [along, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at h6
  obtain ⟨a, -, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h6
  obtain ⟨b, -, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h6
  have e := congrFun (pdeg_add_pdeg_eq fun h0 => h6 (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.imp9 a * w.co b) * w.G.π h ≠ 0 := fun h0 => h6 (by
    rw [shift_eq_monomial_one, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := mul_ne_zero_and w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [pdeg_add_eq_pdeg_add_pdeg, Pi.add_apply] at e
  omega

theorem along_eq_zero {I I' : Jet.Mon (oneAddOne j)} {β : B} (hI : Jet.pdeg p I β + c * p ^ j β < Jet.pdeg p I' β)
    (J : Jet.Mon (oneAddOne j)) : along w I J I' = 0 := by
  refine eq_zero39 (p := p) (Finsupp.lapply (R := Fpbar p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * fn255 ε (along w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine eq_zero69 w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine eq_zero39 (p := p) (zero3 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.field29 ξ ε h h' β hc
    rw [along_eq_eqEq_add, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [zero_eq_mul2, Units.val_mul, mul_assoc] using e
  ·
    refine mem49 (N := ⊥) (zero3 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra h6
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * along w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := mul_ne_zero_and w.G hne'
    have e := mul_pow_add_pdeg w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((le165 w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end CoreLib.JetTheory.TransferProp.NSAlong
