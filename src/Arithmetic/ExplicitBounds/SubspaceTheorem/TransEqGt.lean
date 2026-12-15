import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeField
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_isWeightedHomogeneous {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def eqWeightedHomogeneousSubmoduleToAddSubgroup (w : σ → ℤ) : NSAux32.RFiltration (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_eqWeighted_iff_isWeightedHomogeneous {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (eqWeightedHomogeneousSubmoduleToAddSubgroup K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def powOneFin (p : ℕ) {ι : Type} {dep : ι → ℕ} : VarT dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem sumMap_eq_actOn_genPt_fin_eq_gt (m N : ℕ) (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    sumMapRingHomAlgFin p K m N fn221 = NSAux32.actOn fn221 (genPt p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [sumMapRingHomAlgFin, NSAux32.actOn, Matrix.mulVec, dotProduct, Matrix.map_apply, NSAux32.fn274, algebraMap_eq]

private theorem leCoeff_eqWeighted_powOne_dep_eq_fin_eq (m N : ℕ) (l : Fin N) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleToAddSubgroup K (powOneFin p (dep := fun _ : Fin N => m + 1))) 1 m
        (genPt p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [genPt, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_eqWeighted_iff_isWeightedHomogeneous, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem sumMap_one_coeff_one_isWeightedHomogeneous (m N : ℕ)
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : VarT fun _ : Fin N => m + 1) :
    ((sumMapRingHomAlgFin p K m N fn221 v.1.1).coeff v.1.2).IsWeightedHomogeneous (powOneFin p) (powOneFin p v) := by
  have h := NSAux32.LeCoeffMemMulPow.actOn (Φ := eqWeightedHomogeneousSubmoduleToAddSubgroup K (powOneFin p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) fn221
    (fun l => leCoeff_eqWeighted_powOne_dep_eq_fin_eq m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_eqWeighted_iff_isWeightedHomogeneous, one_mul] at h
  rw [sumMap_eq_actOn_genPt_fin_eq_gt]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def eqOneInvFunEqOne2 : Fin N × Fin (m + 1) ≃ VarT (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem eqOne_eq_one (x : Fin N × Fin (m + 1)) : eqOneInvFunEqOne2 x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def transEqGt : Mon (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (eqOneInvFunEqOne2 (k, j))
      invFun := fun α v => α (eqOneInvFunEqOne2.symm v).1 (eqOneInvFunEqOne2.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem weight_eq_sum_mul {R : Type} [AddCommMonoid R] (w : VarT (fun _ : Fin N => m + 1) → R)
    (a : Mon fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), transEqGt a k j • w (eqOneInvFunEqOne2 (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), transEqGt a x.1 x.2 • w (eqOneInvFunEqOne2 (x.1, x.2)) :=
        (Fintype.sum_equiv eqOneInvFunEqOne2 _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => transEqGt a k j • w (eqOneInvFunEqOne2 (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem weight_powOne_eq_sum (a : Mon fun _ : Fin N => m + 1) :
    Finsupp.weight (powOneFin p) a = ((∑ k, pow3 p (transEqGt a k) : ℕ) : ℤ) := by
  rw [weight_eq_sum_mul]
  simp only [pow3, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [powOneFin, eqOne_eq_one, mul_comm]

private theorem wdeg_eq_sum_mul (ω : Fin N → ℝ) (a : Mon fun _ : Fin N => m + 1) :
    wdeg p ω a = (∑ k, ω k * (pow3 p (transEqGt a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [wdeg, weight_eq_sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pow3, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [varWt, eqOne_eq_one, nsmul_eq_mul, pow_succ]
  field_simp

private theorem wdeg_indWt_eq_pow (i : Fin N) (a : Mon fun _ : Fin N => m + 1) :
    wdeg p (indWt {i}) a = (pow3 p (transEqGt a i) : ℝ) / (p : ℝ) ^ m := by
  rw [wdeg_eq_sum_mul]
  congr 1
  simp [indWt]
end Count

theorem leImp13 : LeImpImpFactPrime := by
  classical
  intro x2 p _ K _ _ N q b X m θ fn221 hN hb hX hm hθ
  obtain ⟨S, hS, h6⟩ := x2 p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pow3 p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) h6)
  have h8 : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pow3 p (a k) = S ∧
      (pow3 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨x3, h9, h10⟩ : ∃ x3 : Finset (Mon fun _ : Fin N => m + 1),
      (∀ a, a ∈ x3 ↔ ∑ k, pow3 p (transEqGt a k) = S) ∧
      x3.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pow3 p (a k) = S} :=
    ⟨hfin.toFinset.map transEqGt.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨Struct50, x4, h11⟩ : ∃ Struct50 : Fin N → Finset (Mon fun _ : Fin N => m + 1),
      (∀ i a, a ∈ Struct50 i ↔ ∑ k, pow3 p (transEqGt a k) = S ∧
        (pow3 p (transEqGt a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (Struct50 i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pow3 p (a k) = S ∧
        (pow3 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (h8 i).toFinset.map transEqGt.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (h8 i)]⟩
  have hlt : q * ∑ i, (Struct50 i).card < x3.card := by
    rw [h10]
    simp only [h11]
    exact h6
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ x3} → K) →ₗ[K] Alg K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : Mon fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : Mon fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ x3} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ Struct50 x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N (fn221 j.1.1)) (Φ c)).coeff
        (j.2 : Mon fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : Mon fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N (fn221 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have tendstoAtTop : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ Struct50 x.2}) = q * ∑ i, (Struct50 i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ Struct50 x.2}) → K) <
      Module.finrank K ({a // a ∈ x3} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, tendstoAtTop,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ x3 then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ x3 := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (powOneFin p) (S : ℤ) := fun a ha => by
    rw [weight_powOne_eq_sum, (h9 a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine mem_wtEq_dep_iff.2 fun a ha => ?_
    rw [wdeg_eq_sum_mul]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (h9 a).1 (hsupp a ha)]
  · refine mem_wtGE_dep_iff.2 fun a ha => ?_
    have hQ := aeval_isWeightedHomogeneous (sumMap_one_coeff_one_isWeightedHomogeneous m N (fn221 f)) hhom
    have hw : Finsupp.weight (powOneFin p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [weight_powOne_eq_sum, Nat.cast_inj] at hw
    by_contra h14
    have hlt' : (pow3 p (transEqGt a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← wdeg_indWt_eq_pow i a]
      exact not_le.1 h14
    have h0 := congrFun hc ⟨(f, i), ⟨a, (x4 i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
