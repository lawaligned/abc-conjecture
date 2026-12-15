module

public import Arithmetic.CoreLib.JetTheory.DimOfOneComapProdMem
import Arithmetic.CoreLib.JetTheory.MemVariableTheorem
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem Struct47.le135 (S : Struct47 dep) (t : Jet.VarT dep → ℕ) {a : Jet.Mon dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.defVarTDep) :
    dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq) ≤ dimOf (S.fn237 (t + a)) := by
  have rank := dimOf_eq_dimOf_mapEnd_sub_add_dimOf (S.h.μ (MvPolynomial.monomial a 1)) (S.fn237 t)
  have image := dimOf_le_dimOf2 ((S.monomial_one a).fn237 t)
  have kernel := dimOf_le_dimOf2 (inf_le_inf_left (S.fn237 t) (S.oneComap_monomial_one_bot h))
  linarith

namespace NSAbsDimOf
variable (S : Struct47 dep)

private theorem dimOf_sub_dimOf_botEq {t t' : Jet.VarT dep → ℕ} (ht : t ∈ eq5 (fn130 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ eq5 (fn130 S) (3 * S.P.Δ) S.P.Δ) : dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq) ≤ dimOf (S.fn237 t') := by
  rw [mem_iff2 (one_le22 S)] at ht ht'
  have pos : ∀ β, 0 < fn130 S β := fun β => one_pos.trans_le (one_le22 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.le135 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.defVarTDep * fn130 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mul_le16 S, S.le235, show S.P.N ≤ S.defVarTDep from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.defVarTDep := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem sum_mem_dimOf_eq (a : ℝ) :
    ∑ t ∈ eq5 (fn130 S) a S.P.Δ, dimOf (S.fn237 t) = dimOf (S.m.a.G.aux36 (memVariableTheorem S a)) := by
  simpa only [top_inf_eq] using (dimOf_aux_memVariable_eq (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem sum_mem_mul_dimOf : ∑ t ∈ eq5 (fn130 S) (2 * S.P.Δ) S.P.Δ, dimOf (S.fn237 t ⊓ S.botEq) ≤
    5 * Fintype.card (Jet.VarT dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := by
  simp only [inf_comm _ S.botEq]
  rw [← dimOf_aux_memVariable_eq S.pred63]
  refine le_trans (dimOf_le_dimOf2 (inf_le_inf_left _ (S.m.a.G.aux_le_aux ?_))) S.kernel
  intro d hd _ β
  linarith [(le_relDim_and_relDim hd β).2, mul_le16 S, S.le235, show S.P.N ≤ S.defVarTDep from Nat.le_ceil _]

private theorem le72 {a : ℝ} (ha : 0 ≤ a) : (eq5 (fn130 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (Jet.VarT dep) * S.P.ε) * S.P.Δ ^ Fintype.card (Jet.VarT dep) * S.prodVarTDepPowOne := by
  refine (card_le_prod_mul (one_le22 S) ha (by linarith [S.le235])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le_one (by linarith [S.le235]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.le24]) (by linarith [mul_mul2 S, zero_le_card_mul S, S.ok.ε_pos])) S.zero_lt_prodVar.le

private theorem one_sub_card_varT {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (Jet.VarT dep) * S.P.ε) * S.P.Δ ^ Fintype.card (Jet.VarT dep) * S.prodVarTDepPowOne ≤
      (eq5 (fn130 S) a S.P.Δ).card := by
  refine le_trans ?_ (prod_mul_sub_one (one_le22 S) ha (by linarith [S.le235]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (one_sub_mul_pow _ (by linarith [S.le235]) (by linarith [one12 S])
    (by linarith [S.ok.le24])) S.zero_lt_prodVar.le

private theorem abs_dimOf_sub_div {η : ℝ} (hη : η = (13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε) :
    ∃ t ∈ eq5 (fn130 S) (2 * S.P.Δ) S.P.Δ, |dimOf (S.fn237 t) - S.P.r / S.prodVarTDepPowOne| ≤ 5 * η * (S.P.r / S.prodVarTDepPowOne) ∧
      dimOf (S.fn237 t ⊓ S.botEq) ≤ 5 * η * (S.P.r / S.prodVarTDepPowOne) := by
  have hΔ := S.le235
  have hN := mul_le16 S
  have hb := mul_mul2 S
  have hb₀ := zero_le_card_mul S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (Jet.VarT dep) * S.prodVarTDepPowOne := mul_pos (pow_pos (by linarith) _) S.zero_lt_prodVar
  have total : S.P.Δ ^ Fintype.card (Jet.VarT dep) * S.prodVarTDepPowOne * (S.P.r / S.prodVarTDepPowOne) =
      S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep) := by field_simp [S.zero_lt_prodVar.ne']
  have up : 1 + 2 * Fintype.card (Jet.VarT dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (Jet.VarT dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (Jet.VarT dep) * S.prodVarTDepPowOne) ≤ (eq5 (fn130 S) a S.P.Δ).card :=
    fun a ha => by linarith [one_sub_card_varT S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine aux355 (T₂ := eq5 (fn130 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => dimOf (S.fn237 t))
    (k := fun t => dimOf (S.fn237 t ⊓ S.botEq)) hV (div_pos S.ok.r_pos S.zero_lt_prodVar) (by linarith) (by linarith) hε
    (by linarith) (fun _ => zero_le_dimOf _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => dimOf_sub_dimOf_botEq S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [le72 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_mem_dimOf_eq, hη]
    exact one_sub_mul_card le_rfl (by linarith)
  · rw [total, sum_mem_dimOf_eq, hη]
    exact dimOf_aux_memVariable_le (by linarith) (by linarith)
  · rw [total]
    refine (sum_mem_mul_dimOf S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end NSAbsDimOf

theorem aux228 (dep : ι → ℕ) : ExistsZeroLeAndZero dep fun S C => ∃ t, S.GeneralPosition t C := by
  refine ⟨5 * (13 * Fintype.card (Jet.VarT dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := NSAbsDimOf.abs_dimOf_sub_div S rfl
  rw [NSAbsDimOf.mem_iff2 (NSAbsDimOf.one_le22 S)] at ht
  have back : S.prodVarTDepPowOne * (S.P.r / S.prodVarTDepPowOne) = S.P.r := mul_div_cancel₀ _ S.zero_lt_prodVar.ne'
  have bound : S.prodVarTDepPowOne * (5 * ((13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε) * (S.P.r / S.prodVarTDepPowOne)) =
      5 * (13 * Fintype.card (Jet.VarT dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.zero_lt_prodVar, back]
    exact mul_le_mul_of_nonneg_left mass S.zero_lt_prodVar.le
  · exact (mul_le_mul_of_nonneg_left ker S.zero_lt_prodVar.le).trans_eq bound

end CoreLib.JetTheory.TransferProp
