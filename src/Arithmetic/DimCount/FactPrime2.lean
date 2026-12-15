import Arithmetic.DimCount.WeightEqGtMul
import Arithmetic.CoreLib.JetTheory.OneVariableImp

open MvPolynomial
open CoreLib.JetTheory.Jet CoreLib.JetTheory.Jet.NSStruct7

namespace Arithmetic2.DimCount

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem eq_wdeg_indWt_zero {P : Alg K (constDep 2 (m + 1))} {N : ℕ}
    (hPN : P ∈ wtEq p _ K 1 N) {a : Mon (constDep 2 (m + 1))} (ha : a ∈ P.support) :
    (N : ℝ) = wdeg p (indWt {0}) a + wdeg p (indWt {1}) a := by
  rw [← mem_wtEq_dep_iff.1 hPN a ha]
  simp [wdeg_eq_sum_pdeg_div, indWt, Fin.sum_univ_two]

private theorem aux_oneZero_wittVector_zero (P : Alg K (constDep 2 (m + 1))) :
    aux47 p K m (oneZeroOneZeroOne (WittVector p K) 0) P = P := by
  rw [aux47, show oneZeroOneZeroOne (WittVector p K) 0 = 1 from rfl, NSAux32.actOn_one_matrix_eq2, genPt_eq]

private theorem aux_oneZero_wittVector_one (P : Alg K (constDep 2 (m + 1))) :
    aux47 p K m (oneZeroOneZeroOne (WittVector p K) 1) P =
      rename (NSEq30.oneVariableImp (dep := constDep 2 (m + 1)) Fin.rev fun _ => rfl) P := by
  have huni : genPt p (constDep 2 (m + 1)) K =
      ![genPt p (constDep 2 (m + 1)) K 0, genPt p (constDep 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : NSAux32.actOn (oneZeroOneZeroOne (WittVector p K) 1) (genPt p (constDep 2 (m + 1)) K) =
      fun k => genPt p (constDep 2 (m + 1)) K (Fin.rev k) := by
    rw [huni, actOn_oneZero_wittVector_eq]
    funext k; fin_cases k <;> rfl
  rw [aux47, hact, NSEq30.eq_gt_genPt_eq]

private theorem le_wdeg_indWt_one {P : Alg K (constDep 2 (m + 1))} {γ : ℝ}
    (hP : aux47 p K m (oneZeroOneZeroOne (WittVector p K) 1) P ∈ wtGE p _ K (indWt {0}) γ)
    {a : Mon (constDep 2 (m + 1))} (ha : a ∈ P.support) : γ ≤ wdeg p (indWt {1}) a := by
  have hinj :
      Function.Injective (NSEq30.oneVariableImp (dep := constDep 2 (m + 1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : VarT (constDep 2 (m + 1)) => x.1) hvw
    simp only [NSEq30.oneVariableImp, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [aux_oneZero_wittVector_one] at hP
  have hmem := mem_wtGE_dep_iff.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [NSEq30.wdeg_mapDomain_oneVariable_eq] at hmem
  have hω : (fun k => indWt {(0 : Fin 2)} (Fin.rev k)) = indWt {1} := by
    funext k; fin_cases k <;> simp [indWt]
  rwa [hω] at hmem

private theorem aux_eq_actOn (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ)
    (Q : Alg K (constDep 2 (m + 1))) :
    ev K _ (fn278 p K m e) (aux47 p K m B' Q) = ev K _ (NSAux32.actOn B' (fn278 p K m e)) Q := by
  rw [aux47, eq_map_ringHom (ev K _ (fn278 p K m e))]
  refine DFunLike.congr_fun (eq152 fun l => ?_) Q
  rw [WittPt.map, NSAux32.map_ringHom_actOn_eq]
  exact NSAux32.truncate_actOn_eq_truncate B' (fun i => truncate_dep_map_dep (fn278 p K m e) i) l

private theorem sigGen_eq_actOn_oneZero (v : Fin 3) (e : ℕ) :
    sigGenPtConstDep p K m v e = NSAux32.actOn (oneZeroOneZeroOne (WittVector p K) v) (fn278 p K m e) := by
  have fn99 : ∀ {ι : Type} (z : WittPt p ι (Alg K (constDep 3 (m + 1)))), WittPt.map (RingHom.id _) z = z :=
    fun z => by funext l; simp [WittPt.map, WittVector.map_id]
  have h := map_sigGen_eq_actOn (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [fn99, fn99] at h

private theorem le_add {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem factPrime73 : FactPrimeImpFactPrime9 := by
  intro hex hloc x2 p _ K _ _ m D i N T hT hm hi x3
  obtain ⟨P, hP0, hPN, x4⟩ :=
    hex p K m 3 D i N T (oneZeroOneZeroOne (WittVector p K)) (by norm_num) hT hm hi x3
  refine ⟨P, hP0, hPN, Fin.forall_fin_two.2 ⟨mem_wtLE_dep_iff.2 fun a ha => ?_, mem_wtLE_dep_iff.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [eq_wdeg_indWt_zero hPN ha, le_wdeg_indWt_one (x4 1).1 ha]
  · linarith [eq_wdeg_indWt_zero hPN ha,
      mem_wtGE_dep_iff.1 (x4 0).1 a (by rwa [aux_oneZero_wittVector_zero])]
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have h6 := hloc p K m e _ _ hpe ((x4 v).2 e he)
    rw [aux_eq_actOn] at h6
    refine mem_iInf_iff_sigGen.2 fun I b hb => ?_
    have hd := x2 p K m (fn116 (WittVector p K) v) (oneZeroOneZeroOne (WittVector p K) v) e _ P I
      (oneZero_mul_eq_one _ v) h6
    rw [sigGen_eq_actOn_oneZero] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (le_add hd hb)
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    have h8 : wdeg p 1 I = ((pdeg p I 0 : ℝ) + pdeg p I 1) / (p : ℝ) ^ m := by
      rw [wdeg_one_eq_div, ← pdeg_zero_add_pdeg, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e : ℝ) - 1) * D - (e + m + 1) * wdeg p 1 I ≤ (b (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq, sub_mul, h8, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith

end Arithmetic2.DimCount
