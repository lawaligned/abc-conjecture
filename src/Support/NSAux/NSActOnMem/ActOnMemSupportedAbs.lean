module
public import Support.NSAux.MapRingHomActOnEq
public import Support.NSAux.NSAddOnePow.VerschiebungEqPow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace NSActOnMem
def eqSupportedAbs (k : Type*) [Field k] (n m : ℕ) : RFiltration (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mem_eqSupported_iff_mem {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (eqSupportedAbs k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem monotone_eqSupported (m : ℕ) : Monotone (eqSupportedAbs k n m).F := fun _ _ _ => le_rfl

theorem algebraMap_mvPolynomial_mem_eqSupported (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (eqSupportedAbs k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem mvPolynomial_mem_eqSupported {m : ℕ} {v : V n} (fn94 : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (eqSupportedAbs k n m).F x :=
  mem_eqSupported_iff_mem.2 (X_mem_supported.2 fn94)

theorem leCoeff_eqSupported_zero_eqGt (m : ℕ) (i : Fin n) :
    LeCoeffMemMulPow (eqSupportedAbs k n m) 0 m (eqGtEq p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [eqGtEq, WittVector.coeff_mk, h, if_true]
    exact (eqSupportedAbs k n m).one |> fun h1 => by simpa using h1
  · simp only [eqGtEq, WittVector.coeff_mk, h, if_false]
    exact mvPolynomial_mem_eqSupported hj _

theorem leCoeff_eqSupported_zero_imp (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    LeCoeffMemMulPow (eqSupportedAbs k n m) 0 m (fn282 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : LeCoeffMemMulPow (eqSupportedAbs k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    LeCoeffMemMulPow.leCoeff_teichmuller (mvPolynomial_mem_eqSupported (Nat.zero_le m) 0)
  have h2 := LeCoeffMemMulPow.pow (leCoeff_eqSupported_zero_eqGt (p := p) (k := k) m i0) (e i)
  have h3 : LeCoeffMemMulPow (eqSupportedAbs k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else eqGtEq p fun j => X (i, j)) := by
    split_ifs
    · exact LeCoeffMemMulPow.one_one
    · exact leCoeff_eqSupported_zero_eqGt m i
  have := LeCoeffMemMulPow.mul (LeCoeffMemMulPow.mul h1 h2) h3
  simpa [fn282] using this

end NSActOnMem

open NSActOnMem in
theorem actOn_mem_supported_abs {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (actOn B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, LeCoeffMemMulPow (eqSupportedAbs k n m) 0 m (z i) := fun i j hj => mem_eqSupported_iff_mem.2 (hz i j hj)
  have hact := fun i => LeCoeffMemMulPow.actOn (algebraMap_mvPolynomial_mem_eqSupported m) B hz' i
  have : ev k (actOn B z) P ∈ (eqSupportedAbs k n m).F 0 := by
    refine RFiltration.aeval_mem3 (eqSupportedAbs k n m) (monotone_eqSupported m) (algebraMap_mvPolynomial_mem_eqSupported m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v fn94
      have h6 : v.2 ≤ m := (mem_supported.1 hP) fn94
      exact mem_eqSupported_iff_mem.2 (mem_eqSupported_iff_mem.1 (hact v.1 v.2 h6))
    · intro a _; simp [Finsupp.weight_apply]
  exact mem_eqSupported_iff_mem.1 this

theorem genPt_coeff_mem_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (genPt p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [genPt, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open NSActOnMem in
theorem imp_mvPolynomial_coeff_mem (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (fn282 p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  mem_eqSupported_iff_mem.1 (leCoeff_eqSupported_zero_imp m e i0 i j hj)

namespace NSActOnMem
variable {s : ℕ}

theorem actOn_mem2 (Φ : RFiltration (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, LeCoeffMemAddMul Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : Pred19 (addOneMulPowDef p) s P) :
    ev k (actOn B z) P ∈ Φ.F s := by
  refine RFiltration.aeval_mem3 Φ hm hk (fun v => (addOneMulPowDef p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := LeCoeffMemAddMul.actOn hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [addOneMulPowDef]; push_cast; ring
  · intro a ha
    rw [weight_eq_eq_weight (w := addOneMulPowDef p)]
    exact_mod_cast hP a ha

theorem algebraMap_mvPolynomial_mem_eqCarrier_zero (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (eqCarrierEqAbsMem k u).F 0 := by
  rw [algebraMap_eq]; exact mem_eqCarrier_zero3 u c

theorem leCoeff_eqCarrier_eq_gt (m : ℕ) (i : Fin n) :
    LeCoeffMemAddMul (eqCarrierEqAbsMem k fun v : V n => (eqZeroOne p v : ℤ)) 0 m
      (eqGtEq p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [eqGtEq, WittVector.coeff_mk, if_true]
    simpa using (eqCarrierEqAbsMem k fun v : V n => (eqZeroOne p v : ℤ)).one
  · simp only [eqGtEq, WittVector.coeff_mk, h, if_false]
    convert mem_eqCarrier (R := k) (fun v : V n => (eqZeroOne p v : ℤ)) (i, j) using 2
    simp [eqZeroOne, h]

theorem leCoeff_eqCarrier_eq_gt_eqZero_one_imp (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    LeCoeffMemAddMul (eqCarrierEqAbsMem k fun v : V n => (eqZeroOne p v : ℤ)) 1 m
      (fn282 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotone_eqCarrier4 (R := k) fun v : V n => (eqZeroOne p v : ℤ)
  have h1 : LeCoeffMemAddMul (eqCarrierEqAbsMem k fun v : V n => (eqZeroOne p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine LeCoeffMemMulPow.toR hm (LeCoeffMemMulPow.leCoeff_teichmuller ?_)
    convert mem_eqCarrier (R := k) (fun v : V n => (eqZeroOne p v : ℤ)) (i, 0) using 2
    simp [eqZeroOne]
  have h2 := LeCoeffMemAddMul.pow hm (leCoeff_eqCarrier_eq_gt (p := p) (k := k) m i0) (e i)
  have h3 : LeCoeffMemAddMul (eqCarrierEqAbsMem k fun v : V n => (eqZeroOne p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else eqGtEq p fun j => X (i, j)) := by
    split_ifs
    · exact LeCoeffMemMulPow.toR hm LeCoeffMemMulPow.one_one
    · exact leCoeff_eqCarrier_eq_gt m i
  have := LeCoeffMemAddMul.mul hm (LeCoeffMemAddMul.mul hm h1 h2) h3
  simpa [fn282] using this

theorem leCoeff_eqCarrier_eq_gt_sub_field_zero (m : ℕ) (i oneLe7 : Fin n) :
    LeCoeffMemMulPow (eqCarrierEqAbsMem k fun v : V n => -(field7 i v : ℤ)) 0 m
      (eqGtEq p fun j => (X (oneLe7, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [eqGtEq, WittVector.coeff_mk, if_true]
    simpa using (eqCarrierEqAbsMem k fun v : V n => -(field7 i v : ℤ)).one
  · simp only [eqGtEq, WittVector.coeff_mk, h, if_false]
    convert mem_eqCarrier (R := k) (fun v : V n => -(field7 i v : ℤ)) (oneLe7, j) using 2
    simp [field7, h]

theorem leCoeff_eqCarrier_eq_gt_sub_field_eq (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    LeCoeffMemMulPow (eqCarrierEqAbsMem k fun v : V n => -(field7 i v : ℤ)) (if i' = i then -1 else 0) m
      (fn282 p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : LeCoeffMemMulPow (eqCarrierEqAbsMem k fun v : V n => -(field7 i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine LeCoeffMemMulPow.leCoeff_teichmuller ?_
    convert mem_eqCarrier (R := k) (fun v : V n => -(field7 i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [field7, h]
  have h2 := LeCoeffMemMulPow.pow (leCoeff_eqCarrier_eq_gt_sub_field_zero (p := p) (k := k) m i i0) (e i')
  have h3 : LeCoeffMemMulPow (eqCarrierEqAbsMem k fun v : V n => -(field7 i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else eqGtEq p fun j => X (i', j)) := by
    split_ifs
    · exact LeCoeffMemMulPow.one_one
    · exact leCoeff_eqCarrier_eq_gt_sub_field_zero m i i'
  have := LeCoeffMemMulPow.mul (LeCoeffMemMulPow.mul h1 h2) h3
  simpa [fn282] using this

end NSActOnMem

open NSActOnMem in
theorem pred_addOne_actOn_genPt (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : Pred19 (addOneMulPowDef p) s P) : Pred19 (addOneMulPowDef p) s (ev k (actOn B (genPt p k)) P) := by
  have hz : ∀ i m, LeCoeffMemAddMul (eqCarrierEqAbsMem k fun v : V n => (addOneMulPowDef p v : ℤ)) 1 m (genPt p k i) := by
    intro i m j _
    simp only [genPt, WittVector.coeff_mk]
    convert mem_eqCarrier (R := k) (fun v : V n => (addOneMulPowDef p v : ℤ)) (i, j) using 2
    simp only [addOneMulPowDef]; push_cast; ring
  exact mem_eqCarrier_eq_gt_iff_pred.1 (actOn_mem2 _ (monotone_eqCarrier4 _) (algebraMap_mvPolynomial_mem_eqCarrier_zero _) B _ hz hP)

open NSActOnMem in
theorem pred_eqZero_actOn_imp (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : Pred19 (addOneMulPowDef p) s P) :
    Pred19 (eqZeroOne p) s (ev k (actOn B (fn282 p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  mem_eqCarrier_eq_gt_iff_pred.1 (actOn_mem2 _ (monotone_eqCarrier4 _) (algebraMap_mvPolynomial_mem_eqCarrier_zero _) B _
    (fun i m => leCoeff_eqCarrier_eq_gt_eqZero_one_imp m e i0 i) hP)

open NSActOnMem in
theorem memSupport_field_actOn_imp (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : MemSupportLe (oneEqPow p i) μ (ev k (actOn B (genPt p k)) P)) :
    MemSupportLe (field7 i) μ (ev k (actOn B (fn282 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := fn282 p e i0 (X : V n → MvPolynomial (V n) k) with x2
  have heq : ev k (actOn B z) P = ev k z (ev k (actOn B (genPt p k)) P) := by
    rw [eq_map_ringHom]; simp only [map_ringHom_actOn_eq, map_genPt_eq]
  rw [heq]
  refine mem_eqCarrier_eq_gt.1 ?_
  refine RFiltration.aeval_mem3 _ (monotone_eqCarrier4 _) (algebraMap_mvPolynomial_mem_eqCarrier_zero _) (fun v => -(oneEqPow p i v : ℤ)) _ (-μ) _ ?_
    (mem_eqCarrier_iff_mem_support_weight_le.1 (mem_eqCarrier_eq_gt.2 hP))
  intro v _
  have := leCoeff_eqCarrier_eq_gt_sub_field_eq (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [oneEqPow, h]

end NSAux32
