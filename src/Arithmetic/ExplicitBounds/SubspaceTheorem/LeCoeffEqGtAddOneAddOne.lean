import Arithmetic.ExplicitBounds.SubspaceTheorem.CasesMotiveEq
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Sec49
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem truncate_map_eq_truncate_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [NSEq13.truncate_eq_truncate_iff_lt_coeff_eq] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem truncate_map_eq_gt_alg_eq_gt2 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : WittPt p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : Alg K (fun _ : ι => n) →+* S)
      (genPt p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((genPt p (fun _ : ι => n) K l).coeff j) = _
  rw [show (genPt p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : VarT fun _ : ι => n) from
      dif_pos hj]
  exact eq_one_coeff_one z _

theorem map_alg_ringHom_map_ringHom_alg_eq2 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittPt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : Alg K dep →+* S) (WittVector.map (C : K →+* Alg K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem leCoeff_map_ringHom {ι : Type} {dep : ι → ℕ} (Φ : NSAux32.RFiltration (Alg K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : NSAux32.LeCoeffMemMulPow Φ 0 m (WittVector.map (C : K →+* Alg K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem leCoeff_sum_map_ringHom_alg_mul {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : NSAux32.RFiltration (Alg K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (Alg
        K dep))
    (hw : ∀ b, NSAux32.LeCoeffMemMulPow Φ γ m (w b)) : NSAux32.LeCoeffMemMulPow Φ γ m (∑ b, WittVector.map (C : K →+* Alg K dep) (c b)
        * w b) :=
  NSAux32.LeCoeffMemMulPow.aux16 fun b _ => ((leCoeff_map_ringHom Φ hΦ m (c b)).mul (hw b)).aux409 (zero_add γ)

theorem leCoeff_map_eq_gt_add_one_alg {ι ι' : Type} {arg9 : ι' → ℕ} (Φ : NSAux32.RFiltration (Alg K arg9)) {γ : ℤ} {m :
    ℕ}
    (z : WittPt p ι (Alg K arg9)) (l : ι) (h : NSAux32.LeCoeffMemMulPow Φ γ m (z l)) :
    NSAux32.LeCoeffMemMulPow Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : Alg K (fun _ : ι => m + 1) →+* Alg K
        arg9)
      (genPt p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 (truncate_map_eq_gt_alg_eq_gt2 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem leCoeff_eq_gt_add_one_add_one (m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (genPt p (fun _ : ι => m + 1)
        K l) :=
  (leCoeff_dep_mem_pow (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).aux409 (by simp)

omit [Fact p.Prime] in
theorem leCoeff_eqCarrier_varT_eq_gt (m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K fun v : VarT (fun _ : ι => m + 1) => -(oneMemPow p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (genPt p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (genPt p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : VarT fun _ : ι => m + 1)
      from dif_pos hj']
  have h := NSAux32.mem_eqCarrier (R := K) (fun v : VarT (fun _ : ι => m + 1) => -(oneMemPow p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(oneMemPow (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [oneMemPow]
  rwa [hw] at h

theorem mem_wtLE_eq_gt_add_one2 {m : ℕ} {P : Alg K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ wtLE p (fun _ : ι => m + 1) K 1 γ := by
  have h := NSEq30.mem_wtLE_dep_indWt_mul_div_pow (p := p) (fun _ => le_rfl) hP
  simp only [NSEq30.indWt_univ_finset_eq_one] at h
  exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hx

theorem coeff_mem_wtLE_eq_gt_add_one {m : ℕ} {z : WittVector p (Alg K fun _ : ι => m + 1)} {c : ℕ}
    (hz : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ wtLE p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_wtLE_eq_gt_add_one2 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem coeff_mem_wtEq_eq_gt_add_one {m : ℕ} {z : WittVector p (Alg K fun _ : ι => m + 1)}
    (hu : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K fun v : VarT (fun _ : ι => m + 1) => -(oneMemPow p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ wtEq p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have x2 := NSAux32.mem_eqCarrier_eq_gt_iff_pred.1 h1
  have h2' := NSAux32.mem_eqCarrier_eq_gt.1 h2
  refine mem_wtEq_dep_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a = p ^ l := le_antisymm (x2 a ha) (h2' a
      ha)
  have h3 := weight_oneMem_mul_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [NSEq30.indWt_univ_finset_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end Sec49
end ExplicitBounds2.SubspaceTheorem2
