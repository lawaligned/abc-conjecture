import Arithmetic.ExplicitBounds.SubspaceTheorem.MapFbarFinEqGt
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section Sec49
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_eq_gt_alg_eq_gt2 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : WittPt p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : Alg K (fun _ : ι => n) →+* S)
      (genPt p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((genPt p (fun _ : ι => n) K l).coeff j) = _
  rw [show (genPt p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : VarT fun _ : ι => n) from dif_pos hj]
  exact eq_one_coeff_one z _

private theorem map_alg_ringHom_map_ringHom_alg_eq2 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittPt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : Alg K dep →+* S) (WittVector.map (C : K →+* Alg K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem leCoeff_map_ringHom {ι : Type} {dep : ι → ℕ} (Φ : NSAux32.RFiltration (Alg K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : NSAux32.LeCoeffMemMulPow Φ 0 m (WittVector.map (C : K →+* Alg K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem leCoeff_sum_map_ringHom_alg_mul {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : NSAux32.RFiltration (Alg K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (Alg K dep))
    (hw : ∀ b, NSAux32.LeCoeffMemMulPow Φ γ m (w b)) : NSAux32.LeCoeffMemMulPow Φ γ m
        (∑ b, WittVector.map (C : K →+* Alg K dep) (c b) * w b) :=
  NSAux32.LeCoeffMemMulPow.aux16 fun b _ => ((leCoeff_map_ringHom Φ hΦ m (c b)).mul (hw b)).aux409 (zero_add γ)

private theorem leCoeff_map_eq_gt_add_one_alg {ι ι' : Type} {arg9 : ι' → ℕ} (Φ : NSAux32.RFiltration (Alg K arg9))
    {γ : ℤ} {m : ℕ}
    (z : WittPt p ι (Alg K arg9)) (l : ι) (h : NSAux32.LeCoeffMemMulPow Φ γ m (z l)) :
    NSAux32.LeCoeffMemMulPow Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        Alg K (fun _ : ι => m + 1) →+* Alg K arg9)
      (genPt p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 (truncate_map_eq_gt_alg_eq_gt2 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem leCoeff_eq_gt_add_one_add_one (m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (genPt p (fun _ : ι => m + 1) K l) :=
  (leCoeff_dep_mem_pow (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).aux409 (by simp)

private theorem leCoeff_eqCarrier_varT_eq_gt (m : ℕ) (l : ι) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K fun v : VarT (fun _ : ι => m + 1) =>
        -(oneMemPow p (m + 1) Finset.univ v : ℤ)) (-1) m
      (genPt p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (genPt p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : VarT fun _ : ι => m + 1) from dif_pos hj']
  have h := NSAux32.mem_eqCarrier (R := K) (fun v : VarT (fun _ : ι => m + 1) =>
      -(oneMemPow p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(oneMemPow (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [oneMemPow]
  rwa [hw] at h

private theorem mem_wtLE_eq_gt_add_one2 {m : ℕ} {P : Alg K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ wtLE p (fun _ : ι => m + 1) K 1 γ := by
  have h := NSEq30.mem_wtLE_dep_indWt_mul_div_pow (p := p) (fun _ => le_rfl) hP
  simp only [NSEq30.indWt_univ_finset_eq_one] at h
  exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hx

private theorem coeff_mem_wtLE_eq_gt_add_one {m : ℕ} {z : WittVector p (Alg K fun _ : ι => m + 1)} {c : ℕ}
    (hz : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ wtLE p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_wtLE_eq_gt_add_one2 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_mem_wtEq_eq_gt_add_one {m : ℕ} {z : WittVector p (Alg K fun _ : ι => m + 1)}
    (hu : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K fun v : VarT (fun _ : ι => m + 1) =>
        -(oneMemPow p (m + 1) Finset.univ v : ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (oneMemPow p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (x2 a ha) (h2' a ha)
  have h3 := weight_oneMem_mul_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [NSEq30.indWt_univ_finset_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end Sec49

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem isUnit_map_det (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (h6 i f)

theorem mapInv_coeff_zero_ne2 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (mapInvDefFactPrime p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (ModP.Fbar p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnit_map_det p N q d σ B h6 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold mapInvDefFactPrime at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem leCoeff_finSub_fin_eq (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (k : Fin N) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (mulAddPowMul N q t + 1)
      Finset.univ) 1 (mulAddPowMul N q t) (sumMapFbar2 p N q d t M i g a k) :=
  leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun b => leCoeff_eq_gt_add_one_add_one _ _

theorem sumMap_coeff_mem_wtLE_finSub_fin_eq (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (k : Fin N) {l : ℕ} (hl : l < mulAddPowMul N q t + 1) :
    (sumMapFbar2 p N q d t M i g a k).coeff l ∈ wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
      (ModP.Fbar p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1)) := by
  have h := coeff_mem_wtLE_eq_gt_add_one (c := 1) (leCoeff_finSub_fin_eq p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem sumMap_coeff_mem_wtLE {K : Type} [Field K] {m : ℕ}
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (sumMapRingHomAlgFin p K m N fn221 k).coeff l ∈ wtLE p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := coeff_mem_wtLE_eq_gt_add_one (c := 1)
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) (fn221 k) _ fun b =>
        leCoeff_eq_gt_add_one_add_one (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem sumMap_mulAdd_add_one (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (j : Fin N) {l : ℕ}
    (hl : l < mulAddPowMul N q t + 1) :
    (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a j).coeff l ∈
      wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1)) := by
  have h := coeff_mem_wtLE_eq_gt_add_one (c := 1)
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b =>
        leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) _ (FinSubOneFinSub.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem sumMap_coeff_mem_wtEq (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) {l : ℕ} (hl : l < mulAddPowMul N q t + 1) :
    (sumMapFbarRingHomAlg p N q d t σ B M i g a j).coeff l ∈
      wtEq p (fun _ : FinSubOne N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1)) :=
  coeff_mem_wtEq_eq_gt_add_one
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k =>
      leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b =>
          leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOne N q d × Fin d) _ _)
    (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k =>
      leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b =>
          leCoeff_eqCarrier_varT_eq_gt (p := p) (K := ModP.Fbar p) (ι := FinSubOne N q d × Fin d) _ _) hl

private theorem map_alg_ringHom_alg_sum_map_ringHom {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (arg9 : ι' → ℕ)
    (z : WittPt p ι (Alg K arg9)) (c : κ → WittVector p K) (w : κ → WittVector p (Alg K dep)) :
    WittVector.map (ev K dep z : Alg K dep →+* Alg K arg9)
        (∑ b, WittVector.map (C : K →+* Alg K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* Alg K arg9) (c b) * WittVector.map
          (ev K dep z : Alg K dep →+* Alg K arg9) (w b) := by
  simp only [map_sum, map_mul, map_alg_ringHom_map_ringHom_alg_eq2, MvPolynomial.algebraMap_eq]

theorem mapFbar_coeff_mem_wtLE_finSub_fin_eq (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) {l : ℕ} (hl : l < mulAddPowMul N q t + 1) :
    (mapFbarFin2 p N q d t σ B M i g a j).coeff l ∈
      wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
        ((mulAddOne8 N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1))) := by
  have hz : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (mulAddPowMul N q t + 1) Finset.univ)
      ((mulAddOne8 N q t + 1 : ℕ) : ℤ) (mulAddPowMul N q t) (mapFbarFin2 p N q d t σ B M i g a j) := by
    simp only [mapFbarFin2, sumMapRingHomAlgFin, WittPt.map, AlgHom.toRingHom_eq_coe, map_alg_ringHom_alg_sum_map_ringHom]
    exact leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k => leCoeff_map_eq_gt_add_one_alg _ _ _
      ((((leCoeff_eq_gt_add_one_add_one _ _).pow _).mul (leCoeff_finSub_fin_eq p N q d t M i g a k)).aux409
          (by push_cast; ring))
  have h := coeff_mem_wtLE_eq_gt_add_one hz hl
  push_cast at h
  exact h

private theorem sum_mul_eq_sum_mul_mul {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (a4 a5 : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : a4 * a5 = 1) (h8 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, a4 * a b * y' k b) +
      ∑ k, c k * a4 * ∑ b, a b * (a5 * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, a4 * a b * y' k b) +
      c k * a4 * ∑ b, a b * (a5 * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (a4 * a b * y' k b)) +
        c k * a4 * (a b * (a5 * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, a4 * a b * y' k b) = ∑ b, c k * (u k * (a4 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * a4 * ∑ b, a b * (a5 * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * a4 * (a b * (a5 * ∑ l, β k l * y b l - u k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, h8 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem eval₂MapCompEqGt_mulAdd_add_one_inrInl_eq (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1) (inrInlDefWittVectorFbar N q d g k b, i) =
      (M : WittVector p (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) ^ mulAddOne8 N q t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p)
              fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (σ i (B g k l)) *
            genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (FinSubOneFinSub.y b l, i) -
        genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t *
          genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i) := by
  simp only [eval₂MapCompEqGt, fieldKappaMulMulAdd, absInlEq29, inrInlDefWittVectorFbar, fn89, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_mulAdd_add_one_mapFbar_eq_truncate (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) :
    WittVector.truncate (mulAddPowMul N q t + 1) (mapFbarFin2 p N q d t σ B M i g a j) =
      WittVector.truncate (mulAddPowMul N q t + 1) (∑ k,
          WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
              mulAddPowMul N q t + 1) (mapInvDefFactPrime p N q d σ B i g j k) *
        (genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
              FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M) * WittVector.map
                      (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
                          mulAddPowMul N q t + 1) (a b) * genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                              (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i))) := by
  simp only [mapFbarFin2, sumMapRingHomAlgFin, WittPt.map, AlgHom.toRingHom_eq_coe, map_alg_ringHom_alg_sum_map_ringHom]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), truncate_map_eq_gt_alg_eq_gt2,
      sumMapFbar2,
    map_mul (WittVector.map _)]

private theorem truncate_mulAdd_add_one2 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) :
    WittVector.truncate (mulAddPowMul N q t + 1) (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j) =
      WittVector.truncate (mulAddPowMul N q t + 1) (∑ k,
          WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
              mulAddPowMul N q t + 1) (mapInvDefFactPrime p N q d σ B i g j k) * WittVector.map
                  (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
                      mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M) *
        ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
            mulAddPowMul N q t + 1) (a b) * ((M : WittVector p
                (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) ^ mulAddOne8 N q t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
              FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (σ i (B g k l)) * genPt p
                      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (FinSubOneFinSub.y b l, i) -
            genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                    (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t * genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                        (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i))) := by
  have h9 : WittVector.truncate (mulAddPowMul N q t + 1) (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j) =
      WittVector.truncate (mulAddPowMul N q t + 1)
        (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
            mulAddPowMul N q t + 1) (mapInvDefFactPrime p N q d σ B i g j k * inverseWittVectorFbar p N q t M) *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
              FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (a b) * eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂
                      (mulAddPowMul N q t + 1) (inrInlDefWittVectorFbar N q d g k b, i)) := by
    simp only [mapFbarFinEqGt, sumMapFbarRingHomAlg, WittPt.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_alg_ringHom_map_ringHom_alg_eq2,
      MvPolynomial.algebraMap_eq, truncate_map_eq_gt_alg_eq_gt2]
  have h10 : (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
      FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (mapInvDefFactPrime p N q d σ B i g j k * inverseWittVectorFbar p N q t M) *
      ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
          mulAddPowMul N q t + 1) (a b) * eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)
              (inrInlDefWittVectorFbar N q d g k b, i)) = ∑ k,
                  WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                      FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                              (mapInvDefFactPrime p N q d σ B i g j k) * WittVector.map
                              (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
                                  mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M) *
        ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
            mulAddPowMul N q t + 1) (a b) * ((M : WittVector p
                (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) ^ mulAddOne8 N q t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
              FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (σ i (B g k l)) * genPt p
                      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (FinSubOneFinSub.y b l, i) -
            genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                    (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t * genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                        (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i)) := by
    simp only [map_mul, eval₂MapCompEqGt_mulAdd_add_one_inrInl_eq]
  rw [h9, h10]

theorem truncate_mulAdd_add_one (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (h6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) :
    WittVector.truncate (mulAddPowMul N q t + 1) (sumMapFbar p N q d (mulAddPowMul N q t + 1) i a j) =
      WittVector.truncate (mulAddPowMul N q t + 1)
        ((mapFbarFin2 p N q d t σ B M i g a + mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a) j) := by
  have h9 : (M : WittVector p (ModP.Fbar p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (ModP.Fbar p)).coeff 0 = (M : ModP.Fbar p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := ModP.Fbar p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (ModP.Fbar p) p M).1 h0)
  have hm : WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
      mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M) * (M : WittVector p
          (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) ^ mulAddOne8 N q t = 1 := by
    have h1 : inverseWittVectorFbar p N q t M * (M : WittVector p (ModP.Fbar p)) ^ mulAddOne8 N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ h9).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h8 : ∀ l, ∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
      FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (mapInvDefFactPrime p N q d σ B i g j k) * WittVector.map
              (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                  (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : mapInvDefFactPrime p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_map_det p N q d σ B h6 i g)
    have h := congrArg (fun A => WittVector.map
        (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : sumMapFbar p N q d (mulAddPowMul N q t + 1) i a j =
      (∑ k, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
          mulAddPowMul N q t + 1) (mapInvDefFactPrime p N q d σ B i g j k) *
        (genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t *
          ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
              FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M) * WittVector.map
                      (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
                          mulAddPowMul N q t + 1) (a b) * genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                              (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i))) +
                                  (∑ k, WittVector.map
                                      (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                                          FinSubOneFinSub N q d × Fin d =>
                                                  mulAddPowMul N q t + 1)
                                                      (mapInvDefFactPrime p N q d σ B i g j k) * WittVector.map
                                                      (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                                                          FinSubOneFinSub N q d × Fin d =>
                                                                  mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M) *
        ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
            mulAddPowMul N q t + 1) (a b) * ((M : WittVector p
                (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) ^ mulAddOne8 N q t *
          ∑ l, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
              FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (σ i (B g k l)) * genPt p
                      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (FinSubOneFinSub.y b l, i) -
            genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                    (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t * genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                        (ModP.Fbar p) (FinSubOneFinSub.y' g k b, i))) := by
    simp only [sumMapFbar]
    exact sum_mul_eq_sum_mul_mul (fun k => WittVector.map
        (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
            (mapInvDefFactPrime p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
                    FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d =>
          mulAddPowMul N q t + 1) (inverseWittVectorFbar p N q t M)) ((M :
              WittVector p (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) ^ mulAddOne8 N q
                  t) (fun k => genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                      (FinSubOneFinSub.u g k, i) ^ mulAddOne8 N q t)
      (fun b => WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
          FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (a b))
                  (fun b l => genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                      (FinSubOneFinSub.y b l, i)) (fun k b =>
                          genPt p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                                  (FinSubOneFinSub.y' g k b, i)) j hm h8
  rw [key, Pi.add_apply, map_add, map_add, truncate_mulAdd_add_one_mapFbar_eq_truncate, truncate_mulAdd_add_one2]

private theorem leCoeff_finSub_fin_eq_gt_mulAdd_add (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (mulAddPowMul N q t + 1)
      Finset.univ) ((mulAddOne8 N q t + 1 : ℕ) : ℤ) (mulAddPowMul N q t)
      (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1) (inrInlDefWittVectorFbar N q d g k b, i)) := by
  rw [eval₂MapCompEqGt_mulAdd_add_one_inrInl_eq, sub_eq_add_neg]
  have hM' : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (mulAddPowMul N q t + 1) Finset.univ) 0 (mulAddPowMul N q t)
      (M : WittVector p (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : ModP.Fbar p →+* Alg (ModP.Fbar p)
      fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)) M]
    exact leCoeff_map_ringHom _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _
  have h1 := (hM'.pow (mulAddOne8 N q t)).mul (leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c)
    (fun l => σ i (B g k l)) _ fun l => leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p)
        (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t) (FinSubOneFinSub.y b l, i))
  have h2 := ((leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t)
      (FinSubOneFinSub.u g k, i)).pow (mulAddOne8 N q t)).mul
    (leCoeff_eq_gt_add_one_add_one (p := p) (K := ModP.Fbar p) (ι := FinSubOneFinSub N q d × Fin d) (mulAddPowMul N q t)
        (FinSubOneFinSub.y' g k b, i))
  refine (h1.mono NSEq30.monotone17 ?_).add (h2.mono NSEq30.monotone17 ?_).sub6
  · push_cast
    omega
  · push_cast
    omega

theorem mapFbar_coeff_mem_wtLE2 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (j : Fin N) {l : ℕ}
    (hl : l < mulAddPowMul N q t + 1) :
    (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j).coeff l ∈
      wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
        ((mulAddOne8 N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (mulAddPowMul N q t + 1))) := by
  have hz : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (mulAddPowMul N q t + 1) Finset.univ) ((mulAddOne8 N q t + 1 : ℕ) : ℤ) (mulAddPowMul N q t)
      (mapFbarFinEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g a j) := by
    simp only [mapFbarFinEqGt, sumMapFbarRingHomAlg, WittPt.map, AlgHom.toRingHom_eq_coe, map_alg_ringHom_alg_sum_map_ringHom]
    exact leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) _ _ fun k =>
      leCoeff_sum_map_ringHom_alg_mul _ (fun c => NSAux32.mem_eqCarrier_zero3 _ c) a _ fun b =>
        leCoeff_map_eq_gt_add_one_alg _ _ _ (leCoeff_finSub_fin_eq_gt_mulAdd_add p N q d t σ B arg47 M M₀ n2 j₁ j₂ i g k b)
  have h := coeff_mem_wtLE_eq_gt_add_one hz hl
  push_cast at h
  exact h
end Points

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
