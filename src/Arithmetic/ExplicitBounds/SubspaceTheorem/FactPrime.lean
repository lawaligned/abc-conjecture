import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeFieldFintypeImp
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem eq_gt_teichmuller_mul {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing
    S] [Algebra K S]
    (x : S) (z : WittPt p ι S) (a : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : VarT dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem weight_varT_eq_gt {ι : Type} {m : ℕ} (a : Mon fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = wdeg p 1 a * (p :
        ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : wdeg p 1 (a + b) = wdeg p 1 a + wdeg p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [wdeg, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, varWt, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem map_alg_ringHom_map_ringHom_alg_eq2 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w :
    WittPt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : Alg K dep →+* S) (WittVector.map (C : K →+* Alg K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem fin_eq_gt_add_one_fin_eq {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S :
    Type} [CommRing S]
    [Algebra K S] (w z : WittPt p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : Alg K fun _ : Fin N =>
        m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [eq_map_ringHom (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (eq152 fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : Alg K _ →+* S)
      (∑ j, WittVector.map (C : K →+* Alg K fun _ : Fin N => m + 1) (A l j) * genPt p (fun _ : Fin N
          => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, map_alg_ringHom_map_ringHom_alg_eq2]
  congr 1
  exact truncate_dep_map_dep (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem sum_map_algebraMap_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB :
    A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : WittPt p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j
        k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B
      j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem factPrime14 : FactPrimeFieldAlgFin := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : VarT (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p :
          ℝ) ^ m := by
    intro a ha
    have hd : wdeg p 1 a = γ := by
      rw [wtEq, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [weight_varT_eq_gt, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1
      hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : VarT (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p :
            ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a
            (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : Alg K fun _ : Fin N => m +
          1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, eq_gt_teichmuller_mul, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem factPrime115 : FactPrimeFieldCharPMatrix := by
  intro p _ K _ _ m N h6 x2 S _ _ z P
  have hu : IsUnit h6.det := WittVector.isUnit_of_coeff_zero_ne_zero _ x2
  exact fin_eq_gt_add_one_fin_eq h6⁻¹ _ z (sum_map_algebraMap_mul (Matrix.nonsing_inv_mul h6 hu) z) P

end ExplicitBounds2.SubspaceTheorem2
