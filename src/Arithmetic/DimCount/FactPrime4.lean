import Arithmetic.DimCount.WeightEqGtMul
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

open MvPolynomial
namespace Arithmetic2.DimCount
open CoreLib.JetTheory.Jet

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem pow_eq_verschiebung_pow [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have h6 : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← h6, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_verschiebung_pow_mul (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem truncate_add_one_teichmuller [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := pow_eq_verschiebung_pow hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_verschiebung_pow_mul, add_zero, mul_comm c]

private theorem truncate_map_eq_truncate_map {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 h j hj]

end Witt

section ZeroZero2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem eq_gt_teichmuller_mul_genPt_monomial_one {ι : Type} {dep : ι → ℕ} (a : S) (J : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * genPt p dep S l) (monomial J 1) =
      monomial J (a ^ NSStruct7.wt p J) := by
  have h : ∀ v : VarT dep, (WittVector.teichmuller p (C a) * genPt p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, NSEq13.genPt_one_coeff_one_eq]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, NSStruct7.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem actOn_eq_gt_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    NSAux32.actOn B (fun i => t * z i) = fun i => t * NSAux32.actOn B z i :=
  Matrix.mulVec_smul _ t z

end ZeroZero2

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev Pred68 (K : Type) [Field K] (m : ℕ) : Type := Alg K (constDep 3 (m + 1))

private abbrev AlgPredConstDep (K : Type) [Field K] (m : ℕ) : Type :=
  Alg (Pred68 K m) (constDep 2 (m + 1))

private theorem algPred_oneZero_eq_oneZero (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : Pred68 K m →ₐ[K] AlgPredConstDep K m,
      φ (X (oneZeroSucc_pos m)) = C (X (oneZeroSucc_pos m)) ∧ ∀ Q : Alg K (constDep 2 (m + 1)),
        φ (ev K _ (NSAux32.actOn B' (fn278 p K m e)) Q) =
          ev K _ (WittPt.map (IsScalarTower.toAlgHom K (Pred68 K m) (AlgPredConstDep K m) : _ →+* _)
                (NSAux32.actOn B' (fn278 p K m e)) +
            fun l => WittVector.teichmuller p (C (X (oneZeroSucc_pos m) ^ (e + m)) : AlgPredConstDep K m) *
              genPt p (constDep 2 (m + 1)) (Pred68 K m) l) Q := by
  obtain ⟨c, hc⟩ := truncate_add_one_teichmuller (genPt p (constDep 3 (m + 1)) K 1) e m
  have hu : (genPt p (constDep 3 (m + 1)) K 1).coeff 0 = X (oneZeroSucc_pos m) := NSEq13.genPt_one_coeff_one_eq (oneZeroSucc_pos m)
  rw [hu] at hc
  set incl : Pred68 K m →+* AlgPredConstDep K m :=
    ↑(IsScalarTower.toAlgHom K (Pred68 K m) (AlgPredConstDep K m)) with hincl
  set ε := genPt p (constDep 2 (m + 1)) (Pred68 K m)
  set t := WittVector.teichmuller p (C (X (oneZeroSucc_pos m) ^ (e + m)) : AlgPredConstDep K m) with ht
  have h6 : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (genPt p _ K 1) ^ e * WittVector.map incl c) := by
    have h := truncate_map_eq_truncate_map incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : WittPt p (Fin 3) (AlgPredConstDep K m) :=
    ![WittVector.map incl (genPt p _ K 0) + t * NSAux32.actOn B ε 1,
      WittVector.map incl (genPt p _ K 1),
      WittVector.map incl (genPt p _ K 2) + WittVector.map incl c * NSAux32.actOn B ε 0] with hz
  have h8 : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (constDep 3 (m + 1)) z : Pred68 K m →+* _) (genPt p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_dep_map_dep z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [eq_one_coeff_one]
    simp [oneZeroSucc_pos, hz, WittVector.map_coeff, hu, hincl]
  rw [eq_map_ringHom]
  refine DFunLike.congr_fun (eq152 fun l => ?_) Q
  simp only [WittPt.map, Pi.add_apply, constDep]
  have hshift : t * ε l = NSAux32.actOn B' (fun i => t * NSAux32.actOn B ε i) l := by
    rw [actOn_eq_gt_mul, NSAux32.actOn_eq_actOn_mul, hB, NSAux32.actOn_one_matrix_eq2]
  rw [NSAux32.map_ringHom_actOn_eq, NSAux32.map_ringHom_actOn_eq, hshift, ← congrFun (NSAux32.actOn_add_eq_actOn_add_actOn B' _ _) l]
  refine NSAux32.truncate_actOn_eq_truncate B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, fn278, Matrix.cons_val_zero, map_mul, map_pow, map_add, h8,
      h6]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, fn278, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h8, hz]
    rfl

end Subst

theorem factPrime59 : FactPrimeField25 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h6, hφ⟩ := algPred_oneZero_eq_oneZero (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h6, hφ P, mul_mul _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← eq_map_ringHom, eq_gt_teichmuller_mul_genPt_monomial_one, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← pdeg_zero_add_pdeg, ← pow_mul, mul_comm] at h
  · rw [eq_field_dep_coeff, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end Arithmetic2.DimCount
