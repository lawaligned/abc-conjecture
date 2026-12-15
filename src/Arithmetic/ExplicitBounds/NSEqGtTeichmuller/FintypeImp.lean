import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.EqEqEqGtWtGEMul

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem map_eval₂HomMapAlgebraMap_eq {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (NSEq.eval₂HomMapAlgebraMap p K x P) = NSEq.eval₂HomMapAlgebraMap p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (NSEq.eval₂HomMapAlgebraMap p K x) =
      NSEq.eval₂HomMapAlgebraMap p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [NSEq.eval₂HomMapAlgebraMap, WittVector.map_coeff, hφ]
    · simp [NSEq.eval₂HomMapAlgebraMap]
  exact RingHom.congr_fun e P

private theorem eval₂HomMapAlgebraMap_coeff_eq {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (NSEq.eval₂HomMapAlgebraMap p K x P).coeff j = (NSEq.eval₂HomMapAlgebraMap p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (NSEq.eval₂HomMapAlgebraMap p K x) =
      (WittVector.truncate N).comp (NSEq.eval₂HomMapAlgebraMap p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [NSEq.eval₂HomMapAlgebraMap]) fun i => by simpa [NSEq.eval₂HomMapAlgebraMap] using h i
  exact NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def mapRingHomAlgEqGt : WittPt p ι (Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n) :=
  WittPt.map (C : NSEq.AlgEqGt K n ι →+* Alg (NSEq.AlgEqGt K n ι)
      fun _ : ι => n) (genPt p (fun _ : ι => n) K)

variable (p K n ι) in
private def addGenPtEq : WittPt p ι (Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n) :=
  mapRingHomAlgEqGt p K n ι + genPt p (fun _ : ι => n) (NSEq.AlgEqGt K n ι)

private theorem field_eq_gt_eval₂HomMapAlgebraMap (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    field42 p (fun _ : ι => n) K ((NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) P).coeff j) =
      (NSEq.eval₂HomMapAlgebraMap p K (addGenPtEq p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (addGenPtEq p K n ι) :
      NSEq.AlgEqGt K n ι →+* Alg (NSEq.AlgEqGt K n ι)
          fun _ : ι => n) (NSEq.eval₂HomMapAlgebraMap p K (genPt p _ K) P)).coeff j = _
  rw [map_eval₂HomMapAlgebraMap_eq _ (fun a => by simp)]
  exact eval₂HomMapAlgebraMap_coeff_eq (fun l => truncate_dep_map_dep (addGenPtEq p K n ι) l) P hj

private theorem eval₂HomMapAlgebraMap_mapRing_eq_map (P : MvPolynomial ι (WittVector p K)) :
    NSEq.eval₂HomMapAlgebraMap p K (mapRingHomAlgEqGt p K n ι) P =
      WittVector.map (C : NSEq.AlgEqGt K n ι →+* Alg (NSEq.AlgEqGt K n ι)
          fun _ : ι => n)
        (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) P) :=
  (map_eval₂HomMapAlgebraMap_eq _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem leCoeff_eqEq_zero {m : ℕ} (a : WittVector p (Alg (NSEq.AlgEqGt K n ι)
    fun _ : ι => n)) :
    NSAux32.LeCoeffMemMulPow (eqEqMulDivEq p K n ι) 0 m a := fun _ _ => mem_eqEq_iff_coeff_mem_mulDiv_wdeg.2 fun J => mem_mulDiv <| by
  simpa using zero_le36 (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem leCoeff_eqEq_one_genPt {m : ℕ} (hm : m < n) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eqEqMulDivEq p K n ι) 1 m (genPt p
        (fun _ : ι => n) (NSEq.AlgEqGt K n ι) l) := fun j hj => by
  classical
  refine mem_eqEq_iff_coeff_mem_mulDiv_wdeg.2 fun J => ?_
  rw [NSEq13.genPt_dep_coeff_eq (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine mem_mulDiv ?_
    rw [← h, wdeg_one_single_one_eq_one, varWt_eq_pow_one_mul_divPow]
    simp [NSEq13.theoremVarTDep]
  · exact zero_mem _

private theorem algebraMap_alg_algEq_eq (a : K) :
    algebraMap K (Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n) a ∈ (eqEqEqGt p K n ι).F 0 :=
  mem_eqEq_iff_coeff_mem_wtLE_eq.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, wdeg_zero_mon_dep, MvPolynomial.algebraMap_eq]; exact alg_dep_mem_wtLE_dep a (by simp)
    · exact zero_mem _

private theorem leCoeff_eqEq_one_mapRing {m : ℕ} (hm : m < n) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eqEqEqGt p K n ι) 1 m (mapRingHomAlgEqGt p K n ι l) := fun j hj => by
  classical
  refine mem_eqEq_iff_coeff_mem_wtLE_eq.2 fun J => ?_
  simp only [mapRingHomAlgEqGt, WittPt.map, WittVector.map_coeff,
    NSEq13.genPt_dep_coeff_eq (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, wdeg_zero_mon_dep, sub_zero]
    exact alg_mem_wtLE _ (le_of_eq (by rw [varWt_eq_pow_one_mul_divPow]; simp [NSEq13.theoremVarTDep]))
  · exact zero_mem _

private theorem leCoeff_eqEq_one_genPt_eq_gt_algEq {m : ℕ} (hm : m < n) (l : ι) :
    NSAux32.LeCoeffMemMulPow (eqEqEqGt p K n ι) 1 m (genPt p
        (fun _ : ι => n) (NSEq.AlgEqGt K n ι) l) := fun j hj => by
  classical
  refine mem_eqEq_iff_coeff_mem_wtLE_eq.2 fun J => ?_
  rw [NSEq13.genPt_dep_coeff_eq (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, wdeg_one_single_one_eq_one, varWt_eq_pow_one_mul_divPow]
    exact one_alg_mem_wtLE_zero (by simp [NSEq13.theoremVarTDep])
  · exact zero_mem _

private theorem leCoeff_eqEq_eval₂HomMapAlgebraMap {m : ℕ} {z : ι → WittVector p (Alg (NSEq.AlgEqGt K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eqEqEqGt p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : NSAux32.LeCoeffMemMulPow (eqEqEqGt p K n ι) c m (NSEq.eval₂HomMapAlgebraMap p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine NSAux32.LeCoeffMemMulPow.aux16 fun a ha => ?_
  rw [NSEq.eval₂HomMapAlgebraMap, eval₂Hom_monomial]
  have h1 : NSAux32.LeCoeffMemMulPow (eqEqEqGt p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    NSAux32.LeCoeffMemMulPow.fn274 (fun w => algebraMap_alg_algEq_eq w) (P.coeff a)
  have h2 := leCoeff_prod_pow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono monotone_eqEq ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem leCoeff_eqEq_one_eval₂HomMapAlgebraMap {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    NSAux32.LeCoeffMemMulPow (eqEqMulDivEq p K n ι) 1 m
      (NSEq.eval₂HomMapAlgebraMap p K (addGenPtEq p K n ι) P - NSEq.eval₂HomMapAlgebraMap p K (mapRingHomAlgEqGt p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [NSEq.eval₂HomMapAlgebraMap, eval₂Hom_C, sub_self]; exact NSAux32.LeCoeffMemMulPow.trivObj
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : NSEq.eval₂HomMapAlgebraMap p K (addGenPtEq p K n ι) (P * X l) -
          NSEq.eval₂HomMapAlgebraMap p K (mapRingHomAlgEqGt p K n ι) (P * X l) =
        NSEq.eval₂HomMapAlgebraMap p K (addGenPtEq p K n ι) P * genPt p
            (fun _ : ι => n) (NSEq.AlgEqGt K n ι) l +
          (NSEq.eval₂HomMapAlgebraMap p K (addGenPtEq p K n ι) P - NSEq.eval₂HomMapAlgebraMap p K (mapRingHomAlgEqGt p K n
              ι) P) *
            mapRingHomAlgEqGt p K n ι l := by
      simp only [map_mul, NSEq.eval₂HomMapAlgebraMap, eval₂Hom_X', addGenPtEq, Pi.add_apply]
      ring
    rw [e]
    exact (((leCoeff_eqEq_zero _).mul (leCoeff_eqEq_one_genPt hm l)).aux409 (zero_add 1)).add
      ((hP.mul (leCoeff_eqEq_zero _)).aux409 (add_zero 1))

private theorem coeff_mem_wtGE {r : WittPt p κ (NSEq.AlgEqGt K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * divPowTheoremZeroLe p n) (hh : (p : ℝ) ^ j * divPowTheoremZeroLe p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ wtGEEqGtOneWtLE K r lo hi e := by
  have h1 : (r i).coeff j ∈ (wtGE p (fun _ : κ => n) K 1 lo ⊓ wtLE p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (NSEq13.theoremVarTDep i j hj), Submodule.mem_inf.2
      ⟨alg_dep_mem_wtGE _ (by rwa [varWt_eq_pow_one_mul_divPow]), alg_mem_wtLE _ (by rwa [varWt_eq_pow_one_mul_divPow])⟩, eq_one_coeff_one r _⟩
  have h := Submodule.mul_mem_mul h1
    (one_alg_mem_wtLE_zero (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem coeff_alg_algEq_eq {r : WittPt p κ (NSEq.AlgEqGt K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : Alg (NSEq.AlgEqGt K n ι)
        fun _ : ι => n) ∈ (eqEqEqGtWtGEMul K r c).F ((p : ℤ) ^ j) :=
  mem_eqEq_iff_coeff_mem_wtGE_mul.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, wdeg_zero_mon_dep, sub_zero, sub_zero]
      exact coeff_mem_wtGE i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) zero_le_divPow2))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem field_eq_gt_eval₂HomMapAlgebraMap_genPt_eq_gt (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    field42 p (fun _ : ι => n) K ((NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (eqEqEqGtWtGEMul K
          (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := NSEq.eval₂HomMapAlgebraMap p K (addGenPtEq p K n ι) (F i) - NSEq.eval₂HomMapAlgebraMap p K (mapRingHomAlgEqGt p
      K n ι) (F i)
  have hT : NSAux32.LeCoeffMemMulPow (eqEqEqGt p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (leCoeff_eqEq_eval₂HomMapAlgebraMap (fun l => (leCoeff_eqEq_one_mapRing hm l).add (leCoeff_eqEq_one_genPt_eq_gt_algEq hm l))
      c _ (hF i)).add (leCoeff_eqEq_eval₂HomMapAlgebraMap (leCoeff_eqEq_one_mapRing hm) c _ (hF i)).sub6
  have hG : NSAux32.LeCoeffMemMulPow (eqEqEqGtWtGEMul K
      (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    mem_eqEq4 (leCoeff_eqEq_one_eval₂HomMapAlgebraMap hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : NSAux32.LeCoeffMemMulPow (eqEqEqGtWtGEMul K
      (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (NSEq.eval₂HomMapAlgebraMap p K (mapRingHomAlgEqGt p K n ι) (F i)) := fun j' hj' => by
    rw [eval₂HomMapAlgebraMap_mapRing_eq_map, WittVector.map_coeff, one_mul]
    exact coeff_alg_algEq_eq (Nat.cast_nonneg c) i (by omega)
  simpa [G, field_eq_gt_eval₂HomMapAlgebraMap _ hj] using (hY.add hG) j (by omega)

private theorem field_eq_gt_eq_gt_eq_gt (hF : ∀ i, (F i).totalDegree ≤ c) (a : Mon fun _ : κ => n) :
    field42 p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (eqEqEqGtWtGEMul K (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prod_mem_pow_mem_sum_mem_mul _ a.support _ (fun v => a v) _ fun v _ =>
    field_eq_gt_eval₂HomMapAlgebraMap_genPt_eq_gt F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem wdeg_eq_mul (a : Mon fun _ : κ => n) :
    wdeg p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * divPowTheoremZeroLe p n := by
  rw [wdeg, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [varWt_eq_pow_one_mul_divPow]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem eq_gt_eq_gt_eval₂HomMapAlgebraMap_genPt_eq [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : Mon fun _ : ι => n) (a : Mon fun _ : κ => n) (h6 : t ≤ wdeg p 1 a)
    (hak : wdeg p 1 a ≤ k) {B : NSEq.AlgEqGt K n ι} (hB : B ∈ wtLE p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      wtGEEqGtOneWtLE K (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => n) K) (F i)) (t - wdeg p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [mul_eq_sum_mem2]
  refine sum_mem fun x hx => ?_
  have hx' : wdeg p 1 x.1 + wdeg p 1 x.2 = wdeg p 1 I := by
    rw [← wdeg_add_eq_wdeg_add_wdeg2, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := mem_eqEq_iff_coeff_mem_wtGE_mul.1 (field_eq_gt_eq_gt_eq_gt F c hF a) x.1
  rw [← wdeg_eq_mul] at h1
  have h3 := mul_mem_wtGE_add h1 (mem_wtLE_dep_sub x.2 hB)
  have hx1 : 0 ≤ wdeg p 1 x.1 := zero_le36 (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ wdeg p 1 x.2 := zero_le36 (ω := 1) (fun _ => zero_le_one) _
  have h8 : (c : ℝ) * wdeg p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact wtGE_le_wtGE (by linarith) hak (by linarith) h3

end expansion

theorem fintypeImp12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    NSEq.FintypeImpMvPolynomialWittVectorMon p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (eq_gt_eq_gt_eval₂HomMapAlgebraMap_genPt_eq F c hF k t b I a
      (mem_wtGE_dep_iff.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_wtLE_dep_iff.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end ExplicitBounds2.NSEqGtTeichmuller
