import Arithmetic.DimCount.WeightEqGtMul
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

open MvPolynomial CoreLib.JetTheory.Jet

noncomputable section
namespace Arithmetic2.DimCount
namespace NSAevalOneEq

section Lift
variable (p m : ℕ)

def zeroSucc_posDefOneEqFin : VarT (constDep 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def oneEqAndOneNe (l : Fin 3) (v : VarT (constDep 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : Mon (constDep 3 (m + 1)) →+ Mon (constDep 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (oneZeroSucc_pos m)).comp (Finsupp.weight (oneEqAndOneNe p m 1)) +
    (Finsupp.singleAddHom (zeroSucc_posDefOneEqFin m)).comp (Finsupp.weight (oneEqAndOneNe p m 2))

theorem lift_eq_add_single (a : Mon (constDep 3 (m + 1))) :
    lift p m a = a + Finsupp.single (oneZeroSucc_pos m) (Finsupp.weight (oneEqAndOneNe p m 1) a) +
      Finsupp.single (zeroSucc_posDefOneEqFin m) (Finsupp.weight (oneEqAndOneNe p m 2) a) := rfl

theorem oneEq_oneZero_eq_zero (l : Fin 3) : oneEqAndOneNe p m l (oneZeroSucc_pos m) = 0 := by simp [oneEqAndOneNe, oneZeroSucc_pos]

theorem oneEq_zeroSucc_eq_zero (l : Fin 3) : oneEqAndOneNe p m l (zeroSucc_posDefOneEqFin m) = 0 := by
  simp [oneEqAndOneNe, zeroSucc_posDefOneEqFin]

theorem oneZero_ne_zeroSucc : oneZeroSucc_pos m ≠ zeroSucc_posDefOneEqFin m := by
  intro h
  have := congrArg (fun v : VarT (constDep 3 (m + 1)) => v.1.1) h
  simp [oneZeroSucc_pos, zeroSucc_posDefOneEqFin] at this

theorem weight_oneEq_lift_eq (l : Fin 3) (a : Mon (constDep 3 (m + 1))) :
    Finsupp.weight (oneEqAndOneNe p m l) (lift p m a) = Finsupp.weight (oneEqAndOneNe p m l) a := by
  simp [lift_eq_add_single, Finsupp.weight_single, oneEq_oneZero_eq_zero, oneEq_zeroSucc_eq_zero]

theorem injective_lift : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (zeroSucc_posDefOneEqFin m) (Finsupp.weight (oneEqAndOneNe p m 2) b) -
      Finsupp.single (oneZeroSucc_pos m) (Finsupp.weight (oneEqAndOneNe p m 1) b)) ?_
  intro a
  simp only [weight_oneEq_lift_eq]
  rw [lift_eq_add_single, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def mapDomainAlgHomLiftTheorem : Alg K (constDep 3 (m + 1)) →ₐ[K] Alg K (constDep 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem mapDomain_monomial_eq_monomial (a : Mon (constDep 3 (m + 1))) (c : K) :
    mapDomainAlgHomLiftTheorem p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single

theorem mapDomain_coeff_lift_eq (F : Alg K (constDep 3 (m + 1))) (a : Mon (constDep 3 (m + 1))) :
    (mapDomainAlgHomLiftTheorem p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [mapDomain_monomial_eq_monomial, coeff_monomial, coeff_monomial]
    simp only [(injective_lift p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem mapDomain_eq_mul_oneZero (v : VarT (constDep 3 (m + 1))) : mapDomainAlgHomLiftTheorem p m K (X v) =
    X v * X (oneZeroSucc_pos m) ^ oneEqAndOneNe p m 1 v * X (zeroSucc_posDefOneEqFin m) ^ oneEqAndOneNe p m 2 v := by
  rw [X, mapDomain_monomial_eq_monomial, lift_eq_add_single, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem genPt_one_coeff_one_eq {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (genPt p dep K l).coeff j =
      (if h : j < dep l then X (σ := VarT dep) ⟨(l, j), h⟩ else 0 : Alg K dep) := rfl

end Lift

section Weight
variable (p m : ℕ)

theorem weight_eq_gt_sub {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ)
    (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a =
      (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def oneEqOneSub : VarT (constDep 3 (m + 1)) → ℤ := fun v =>
  (oneEqAndOneNe p m 1 v : ℤ) - if v = oneZeroSucc_pos m then 1 else 0

theorem oneEq_eq_one_eq_one_eq_zero (v : VarT (constDep 3 (m + 1))) :
    oneEqOneSub p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have fn94 : v = oneZeroSucc_pos m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [oneEqOneSub, oneEqAndOneNe, fn94]
  split_ifs <;> simp_all

theorem weight_oneEq_lift_eq_sub_oneZero (a : Mon (constDep 3 (m + 1))) :
    Finsupp.weight (oneEqOneSub p m) (lift p m a) = -(a (oneZeroSucc_pos m) : ℤ) := by
  unfold oneEqOneSub
  rw [weight_eq_gt_sub, weight_oneEq_lift_eq, lift_eq_add_single]
  simp [(oneZero_ne_zeroSucc m).symm]

def zeroSucc_posVarT : VarT (constDep 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def oneEqPowOne (e : ℕ) : VarT (constDep 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = zeroSucc_posVarT m then (e + 1 : ℤ) else 0

theorem oneEq_eq_one_eq (e : ℕ) (v : VarT (constDep 2 (m + 1))) :
    oneEqPowOne p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have fn94 : v = zeroSucc_posVarT m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [oneEqPowOne, fn94]
  split_ifs <;> simp_all

theorem weight_oneEq_eq_pdeg (e : ℕ) (a : Mon (constDep 2 (m + 1))) :
    Finsupp.weight (oneEqPowOne p m e) a = (pdeg p a 0 : ℤ) - a (zeroSucc_posVarT m) * (e + 1) := by
  unfold oneEqPowOne
  rw [weight_eq_gt_sub]
  rfl

end Weight

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem map_mapDomain_alg_constDep (l : Fin 3) (v : VarT (constDep 3 (m + 1)))
    (fn94 : v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX : ∀ j (hj : j < m + 1), mapDomainAlgHomLiftTheorem p m K (X (NSEq13.theoremVarTDep l j hj)) =
      X v ^ (if j = 0 then 0 else p ^ j) * X (NSEq13.theoremVarTDep l j hj)) :
    WittVector.map (mapDomainAlgHomLiftTheorem p m K : Alg K (constDep 3 (m + 1)) →+* Alg K (constDep 3 (m + 1)))
      (genPt p (constDep 3 (m + 1)) K l) =
      WittVector.teichmuller p (X v) * NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff]
  simp only [genPt_one_coeff_one_eq, NSAux32.eqGtEq, WittVector.coeff_mk]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst fn94
      simp [NSEq13.theoremVarTDep]
    · simp [NSEq13.theoremVarTDep, hj.ne']
  · simp [h, show j ≠ 0 by omega]

theorem map_mapDomain_alg_constDep_add_one_ringHom :
    WittVector.map (mapDomainAlgHomLiftTheorem p m K : Alg K (constDep 3 (m + 1)) →+* Alg K (constDep 3 (m + 1)))
      (genPt p (constDep 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (oneZeroSucc_pos m)) * NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 1).coeff :=
  map_mapDomain_alg_constDep p m K 1 (oneZeroSucc_pos m) rfl fun j hj => by
    rw [mapDomain_eq_mul_oneZero]
    split_ifs with h0 <;> simp [oneEqAndOneNe, NSEq13.theoremVarTDep, h0, oneZeroSucc_pos, mul_comm]

theorem map_mapDomain_alg_constDep2 :
    WittVector.map (mapDomainAlgHomLiftTheorem p m K : Alg K (constDep 3 (m + 1)) →+* Alg K (constDep 3 (m + 1)))
      (genPt p (constDep 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (zeroSucc_posDefOneEqFin m)) *
        NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 2).coeff :=
  map_mapDomain_alg_constDep p m K 2 (zeroSucc_posDefOneEqFin m) rfl fun j hj => by
    rw [mapDomain_eq_mul_oneZero]
    split_ifs with h0 <;> simp [oneEqAndOneNe, NSEq13.theoremVarTDep, h0, zeroSucc_posDefOneEqFin, mul_comm]

def eqGtGenPtConstDep (f : ℕ) : WittVector p (Alg K (constDep 3 (m + 1))) :=
  NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 1).coeff *
    NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 2).coeff ^ f

def oneEqZeroOneEq (e f : ℕ) (v : VarT (constDep 2 (m + 1))) : Alg K (constDep 3 (m + 1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (oneZeroSucc_pos m) ^ e * X (zeroSucc_posDefOneEqFin m) else (eqGtGenPtConstDep p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem eqGt_coeff_zero_eq_one (f : ℕ) : (eqGtGenPtConstDep p m K f).coeff 0 = 1 := by
  simp [eqGtGenPtConstDep, WittVector.mul_coeff_zero, NSAux32.NSEqGtEq3.pow_coeff_zero_eq, NSAux32.eqGtEq]

theorem truncate_add_one_eqGt_eq_gt_aeval (e f : ℕ) :
    WittVector.truncate (m + 1) (NSAux32.eqGtEq p fun i =>
      aeval (oneEqZeroOneEq p m K e f) ((genPt p (constDep 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (eqGtGenPtConstDep p m K f) := by
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | h6
  · simp [NSAux32.eqGtEq, eqGt_coeff_zero_eq_one]
  · simp only [NSAux32.eqGtEq, WittVector.coeff_mk, h6.ne', ite_false, genPt_one_coeff_one_eq, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [oneEqZeroOneEq, h6.ne']

theorem truncate_add_one_teichmuller_oneZero_mul_eqGt [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (oneZeroSucc_pos m)) *
      NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 1).coeff) ^ e *
        (WittVector.teichmuller p (X (zeroSucc_posDefOneEqFin m)) *
          NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (oneZeroSucc_pos m) ^ e * X (zeroSucc_posDefOneEqFin m)) *
        eqGtGenPtConstDep p m K f ^ e) := by
  set a := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (oneZeroSucc_pos m) : Alg K (constDep 3 (m + 1))))
  set b := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (zeroSucc_posDefOneEqFin m) : Alg K (constDep 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 2).coeff)
  have hcoeff : (NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by
    simp [NSAux32.eqGtEq]
  have h6 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [NSAux32.NSEqGtEq3.truncate_add_one_pow_eq_truncate_add hcoeff, hef, ← NSAux32.NSEqGtEq3.truncate_add_one_pow_eq_truncate_add hcoeff 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [h6]
    _ = _ := by simp only [a, b, c, d, eqGtGenPtConstDep, map_mul, map_pow]; ring

private theorem coeff_eq_map_ringHom {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (x : WittVector p R) (j : ℕ) :
    φ (x.coeff j) = (WittVector.map (φ : R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm

theorem mapDomain_comp_eq_aeval [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (mapDomainAlgHomLiftTheorem p m K).comp (ev K _ (fn278 p K m e)) =
      (aeval (oneEqZeroOneEq p m K e f)).comp (fn282 p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, fn282, fn278, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have h6 : aeval (oneEqZeroOneEq p m K e f) ((genPt p (constDep 2 (m + 1)) K 0).coeff 0) =
        X (oneZeroSucc_pos m) ^ e * X (zeroSucc_posDefOneEqFin m) := by
      simp only [genPt_one_coeff_one_eq, show 0 < constDep 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [oneEqZeroOneEq]
    rw [coeff_eq_map_ringHom, coeff_eq_map_ringHom, map_mul, map_pow, map_mapDomain_alg_constDep_add_one_ringHom, map_mapDomain_alg_constDep2, map_mul, map_pow,
      WittVector.map_teichmuller, NSAux32.map_eqGt_eq_eqGt_eq_gt]
    refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 ?_ j hjm
    rw [truncate_add_one_teichmuller_oneZero_mul_eqGt p m K e f hef]
    simp only [RingHom.coe_coe, h6, map_mul, map_pow, truncate_add_one_eqGt_eq_gt_aeval]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, genPt_one_coeff_one_eq,
      show j < constDep 3 (m + 1) 0 from hjm, dite_true]
    refine (mapDomain_eq_mul_oneZero p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [oneEqAndOneNe, oneEqZeroOneEq]

theorem leCoeff_eqCarrier_oneEq_one (f : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)) 1 m (eqGtGenPtConstDep p m K f) := by
  have hu : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)) 1 m
      (NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 1).coeff) := fun j _ =>
    eqGt_genPt_coeff_mem (dep := constDep 3 (m + 1)) 1 (c := fun j => 1 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj hj0 => by rw [oneEq_eq_one_eq_one_eq_zero p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu' : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)) 0 m
      (NSAux32.eqGtEq p (genPt p (constDep 3 (m + 1)) K 2).coeff) := fun j _ =>
    eqGt_genPt_coeff_mem (dep := constDep 3 (m + 1)) 2 (c := fun j => 0 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj _ => by rw [oneEq_eq_one_eq_one_eq_zero p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).aux409 (by ring)

theorem oneEq_mem_eqCarrier_oneEq (e f : ℕ) (v : VarT (constDep 2 (m + 1))) :
    oneEqZeroOneEq p m K e f v ∈ (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)).F (oneEqPowOne p m e v) := by
  rw [oneEq_eq_one_eq]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)).mul
        (NSAux32.RFiltration.pow _ (NSAux32.mem_eqCarrier (R := K) (oneEqOneSub p m) (oneZeroSucc_pos m)) e)
        (NSAux32.mem_eqCarrier (R := K) (oneEqOneSub p m) (zeroSucc_posDefOneEqFin m))
      convert h using 2
      · rw [oneEq_eq_one_eq_one_eq_zero p m (oneZeroSucc_pos m), oneEq_eq_one_eq_one_eq_zero p m (zeroSucc_posDefOneEqFin m)]
        simp [h0, hj, oneZeroSucc_pos, zeroSucc_posDefOneEqFin]
      · simp [oneEqZeroOneEq, h0, hj]
    · convert leCoeff_eqCarrier_oneEq_one p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [oneEqZeroOneEq, h0, hj]
  · convert NSAux32.mem_eqCarrier (R := K) (oneEqOneSub p m)
      (⟨(0, v.1.2), v.2⟩ : VarT (constDep 3 (m + 1))) using 2
    · rw [oneEq_eq_one_eq_one_eq_zero p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [oneEqZeroOneEq, h0]

theorem aeval_oneEq_mem_eqCarrier (e f g : ℕ) (Q : Alg K (constDep 2 (m + 1))) (hQ : MemSupportAdd p K m e g Q) :
    aeval (oneEqZeroOneEq p m K e f) (fn282 p K m e Q) ∈
      (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)).F (-(g : ℤ)) := by
  refine NSAux32.RFiltration.aeval_mem3 _ (NSAux32.monotone_eqCarrier4 _) (fun c => ?_) (oneEqPowOne p m e) _ _ _
    (fun v _ => oneEq_mem_eqCarrier_oneEq p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using NSAux32.mem_eqCarrier_zero3 (R := K) (oneEqOneSub p m) c
  · have h := hQ a ha
    rw [weight_oneEq_eq_pdeg, zeroSucc_posVarT]
    zify at h
    linarith

end Locus

end NSAevalOneEq

open NSAevalOneEq in
theorem factPrime3 : FactPrimeField29 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := ev K _ (fn278 p K m e) Q
  have hmem : mapDomainAlgHomLiftTheorem p m K F ∈ (NSAux32.eqCarrierEqAbsMem K (oneEqOneSub p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (mapDomain_comp_eq_aeval p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact aeval_oneEq_mem_eqCarrier p m K e f g Q hQ
  refine NSEq30.pow_dvd fun a ha => ?_
  have hlift : lift p m a ∈ (mapDomainAlgHomLiftTheorem p m K F).support := by
    rwa [mem_support_iff, mapDomain_coeff_lift_eq, ← mem_support_iff]
  have h6 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hmem _ hlift
  rw [weight_oneEq_lift_eq_sub_oneZero] at h6
  omega

end Arithmetic2.DimCount
