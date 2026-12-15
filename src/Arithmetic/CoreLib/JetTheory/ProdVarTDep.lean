module
public import Arithmetic.CoreLib.JetTheory.ZeroConstantCoeffEq
public import Arithmetic.CoreLib.JetTheory.EqMap
import Arithmetic.CoreLib.JetTheory.MapRenameAlg
import Arithmetic.CoreLib.JetTheory.CarrierEqAbsZeroConstantOneMem

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def eq35 (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : Alg A dep :=
  fn13 c (dep l) (WittPt.frobIter (fun _ => i) (genPt p dep A) l) (C ν)

section fn13
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem eq202 (h : ∀ k < n, ξ.coeff k = η.coeff k) : fn13 c n ξ ν = fn13 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem sum_mem_range_pow_mul_zero_pow (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem eq_one7 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : fn13 c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, sum_mem_range_pow_mul_zero_pow hc]

private theorem pow_eq_one2 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : fn13 c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ fn13 c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, eq_map,
      eq_one7 hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end fn13

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem genPt_dep_coeff_eq_aux (l : ι) (k : ℕ) (h : k < dep l) : (genPt p dep A l).coeff k = X (NSEq22.aux45 l k h) :=
  NSEq22.genPt_dep_coeff_eq_dep (NSEq22.aux45 l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem dep_eq_dep_frobIter (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : WittPt p ι S) :
    ev A dep z (eq35 p dep c l i ν) = fn13 c (dep l) (WittPt.frobIter (fun _ => i) z l) (algebraMap A S ν) := by
  have h := eq_map c (dep l) (ev A dep z : Alg A dep →+* S) (WittPt.frobIter (fun _ => i) (genPt p dep A) l) (C ν)
  have hC : (ev A dep z : Alg A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (eq202 fun k hk => ?_)
  rw [WittVector.map_coeff, NSEq22.frobIter_coeff_eq_coeff_pow (NSEq22.eq_zero38 hp _), NSEq22.frobIter_coeff_eq_coeff_pow (NSEq22.eq_zero38 hp _),
    map_pow, genPt_dep_coeff_eq_aux l k hk, RingHom.coe_coe, eq_one_coeff_one]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem dep_eq_prod_fin (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    eq35 p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (NSEq22.aux45 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [eq35, fn13, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [NSEq22.frobIter_coeff_eq_coeff_pow (NSEq22.eq_zero38 hp _), genPt_dep_coeff_eq_aux l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem dep_mem_dep {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    eq35 p dep c l i ν ∈ NSEq22.Eq2 p dep Φ := by
  rw [dep_eq_prod_fin hp]
  refine prod_mem fun k _ => sum_mem fun j _ => NSEq22.monomial_mem_dep ?_
  have e : pdeg p (Finsupp.single (NSEq22.aux45 l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [NSEq22.pdeg_single_aux_eq, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem dep_pow_dep_eq (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    eq35 p dep c l i ν ^ p ^ dep l = 1 :=
  pow_eq_one2 hc (NSEq22.eq_zero38 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_dep_eq_dep (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (eq35 p dep c l i ν) = eq35 p dep c l (i + 1) ν := by
  rw [← genPt_eq (p := p) (expand p _), ← NSEq22.dep_frobIter_eq_gt hp, dep_eq_dep_frobIter hp]
  rfl

omit [Fintype ι] in
private theorem dep_zero_coeff_single (hc : ZeroEqOneEqOne p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : VarT dep) :
    (eq35 p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (NSEq22.aux45 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← sum_mem_range_pow_mul_zero_pow (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have h6 : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (NSEq22.aux45 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : Alg A dep).coeff
        (Finsupp.single v 1) = if NSEq22.aux45 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [dep_eq_prod_fin hp, NSEq22.prod_mem_coeff_single v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => h6 k]
  obtain ⟨⟨l', k'⟩, fn94⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', fn94⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : VarT dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : VarT dep => u.1.1) e).symm

end fac

theorem zeroConstant_dep {c : ℕ → ℕ} (hc : ZeroEqOneEqOne p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : ZeroConstantCoeffEq p (eq35 p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← zero_eq5 (p := p), dep_eq_dep_frobIter hp]
    refine eq_one7 hc.zero fun k => ?_
    rw [NSEq22.frobIter_coeff_eq_coeff_pow hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [dep_eq_dep_frobIter hp, dep_eq_dep_frobIter hp, dep_eq_dep_frobIter hp, NSEq22.frobIter_add_eq_frobIter_add_frobIter, Pi.add_apply]
    exact hc.add S (NSEq22.eq_zero38 hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem pdeg_eq_single_pow (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : Mon dep)
    (hI : (eq35 p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, pdeg p I = Pi.single l (p ^ i * s) ∧ (eq35 p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ NSEq22.closureAbsExists (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := NSEq22.eq_smul_and_eq h0 (dep_mem_dep hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem ZeroConstantCoeffEq.zeroConstant_and_expand_eq {A : Type} [CommRing A] (hp : (p : A) = 0) {T : Alg A dep} (h : ZeroConstantCoeffEq p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : Alg A dep, ZeroConstantCoeffEq p T' ∧ expand p T' = T :=
  NSEq22.zeroConstant_and_expand_eq hp h h1

private theorem ZeroConstantCoeffEq.mem_spanAbs_single_pow {c : ℕ → ℕ} (hc : ZeroEqOneEqOne p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : Alg A dep} (h : ZeroConstantCoeffEq p T) :
    ∃ (ν : ι → A) (T' : Alg A dep), (∀ l, ν l ∈ spanAbsExistsPdegEq p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      ZeroConstantCoeffEq p T' ∧ (∀ I, T'.coeff I ∈ spanAbsExistsPdegEq p K T (p • pdeg p I)) ∧
      T = expand p T' * ∏ l, eq35 p dep c l 0 (ν l) := by
  have := NSEq22.gradedMonoid_spanAbs K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (NSEq22.aux45 l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ spanAbsExistsPdegEq p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := NSEq22.coeff_mem_spanAbs_pdeg (p := p) K T (Finsupp.single (NSEq22.aux45 l 0 h0) 1)
      rwa [NSEq22.pdeg_single_aux_eq, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact NSEq22.coeff_single_aux_zero hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, ZeroConstantCoeffEq p (eq35 p dep c l 0 (ν l)) := fun l => zeroConstant_dep hc hp l 0 (hnil l)
  set G : Alg A dep := ∏ l, eq35 p dep c l 0 (ν l) with hG
  have h8 : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, NSEq22.prod_mem_coeff_single v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => dep_zero_coeff_single hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (NSEq22.coeff_single_aux_one hp h v.1.1 h0 v.1.2 v.2).symm
  have h9 : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : Alg A dep := ∏ l, eq35 p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), dep_pow_dep_eq hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have z1 : ZeroConstantCoeffEq p (T * H) :=
    (NSEq22.carrierEqAbsZeroConstantOne_mem' p dep A).mul_mem h (prod_mem fun l _ => pow_mem (NSEq22.mem_carrierEq_dep_iff.2 (hfac l)) _)
  have hiso : T * H ∈ NSEq22.Eq2 p dep (spanAbsExistsPdegEq p K T) :=
    (NSEq22.Eq2 p dep _).mul_mem (NSEq22.coeff_mem_spanAbs_pdeg K T) (prod_mem fun l _ => pow_mem (dep_mem_dep hp (hmem l)) _)
  have h6 : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := NSEq22.mul_coeff_single_one v (T * H) G
    rw [hT, h9, z1.zero, mul_one, one_mul, h8] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := z1.zeroConstant_and_expand_eq hp h6
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← NSEq22.pdeg_smul_eq_smul]
  exact hiso _

theorem ZeroConstantCoeffEq.aux228 {c : ℕ → ℕ} (hc : ZeroEqOneEqOne p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : Alg A dep} (h : ZeroConstantCoeffEq p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ pdeg p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ spanAbsExistsPdegEq p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, eq35 p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := NSEq22.eq_zero38 (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := NSEq22.one_le_pdeg hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨x2, T', hmem, hnil, hT', hcoeff, e⟩ := h.mem_spanAbs_single_pow hc K hp
    have hle : ∀ w, spanAbsExistsPdegEq p K T' w ≤ spanAbsExistsPdegEq p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ pdeg p I l → T'.coeff I = 0 := fun I l hl => by
      have : spanAbsExistsPdegEq p K T (p • pdeg p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, tendstoAtTop, rfl⟩
        refine hM J l ?_
        rw [tendstoAtTop, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, h8, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (x2 l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact h8 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expand_dep_eq_dep hp l i (ν l i)]
      rfl

variable (p dep) in
def prodVarTDep (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : Alg K dep :=
  ∏ β : VarT dep, fn13 c (dep β.1.1) (intPt p (Alg K dep) z β.1.1) (X β)

end CoreLib.JetTheory.Jet
