module
public import Arithmetic.CoreLib.JetTheory.ProdVarTDep
public import Arithmetic.CoreLib.JetTheory.PdegMapDomainOneOne

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSPred2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : Alg A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : Alg K dep →ₐ[K] A := aeval fun β => ν β.1.1 (oneOneSubOne β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_dep_eq_one (β : VarT dep) : gen dep K ν (X β) = ν β.1.1 (oneOneSubOne β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem one_mem_spanAbs_zero (h : ZeroConstantCoeffEq p T) : (1 : A) ∈ spanAbsExistsPdegEq p K T 0 :=
  Submodule.subset_span ⟨0, pdeg_zero_mon_dep_eq_zero, h.zero.symm⟩

theorem pow_mem_spanAbs_smul (h : ZeroConstantCoeffEq p T) {x : A} {w : ι → ℕ} (hx : x ∈ spanAbsExistsPdegEq p K T w) (s : ℕ) :
    x ^ s ∈ spanAbsExistsPdegEq p K T (s • w) := by
  induction s with
  | zero => simpa using one_mem_spanAbs_zero h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mul_mem4 K ih hx

theorem gen_dep_monomial_one_mem_spanAbs_pdegMap (h : ZeroConstantCoeffEq p T) (hν : ∀ l i, ν l i ∈ spanAbsExistsPdegEq p K T (Pi.single l (p ^ i))) (a : Mon dep) :
    gen dep K ν (monomial a 1) ∈ spanAbsExistsPdegEq p K T (pdegMapDomainOneOne p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [pdegMap_zero_mon_dep, monomial_zero', map_one, map_one]
    exact one_mem_spanAbs_zero h
  | add a b ha hb =>
    rw [pdegMap_add_eq_pdegMap, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mul_mem4 K ha hb
  | single v s =>
    rw [pdegMap_single_eq_single, ← X_pow_eq_monomial, map_pow, gen_dep_eq_one, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact pow_mem_spanAbs_smul h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : Mon dep | pdegMapDomainOneOne p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem gen_dep_monomial_one (a : Mon dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (pdegMapDomainOneOne p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_dep_zero : (1 : A) ∈ hom p dep K ν 0 := by
  have := gen_dep_monomial_one (p := p) (K := K) (ν := ν) (0 : Mon dep)
  rwa [pdegMap_zero_mon_dep, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_dep_add {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := eq_add2 ha
  rw [Set.mem_ofPred_eq, pdegMap_add_eq_pdegMap, show pdegMapDomainOneOne p b = w from hQ hb, show pdegMapDomainOneOne p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem pow_mem_dep_single (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : VarT dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := gen_dep_monomial_one (p := p) (K := K) (ν := ν) (Finsupp.single (oneOneSubOne v) s)
      rwa [pdegMap_single_eq_single, ← X_pow_eq_monomial, map_pow, gen_dep_eq_one, oneOne_eq] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using one_mem_dep_zero
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def Pred3 (P : Alg A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (pdeg p I)

omit [Fact p.Prime] [Fintype ι] in
theorem pred_one3 : Pred3 p K ν (1 : Alg A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, pdeg_zero_mon_dep_eq_zero]
    exact one_mem_dep_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem Pred3.mul {P R : Alg A dep} (hP : Pred3 p K ν P) (hR : Pred3 p K ν R) : Pred3 p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, pdeg_add_eq_pdeg_add_pdeg]
  exact mul_mem_dep_add (hP _) (hR _)

theorem pred_dep (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    Pred3 p K ν (eq35 p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (eq35 p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := pdeg_eq_single_pow c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (pow_mem_dep_single hν l i s) z

theorem pred_prod_mem_range (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    Pred3 p K ν (∏ l, ∏ i ∈ Finset.range M, eq35 p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => Pred3.mul) pred_one3 fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => Pred3.mul) pred_one3 fun i _ => pred_dep hp hν l i

theorem zero_eq_one (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : fn13 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem eq202 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : fn13 c n ξ x = fn13 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem frobenius_eq_pow_coeff {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem dep_intPt_dep_eq_dep_intPt [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (intPt p A z) (eq35 p dep c l i x) = fn13 c (dep l) (intPt p A z l) x := by
  have hx : (ev A dep (intPt p A z) : Alg A dep →+* A) (C x) = x := (ev A dep (intPt p A z)).commutes x
  refine (eq_map c _ (ev A dep (intPt p A z) : Alg A dep →+* A) _ _).trans ?_
  rw [hx]
  refine eq202 (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (intPt p A z l) = intPt p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, WittPt.frobIter, frobenius_eq_pow_coeff, map_pow, ← hz, frobenius_eq_pow_coeff]
  congr 1
  rw [genPt, WittVector.coeff_mk, dite_eq_left hk]
  exact eq_one_coeff_one _ _

omit [DecidableEq ι] in
theorem prod_varT_dep_one_one_eq {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : VarT dep, g β.1.1 (oneOneSubOne β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : VarT dep, g β.1.1 (oneOneSubOne β).1.2 = ∏ β : VarT dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm oneOneSubOne oneOne_eq) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : VarT dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v fn94 => ?_) fun v _ fn94 => hg _ _ (not_lt.1 fun h => fn94 ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 fn94
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem gen_dep_prodVar_dep [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (prodVarTDep p dep c K z) =
      ev A dep (intPt p A z) (∏ l, ∏ i ∈ Finset.range M, eq35 p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, dep_intPt_dep_eq_dep_intPt]
  rw [← prod_varT_dep_one_one_eq (fun l i => fn13 c (dep l) (intPt p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, zero_eq_one hc]) hM,
    prodVarTDep, map_prod]
  refine Finset.prod_congr rfl fun β _ => (eq_map c _ (gen dep K ν : Alg K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, gen_dep_eq_one, ← WittPt.map_intPt_eq_intPt (gen dep K ν : Alg K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constantCoeff_prodVar_dep_eq (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (prodVarTDep p dep c K z) = 1 := by
  rw [prodVarTDep, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [eq_map, constantCoeff_X, zero_eq_one hc]

end CoreLib.JetTheory.Jet.NSPred2
