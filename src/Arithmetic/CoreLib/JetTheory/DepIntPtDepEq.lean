module
public import Arithmetic.CoreLib.JetTheory.ProdVarTDep
public import Arithmetic.CoreLib.JetTheory.FrobeniusEqPowCoeffEqCoeffPow
public import Arithmetic.CoreLib.JetTheory.ProdMemCoeffSub

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSDepLeMem
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def fn154 (l : ι) (k : ℕ) (h : k < dep l) : VarT dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem genPt_dep_coeff_eq_dep (l : ι) {k : ℕ} (h : k < dep l) : (genPt p dep A l).coeff k = X (fn154 l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem zeroConstant_prod_mem {α : Type} (s : Finset α) {T : α → Alg A dep} (h : ∀ i ∈ s, ZeroConstantCoeffEq p (T i)) :
    ZeroConstantCoeffEq p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem eq202 {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    fn13 c n ξ ν = fn13 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem frobIter_eq_gt_genPt (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (WittPt.frobIter (fun _ => i) (genPt p dep A) l).coeff k = X (fn154 l k hk) ^ p ^ i := by
  have hp' : (p : Alg A dep) = 0 := by rw [← map_natCast (C : A →+* Alg A dep), hp, map_zero]
  rw [WittPt.frobIter, frobenius_eq_pow_coeff_eq_coeff_pow hp', genPt_dep_coeff_eq_dep l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem dep_eq_dep_map {S : Type} [CommRing S] [Algebra A S] (φ : Alg A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (eq35 p dep c l i ν) = fn13 c (dep l)
      (WittVector.map (φ : Alg A dep →+* S) (WittPt.frobIter (fun _ => i) (genPt p dep A) l)) (algebraMap A S ν) := by
  have := eq_map c (dep l) (φ : Alg A dep →+* S) (WittPt.frobIter (fun _ => i) (genPt p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem dep_intPt_dep_eq (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (intPt p A z) (eq35 p dep c l i ν) = fn13 c (dep l) (z l : WittVector p A) ν := by
  rw [dep_eq_dep_map]
  refine eq202 (fun k hk => ?_) ν
  rw [WittVector.map_coeff, frobIter_eq_gt_genPt hp l i hk, RingHom.coe_coe, map_pow, eq_one_coeff_one,
    ← frobenius_eq_pow_coeff_eq_coeff_pow hp]
  exact congrArg (·.coeff k) (frobenius_eq_pow_wittVector (p := p) (S := A) (z l) i)

theorem aeval_eq_gt_eq {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem dep_coeff_single_zero_pow_eq (hc : ZeroEqOneEqOne p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (eq35 p dep c l i ν).coeff (Finsupp.single (fn154 l 0 hl) (p ^ i)) = ν := by
  rw [← aeval_eq_gt_eq, dep_eq_dep_map, eq_sum_mem_range_pow_mul_coeff hc.zero hl]
  · rw [WittVector.map_coeff, frobIter_eq_gt_genPt hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (pow_ne_zero2 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : fn154 l k hk' ≠ fn154 l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [frobIter_eq_gt_genPt hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (pow_ne_zero2 i)]
    · have hp' : (p : Alg A dep) = 0 := by rw [← map_natCast (C : A →+* Alg A dep), hp, map_zero]
      have h0 : (genPt p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [WittPt.frobIter, frobenius_eq_pow_coeff_eq_coeff_pow              hp', h0, zero_pow (pow_ne_zero2 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_add_eq_pdeg_add_pdeg (I J : Mon dep) : pdeg p (I + J) = pdeg p I + pdeg p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_zero_mon_dep_eq_zero : pdeg p (0 : Mon dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_single_one_eq_one_eq_pow (v : VarT dep) (e : ℕ) : pdeg p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [pdeg, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_single_zero_eq {l : ι} (hl : 0 < dep l) (e : ℕ) : pdeg p (Finsupp.single (fn154 l 0 hl) e) = Pi.single l e := by
  simpa [fn154] using pdeg_single_one_eq_one_eq_pow (p := p) (fn154 l 0 hl) e

omit [Fintype ι] in
theorem pdeg_ne_zero {I : Mon dep} (hI : I ≠ 0) : pdeg p I ≠ 0 := by
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, pdeg_add_eq_pdeg_add_pdeg, pdeg_single_one_eq_one_eq_pow] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (pow_ne_zero2 _) fn94

section field17
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : fn2 K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem zeroAdd_mon_dep_eq (hR : ZeroAddImp R) : ZeroAddImp fun I : Mon dep => R (pdeg p I) :=
  ⟨by rw [pdeg_zero_mon_dep_eq_zero]; exact hR.zero, fun a b w w' h h' => by rw [pdeg_add_eq_pdeg_add_pdeg]; exact hR.add _ _ _ _ h h'⟩

theorem pred_dep (hp : (p : A) = 0) (hR : ZeroAddImp R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.Pred3 (fun I => R (pdeg p I)) (eq35 p dep c l i ν) := by
  intro I
  by_cases hI : (eq35 p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := pdeg_eq_single_pow c hp l i ν I hI
  have := F.mul_mem3 (F.pow_mem_pow2 hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem dep_coeff_single_zero (hc : ZeroEqOneEqOne p c) (hp : (p : A) = 0) (hR : ZeroAddImp R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (eq35 p dep c l' i' ν).coeff (Finsupp.single (fn154 l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [dep_coeff_single_zero_pow_eq hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (eq35 p dep c l' i' ν).coeff (Finsupp.single (fn154 l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := pdeg_eq_single_pow c hp l' i' ν _ hI
  rw [pdeg_single_zero_eq] at hs
  have hll : l' = l := by
    by_contra h6
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' h6] at this
    exact pow_ne_zero2 i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have h6 : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (pow_ne_zero2 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.mul_mem3 (F.mul (fun w w' => hR' _ _ w w' (h6 _ ?_) (h6 _ (pow_ne_zero2 _))) ?_ hν) z
    · exact mul_ne_zero (pow_ne_zero2 _) s.succ_ne_zero
    · have := F.pow_mem_pow2 hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem prod_mem_dep_coeff (hc : ZeroEqOneEqOne p c) (hp : (p : A) = 0) (hR : ZeroAddImp R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, eq35 p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (fn154 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := fn2.Pred3.prod_mem_coeff_sub (P' := fun I => R' (pdeg p I)) (zeroAdd_mon_dep_eq hR)
    (fun I J w w' hI tendstoAtTop h h' => by rw [pdeg_add_eq_pdeg_add_pdeg]; exact hR' _ _ _ _ (pdeg_ne_zero hI) (pdeg_ne_zero tendstoAtTop) h h') s
    (fun a ha => pred_dep (c := c) hp hR (hν a ha)) (fun a ha => (zeroConstant_dep hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (fn154 l 0 hl) (p ^ i)) (by simpa using pow_ne_zero2 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => dep_coeff_single_zero hc hp hR hR' hl i (hν a ha)
  rw [pdeg_single_zero_eq] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end field17

end CoreLib.JetTheory.Jet.NSDepLeMem
