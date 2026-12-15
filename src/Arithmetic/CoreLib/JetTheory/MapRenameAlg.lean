module
public import Arithmetic.CoreLib.JetTheory.ZeroConstantCoeffEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq22
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem frobenius_coeff_eq_coeff (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem frobenius_eq_pow_coeff2 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', frobenius_coeff_eq_coeff hp, ih, ← pow_mul, ← pow_succ]

theorem frobIter_coeff_eq_coeff_pow (hp : (p : S) = 0) (i : ι → ℕ) (z : WittPt p ι S) (l : ι) (k : ℕ) :
    (WittPt.frobIter i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  frobenius_eq_pow_coeff2 hp _ _ _

theorem frobIter_add_eq_frobIter_add_frobIter (i : ι → ℕ) (x y : WittPt p ι S) : WittPt.frobIter i (x + y) = WittPt.frobIter i x + WittPt.frobIter i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem eq_zero38 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem genPt_dep_coeff_eq_dep (v : VarT dep) : (genPt p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [genPt, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem dep_frobIter_eq_gt (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : WittPt p ι S) (Q : Alg A dep) :
    ev A dep (WittPt.frobIter (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (WittPt.frobIter (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [eq_one_coeff_one, frobIter_coeff_eq_coeff_pow (eq_zero38 hp S), AlgHom.comp_apply, expand_X, map_pow, eq_one_coeff_one, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def mapRenameAlg (b : Bool) : WittPt p ι (MvPolynomial (Bool × VarT dep) A) :=
  WittPt.map ((rename (Prod.mk b) : Alg A dep →ₐ[A] _) : Alg A dep →+* MvPolynomial (Bool × VarT dep) A) (genPt p dep A)

theorem map_expand_eq_bool (hp : (p : A) = 0) (b : Bool) :
    WittPt.map ((expand p (σ := Bool × VarT dep) (R := A) :) : _ →+* _) (mapRenameAlg p dep A b) =
      WittPt.frobIter (fun _ => 1) (mapRenameAlg p dep A b) := by
  funext l
  ext1 k
  rw [frobIter_coeff_eq_coeff_pow (eq_zero38 hp _)]
  simp only [WittPt.map, mapRenameAlg, WittVector.map_coeff, genPt, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : Alg A dep) = X (b, (⟨(l, k), h⟩ : VarT dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem dep_add_eq_dep {T : Alg A dep}
    (h : ev A dep (mapRenameAlg p dep A false + mapRenameAlg p dep A true) T =
      ev A dep (mapRenameAlg p dep A false) T * ev A dep (mapRenameAlg p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : WittPt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × VarT dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (WittPt.map (ψ : _ →+* S) (mapRenameAlg p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (genPt p dep A l).coeff k = X ⟨(l, k), k.2⟩ := genPt_dep_coeff_eq_dep ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, WittPt.map, mapRenameAlg, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := eq152 (K := A) (hψ false)
  have hy := eq152 (K := A) (hψ true)
  have hxy : ev A dep (WittPt.map (ψ : _ →+* S) (mapRenameAlg p dep A false) +
      WittPt.map (ψ : _ →+* S) (mapRenameAlg p dep A true)) = ev A dep (x + y) :=
    eq152 fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, eq_map_ringHom, eq_map_ringHom, eq_map_ringHom, WittPt.map_add_eq_map, hx, hy, hxy] at this
  exact this

theorem expand_eq {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra fn94
    have h6 : a v ≠ 0 := fun h0 => fn94 (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h6))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 fn94).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem zeroConstant (hp : (p : A) = 0) {T : Alg A dep} (h : ZeroConstantCoeffEq p (expand p T)) : ZeroConstantCoeffEq p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := dep_add_eq_dep <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, eq_map_ringHom, eq_map_ringHom, eq_map_ringHom, WittPt.map_add_eq_map, map_expand_eq_bool hp, map_expand_eq_bool hp, ← frobIter_add_eq_frobIter_add_frobIter,
      dep_frobIter_eq_gt hp, dep_frobIter_eq_gt hp, dep_frobIter_eq_gt hp, h.add]

theorem zeroConstant_and_expand_eq [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : Alg A dep}
    (h : ZeroConstantCoeffEq p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : Alg A dep, ZeroConstantCoeffEq p T' ∧ expand p T' = T := by
  have hd : ∀ v : VarT dep, pderiv v T = 0 := fun v =>
    pderiv_eq_zero4 (p := p) (fun u _ => by rw [h.eq_coeff_mul, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := expand_eq hp hd
  exact ⟨T', zeroConstant hp h, rfl⟩

end CoreLib.JetTheory.Jet.NSEq22
