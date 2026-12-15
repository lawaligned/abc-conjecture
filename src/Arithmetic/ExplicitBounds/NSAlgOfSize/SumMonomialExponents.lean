import Arithmetic.ExplicitBounds.NSAlgOfSize.LiftImpFieldNumberImpFieldNumber
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft
import Arithmetic.ExplicitBounds.NSAlgOfSize.CommRing
import Arithmetic.V.EffectiveForm.LiftPow

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.NSAndJumpOne
open Arithmetic2 Arithmetic2.V _root_.AbcStatement2 MvPolynomial Arithmetic2.V.EffectiveForm NSAlgOfSize.NS17
open Fintype (card)

namespace LiftImpFieldNumberImpFieldNumber

def sumAlgEquivRenameSwap {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map_aeval_toRingHom {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (sumAlgEquivRenameSwap Q) := by
  unfold subst sumAlgEquivRenameSwap
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem subst_coeff_eq_aeval_coeff {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((sumAlgEquivRenameSwap Q).coeff m) := by
  rw [subst_eq_map_aeval_toRingHom, coeff_map]
  rfl

theorem sumAlgEquiv_coeff_eq_coeff_sumElim {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem sumElim_degree_eq_degree {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem sumAlgEquiv_coeff_totalDegree_le {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, sumAlgEquiv_coeff_eq_coeff_sumElim] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [sumElim_degree_eq_degree] at hle
  change γ.degree ≤ _
  omega

theorem sumAlg_coeff_eq_zero {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (sumAlgEquivRenameSwap Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [sumAlgEquivRenameSwap, NS17.MvPolynomialLeImp.sumAlgEquiv_coeff_eq_coeff_sumElim] using key

theorem bounded2_sumAlg_coeff {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded2 g Q)
    (m : ι →₀ ℕ) : Bounded2 g ((sumAlgEquivRenameSwap Q).coeff m) :=
  NS17.MvPolynomialLeImp.bounded2_sumAlgEquiv_coeff (NS17.MvPolynomialLeImp.bounded2_rename2 hQ _) m

def eqGtPderivTheoremFintype {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_eq_sum_div_not_mem {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aeval_eqGt_det_ne_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : Not_memAevalEq T q x) :
        aeval x (eqGtPderivTheoremFintype T q).det ≠ 0 := by
  intro h6
  set M := (eqGtPderivTheoremFintype T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← h6, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, x2, fn94⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_div_not_mem T _ fun l hl => by simp [w, hl]]
    have h8 := congrFun fn94 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, eqGtPderivTheoremFintype, Matrix.of_apply,
      Pi.zero_apply] at h8
    rw [← h8]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine x2 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem derivation_mvPolynomial_div_not_mem_of_exists {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (eqGtPderivTheoremFintype T q).det else 0 := by
  refine ⟨fun k => ∑ l, (eqGtPderivTheoremFintype T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (eqGtPderivTheoremFintype T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (eqGtPderivTheoremFintype T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [eqGtPderivTheoremFintype, mul_comm] using h
  · simpa [eqGtPderivTheoremFintype, mul_comm, hkj, Ne.symm hkj] using h

theorem eval_map_toRingHom_sumAlgEquiv_eq_aeval {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def exponents {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem injective_exponents_imp_fin {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (exponents : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [exponents] using DFunLike.congr_fun h j)

def sumMonomialExponents {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (exponents β) (a β)

theorem sumMonomial_coeff_exponents_eq {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (sumMonomialExponents a).coeff (exponents β) = a β := by
  classical
  rw [sumMonomialExponents, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (injective_exponents_imp_fin h) hβ'
  · simp

theorem sumMonomial_coeff_eq_zero {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (sumMonomialExponents a).coeff α = 0 ∨ ∃ β, (sumMonomialExponents a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), exponents β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, sumMonomial_coeff_exponents_eq a β⟩
  · refine .inl ?_
    rw [sumMonomialExponents, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem sumMonomial_totalDegree_le_card {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (sumMonomialExponents a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (exponents β) j = ∑ j, (β j : ℕ) := by simp [exponents]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aeval_sumMonomial_eq_sum {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (sumMonomialExponents a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [sumMonomialExponents, aeval_monomial, Finsupp.prod_fintype, exponents, Algebra.smul_def]

theorem sumMonomial_ne_zero {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : sumMonomialExponents a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := sumMonomial_coeff_exponents_eq a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def eq3 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def prodPowTheoremFintypeDecidableEq {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, eq3 T ρ l j ^ (β j : ℕ)

theorem bounded2_card_div_not_mem_option_mul_prodPow {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded2 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (prodPowTheoremFintypeDecidableEq T ρ l β) := by
  have hgen : ∀ j, Bounded2 g (eq3 T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact NS17.MvPolynomialLeImp.bounded2_4 hg (NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
  have := NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ
      (fun j => eq3 T ρ l j ^ (β j : ℕ)) fun j _ =>
    NS17.MvPolynomialLeImp.bounded2_4 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (NS17.MvPolynomialLeImp.bounded2_mul_pow (hgen j) (β j : ℕ))
  simpa [prodPowTheoremFintypeDecidableEq] using this

theorem subst_prodPow_eq_prod {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (prodPowTheoremFintypeDecidableEq T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, prodPowTheoremFintypeDecidableEq, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [eq3]

theorem ne_zero_and_sum_eq_zero {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (exponents m)
  have h6 : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h6
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have h8 : m = exponents fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [exponents]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [h8]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem zero_le12 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem zero_eq_zero2 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem existsMv_card_div_not_mem {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : Not_memAevalEq T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (prodPowTheoremFintypeDecidableEq T ρ l β) = 0) :
    ExistsMvPolynomialNeZeroAnd (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := sumMonomialExponents a with h6
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [h6, aeval_sumMonomial_eq_sum, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_prodPow_eq_prod]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have h8 : W' ≠ 0 := fun h => sumMonomial_ne_zero ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, x2⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 h8)
  obtain ⟨arg78, x3⟩ := derivation_mvPolynomial_div_not_mem_of_exists T q
  have key := NSAlgOfSize.NS17.Pred13.commRing10 (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (eqGtPderivTheoremFintype T q).det arg78 (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_eqGt_det_ne_zero T q x hx) x3
    (by rw [hW', eval_map_toRingHom_sumAlgEquiv_eq_aeval]; exact hW)
        (fun β' hβ' => x2 β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (sumAlgEquiv_coeff_totalDegree_le W β).trans (sumMonomial_totalDegree_le_card a)
  · rw [hW', sumAlgEquiv_coeff_eq_coeff_sumElim]
    rcases sumMonomial_coeff_eq_zero a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, zero_eq_zero2]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have h9 : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, h9]
    exact key

end LiftImpFieldNumberImpFieldNumber
open LiftImpFieldNumberImpFieldNumber in
theorem liftImp : LiftImpFieldNumberImpFieldNumber := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have tendstoAtTop : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set x2 := card ({i // i ∉ T} ⊕ Option T) with x3
  set D := (x2 * g + 1) ^ card ι with hD
  set n := x2 * (D * g) with hn
  have h6 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (prodPowTheoremFintypeDecidableEq T ρ l β) :=
    fun β => bounded2_card_div_not_mem_option_mul_prodPow T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (sumAlgEquivRenameSwap (prodPowTheoremFintypeDecidableEq T ρ l β)).coeff m with hA
  have h8 : ∀ m β, aeval p (A m β) = (subst p (prodPowTheoremFintypeDecidableEq T ρ l β)).coeff m :=
    fun m β => (subst_coeff_eq_aeval_coeff _ _ _).symm
  have h9 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (x2 * g + 1) * (D + 1) := by
      calc n + 1 ≤ x2 * (D * g) + (x2 * g + D + 1) := by omega
        _ = (x2 * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((x2 * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ x2 := by rw [tendstoAtTop, pow_succ']
  obtain ⟨a₀, ha₀, x4⟩ := ne_zero_and_sum_eq_zero (fun β => subst p (prodPowTheoremFintypeDecidableEq T ρ l β)) n
    (fun β m i hi => by rw [subst_coeff_eq_aeval_coeff, sumAlg_coeff_eq_zero _ m i ((h6 β).1.trans_lt hi),
                          map_zero])
    h9
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) x4
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h8, mul_comm]
  set g₁ := (D + 1) ^ x2 + n with hg₁
  obtain ⟨a, ha, x5, h10⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => NS17.MvPolynomialLeImp.bounded2_4 (by omega) (bounded2_sumAlg_coeff (h6 β) m)) hex
  have hsum : ∑ β, a β • subst p (prodPowTheoremFintypeDecidableEq T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← h10 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h8, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => zero_le12 (p k))
  obtain ⟨H, h11, h14, x6, h15⟩ :=
    existsMv_card_div_not_mem p T ρ x l a _ hx ha x5 (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have h16 : x2 ≤ G^[1] g := by
    rw [tendstoAtTop]
    exact hG.add_le_add6 (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.pow_le_pow4 (hG.add_le_add6 (hG.le_add14 h16 (hG.le_pow7 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.add_le_add6 h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.add_le_add6 (hG.pow_le_pow4 h5 (hG.up h16 (by norm_num)))
      (hG.le_add14 (hG.up h16 (by norm_num)) (hG.le_add14 h4 (hG.le_pow7 4 g)))
  have h17 : G g₁ ≤ G' g := hL.le (hG.le119 h7) (by norm_num)
  have h18 : x2 * D ≤ G' g := hL.le (hG.le_add14 (hG.up h16 (by norm_num)) h4) (by norm_num)
  exact ⟨H, h11, h14.trans h18,
    fun α => (x6 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h17) hr0), h15⟩

end ExplicitBounds2.NSAlgOfSize.NSAndJumpOne
