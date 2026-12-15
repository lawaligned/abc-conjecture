import Arithmetic.ExplicitBounds.NSDominates.ProdMemWtLEMul
import Arithmetic.ExplicitBounds.NSDominates.IterateFrobeniusSubOne
import Arithmetic.ExplicitBounds.NSDominates.FieldNumber
import Arithmetic.CoreLib.JetTheory.MonomialOneMemVanishAtDepIndWt
import Arithmetic.ExplicitBounds.FintypeDecidable3
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open NSEq (AlgEqGt eval₂HomMapAlgebraMap eqGt10 eval₂HomMapAlgebraMapEqGt field11)

section Struct16

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def zeroOmit {ι : Type} (hn : 0 < n) (l : ι) : VarT fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem genPt_coeff_zero_eq {ι : Type} (hn : 0 < n) (l : ι) :
    (genPt p (fun _ : ι => n) K l).coeff 0 = X (zeroOmit hn l) := by
  simp [genPt, hn, zeroOmit]

omit [Fact p.Prime] in
private theorem genPt_eq_gt_coeff {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : WittPt p ι S) (l : ι) : ev K _ x ((genPt p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [genPt_coeff_zero_eq hn]
  exact eq_one_coeff_one (K := K) x _

theorem genPt_eq_iterateFrobenius {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : WittPt p ι S) (l : ι) : ev K _ x (genPtEqGtCoeffZero p K n l) = iterateFrobeniusSubOne p n S (x l) := by
  rw [genPtEqGtCoeffZero, map_pow, genPt_eq_gt_coeff hn, iterateFrobenius_eq_coeff_zero]

theorem genPt_mem_wtLE_eq {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    genPtEqGtCoeffZero p K n l ∈ wtLE p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [genPtEqGtCoeffZero, genPt_coeff_zero_eq hn, X_pow_eq_monomial]
  refine mem_wtLE_dep_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [varWt, zeroOmit, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem genPt_mem_wtLE_eq_gt_one {ι : Type} (hn : 0 < n) (l : ι) :
    genPtEqGtCoeffZero p K n l ∈ wtLE p (fun _ : ι => n) K 1 1 :=
  genPt_mem_wtLE_eq hn 1 l

theorem mem_wtLE {ι : Type} {ω : ι → ℝ} {A : AlgEqGt K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ wtEq p _ K 1 c) : A ∈ wtLE p _ K ω (t₀ * c) := by
  refine NSAevalSubZero.mem_wtLE_dep7 (ω' := fun _ => t₀) hω le_rfl
    (mem_wtLE_dep_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_wtEq_dep_iff.1 h a ha]
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem eval₂HomMapAlgebraMap_eq_gt_genPt {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : WittPt p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((eval₂HomMapAlgebraMap p K (fun a => genPt p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (eval₂HomMapAlgebraMap p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (eval₂HomMapAlgebraMap p K (fun a => genPt p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (eval₂HomMapAlgebraMap p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [eval₂HomMapAlgebraMap, WittVector.map_coeff]
    · simp [eval₂HomMapAlgebraMap, genPt_eq_gt_coeff hn]
  exact DFunLike.congr_fun h F

theorem eval₂HomMapAlgebraMap_specialize_eq_field {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂HomMapAlgebraMap p K x (specialize c F) =
      field3 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (eval₂HomMapAlgebraMap p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      field3 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [eval₂HomMapAlgebraMap, field3]
  exact DFunLike.congr_fun h F

theorem eq_gt_inclOf_eq_gt {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : WittPt p ι S) (h : MvPolynomial ι K) :
    ev K _ x (inclOf p (fun _ : ι => n) K h) = aeval (fun l => iterateFrobeniusSubOne p n S (x l)) h := by
  have : (ev K _ x).comp (inclOf p (fun _ : ι => n) K) = aeval fun l => iterateFrobeniusSubOne p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, inclOf, aeval_X, aeval_X]
    exact genPt_eq_iterateFrobenius hn x l
  exact DFunLike.congr_fun this h

theorem eval₂HomMapAlgebraMap_genPt_eq_gt_coeff [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (eval₂HomMapAlgebraMap p K (fun a => genPt p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      wtLE p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (eval₂HomMapAlgebraMap p K (fun a => genPt p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((iterateFrobeniusSubOne p n (AlgEqGt K n α)).comp
          (WittVector.map (algebraMap K (AlgEqGt K n α))))
        (fun a => genPtEqGtCoeffZero p K n a) F := by
    rw [← iterateFrobenius_eq_coeff_zero, eval₂HomMapAlgebraMap, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((iterateFrobeniusSubOne p n (AlgEqGt K n α)).comp
      (WittVector.map (algebraMap K (AlgEqGt K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [iterateFrobenius_eq_coeff_zero, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_wtLE_dep3
    (ExplicitBounds2.Jet.prod_mem_wtLE_dep_sum_mem _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => pow_mem_wtLE_dep (genPt_mem_wtLE_eq_gt_one hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end Struct16

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def sumMem (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem degree_le {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem sumMem_isHomogeneous {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (sumMem e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_sumMem_eq_pow_mul_aeval {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (sumMem e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [sumMem, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem sumMem_ne_zero3 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : sumMem e h ≠ 0 := by
  intro H
  have := aeval_sumMem_eq_pow_mul_aeval (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem field173 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : AlgEqGt K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : WittPt p (α ⊕ β) S),
      (eval₂HomMapAlgebraMap p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, eval₂HomMapAlgebraMap p K (x ∘ Sum.inl) den * x (.inr l) =
        eval₂HomMapAlgebraMap p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    field11 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have h6 : ∀ F, eval₂HomMapAlgebraMap p K (WittPt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (eval₂HomMapAlgebraMap p K (x ∘ Sum.inl) F) := by
    intro F
    have : eval₂HomMapAlgebraMap p K (WittPt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (eval₂HomMapAlgebraMap p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [eval₂HomMapAlgebraMap, WittVector.map_coeff]
      · simp [eval₂HomMapAlgebraMap, WittPt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (WittPt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [h6, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [h6, h6, ← hrel l, map_mul]; rfl)
  rw [← eq_map_ringHom] at key
  exact hj (by rw [key, map_zero])

theorem mul_eq4 {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_zero_ne_zero3 {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem injective_eq2 {σ ν φ : Type} :
    Function.Injective (OptionFinAbbrevEqOption.fn42 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [OptionFinAbbrevEqOption.fn42]

def absNoneEq3 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → OptionFinAbbrevEqOption ι φ ⊕ OptionBoolDef ζ φ
  | none => .inl (OptionFinAbbrevEqOption.fn117 f s)
  | some i => .inr (some (f, s, i))

theorem injective_absNone_eq {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (absNoneEq3 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [absNoneEq3]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def sumGenPtInl (j : Fin 4) (s : Bool) (R' : φ → AlgEqGt K n (Option ζ)) :
    AlgEqGt K n (OptionFinAbbrevEqOption ι φ ⊕ OptionBoolDef ζ φ) :=
  ∑ f, genPtEqGtCoeffZero p K n (.inl (.inr (.inl (f, j)))) * eqGt10 p K n (absNoneEq3 s f) (R' f)

def genPtInlInr (R' : φ → AlgEqGt K n (Option ζ)) :
    AlgEqGt K n (OptionFinAbbrevEqOption ι φ ⊕ OptionBoolDef ζ φ) :=
  genPtEqGtCoeffZero p K n (.inl (.inr (.inr 1))) * sumGenPtInl p K n 2 true R'

def falseAddGenPt (R' : φ → AlgEqGt K n (Option ζ)) :
    AlgEqGt K n (OptionFinAbbrevEqOption ι φ ⊕ OptionBoolDef ζ φ) :=
  sumGenPtInl p K n 3 false R' + genPtEqGtCoeffZero p K n (.inr none) * sumGenPtInl p K n 2 true R'

def eval₂HomMapAlgebraMapEqGtGenPtSpecialize {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption (σ ⊕ ν) φ) ℤ) (A' : AlgEqGt K n (Option σ)) :
    AlgEqGt K n (OptionFinAbbrevEqOption (σ ⊕ ν) φ) :=
  (eval₂HomMapAlgebraMap p K (fun a => genPt p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    eqGt10 p K n OptionFinAbbrevEqOption.fn42 A'

end System

theorem imp_specialize_eq_gt {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption (σ ⊕ ν) φ) ℤ)
    (num : OptionBoolDef ζ φ → MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : CommRingOptionImp 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ModP.Fbar p))
      (c : γ → WittVector p (ModP.Fbar p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → AlgEqGt (ModP.Fbar p) n σ)
        (R : Fin m → φ → AlgEqGt (ModP.Fbar p) n ζ) (h : MvPolynomial σ (ModP.Fbar p)),
        h ≠ 0 → h.totalDegree ≤ e → inclOf p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ wtLE p _ _ 1 k ∧
        ∀ f, R i f ∈ wtLE p _ _ 1 k ∧ 𝒜.FieldIsAlgClosedAlgebra p n c f (Q i) (R i f)) →
      ∀ (τ : OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ OptionBoolDef ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (OptionFinAbbrevEqOption.fn117 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', Imp6 p _ n (specialize c' den) (fun l => specialize c' (num l))
        OptionFinAbbrevEqOption.fn42 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨x2, x3, -⟩ := logMax_field_le_mul (Option γ) (OptionFinAbbrevEqOption (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + x2, fun p _ c' c hc m Q A R h h0 he h6 x4 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, h8, x5⟩ := factPrime118 p (ModP.Fbar p) n
  choose R' hR' using fun i f => x5 k (R i f) hn ((x4 i).2 f).1
  choose A' hA' using fun i => x5 k (A i) hn (x4 i).1
  have hk : ((n * k + 2 + x2 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have h9 : (0 : ℝ) ≤ x2 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h10 : ∀ i f b, eqGt10 p _ n (absNoneEq3 (ι := σ ⊕ ν) b f) (R' i f) ∈
      wtLE p (fun _ => n) (ModP.Fbar p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (h8 _ (injective_absNone_eq b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact NSAevalSubZero.mem_wtLE_dep5 (hR' i f).1)
  have h11 : ∀ i j b, sumGenPtInl p (ModP.Fbar p) n (ι := σ ⊕ ν) j b (R' i) ∈
      wtLE p (fun _ => n) (ModP.Fbar p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_wtLE_dep_add (genPt_mem_wtLE_eq_gt_one hn _) (h10 i f b)
  have h14 : ∀ i f, eqGt10 p _ n (absNoneEq3 (ι := σ ⊕ ν) true f) (R' i f) ∈
      wtLE p (fun _ => n) (ModP.Fbar p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (h8 _ (injective_absNone_eq true f)).1 τ _ _ (mem_wtLE (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ModP.Fbar p) S]
      (x : WittPt p (OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ OptionBoolDef ζ φ) S),
      (eval₂HomMapAlgebraMap p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, eval₂HomMapAlgebraMap p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        eval₂HomMapAlgebraMap p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (ModP.Fbar p) _ x (genPtInlInr p _ n (R' i) -
        genPtEqGtCoeffZero p _ n (.inl (.inr (.inr 0))) * falseAddGenPt p _ n (R' i)) = 0) ∧
      ev (ModP.Fbar p) _ x (eval₂HomMapAlgebraMapEqGt p _ n (β := OptionBoolDef ζ φ) (specialize c' den) *
          inclOf p _ _ (rename (fun s => Sum.inl (OptionFinAbbrevEqOption.fn42 s)) (sumMem e h)) -
        ∑ i, eqGt10 p _ n Sum.inl (eval₂HomMapAlgebraMapEqGtGenPtSpecialize p _ n c' cof (A' i)) * genPtInlInr p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ModP.Fbar p) S).injective p
    simp only [eval₂HomMapAlgebraMap_specialize_eq_field] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)
    have hden : IsUnit (field3 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨x6, x7⟩ := hN.exists_left_inv
    have h15 : x6 * x (.inl (.inl none)) = 1 := x7
    set t : σ ⊕ ν → WittVector p S := fun l => x6 * x (.inl (.inl (some l)))
    have h16 : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h15
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -field3 cc t (𝒜.W.coeff 0) with h17
    have hΘ : field8 cc t Θ 𝒜.W = 0 := by
      rw [field8, 𝒜.monic.eq_X_add_C hW]
      simp [h17]
    obtain ⟨hunit, fn99, x8⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h16 ht hΘ
    obtain ⟨-, -, hD, hB, h18, -, -⟩ := hunit.1 hden
    obtain ⟨hz, h19⟩ := (x8 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz h19 fn99 h18
    obtain ⟨x9, h20⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (ModP.Fbar p) _ (fun l => t (.inl l)) (Q i) =
        iterateFrobeniusSubOne p n S (x9 * field8 cc t Θ (𝒜.β f)) *
          ev (ModP.Fbar p) _
              (fun j => x9 * field8 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((x4 i).2 f).2 S t Θ _ _ (coeff_zero_ne_zero3 hD) hΘ
        (fun j => mul_eq4 h20 _) (mul_eq4 h20 _)
    have h22 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (OptionFinAbbrevEqOption.fn117 f b)) * (x9 * field8 cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination x9 * hz f b j - x (.inr (some (f, b, j))) * h20
    have h24 : ∀ i f b, ev (ModP.Fbar p) _ x (eqGt10 p _ n (absNoneEq3 b f) (R' i f)) =
        iterateFrobeniusSubOne p n S (x (.inl (OptionFinAbbrevEqOption.fn117 f b))) ^ (n * k) *
          ev (ModP.Fbar p) _ (fun j => x9 * field8 cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(h8 _ (injective_absNone_eq b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ absNoneEq3 b f) _ (coeff_zero_ne_zero3 (h18 f b))
        (fun j => h22 f b j)
    have hd : iterateFrobeniusSubOne p n S x9 * iterateFrobeniusSubOne p n S (field3 cc t 𝒜.D) = 1 := by
      rw [← map_mul, h20, map_one]
    have indicMulIndic : ∀ i f b, ev (ModP.Fbar p) _ x (eqGt10 p _ n (absNoneEq3 b f) (R' i f)) *
        iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) =
          iterateFrobeniusSubOne p n S (x (.inl (OptionFinAbbrevEqOption.fn117 f b))) ^ (n * k) *
          iterateFrobeniusSubOne p n S (field3 cc t 𝒜.D) * ev (ModP.Fbar p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [h24, hQ i f, map_mul]
      linear_combination -(iterateFrobeniusSubOne p n S (x (.inl (OptionFinAbbrevEqOption.fn117 f b))) ^ (n * k) *
        iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) *
        ev (ModP.Fbar p) _ (fun j => x9 * field8 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (ModP.Fbar p) _ x (eqGt10 p _ n (absNoneEq3 b f) (R' i f))) *
          ∏ f, iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) =
        iterateFrobeniusSubOne p n S (sumInrInl (n * k) (x ∘ Sum.inl) (field3 cc t 𝒜.D)
          (fun f => field8 cc t Θ (𝒜.β f)) j b) *
          ev (ModP.Fbar p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [sumInrInl, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f'))) * indicMulIndic i f b
    have x10 : ∏ f, iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (iterateFrobeniusSubOne p n S)).ne_zero
    have h25 := congrArg (iterateFrobeniusSubOne p n S) h19
    have h26 := congrArg (iterateFrobeniusSubOne p n S) fn99
    simp only [map_mul, map_add, map_pow, map_prod] at h25 h26
    have h27 : ∀ i (j : Fin 4) b,
        ev (ModP.Fbar p) _ x (sumGenPtInl p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (ModP.Fbar p) _ x (eqGt10 p _ n (absNoneEq3 b f) (R' i f)) :=
              fun i j b => by
      simp only [sumGenPtInl, map_sum, map_mul, genPt_eq_iterateFrobenius hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, genPtInlInr, falseAddGenPt, map_mul, map_add, map_mul, h27, h27,
        genPt_eq_iterateFrobenius hn, genPt_eq_iterateFrobenius hn, genPt_eq_iterateFrobenius hn]
      refine (mul_left_inj' x10).1 ?_
      rw [zero_mul]
      linear_combination iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 0)))) * iterateFrobeniusSubOne p n S (x (.inr none)) * hL i 2 true +
        ev (ModP.Fbar p) _ (fun l => t (.inl l)) (Q i) * h25
    ·
      have e3 : ev (ModP.Fbar p) _ x
          (eval₂HomMapAlgebraMapEqGt p _ n (β := OptionBoolDef ζ φ) (specialize c' den)) =
          iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) den) := by
        rw [eval₂HomMapAlgebraMapEqGt, map_pow, eval₂HomMapAlgebraMap_eq_gt_genPt hn Sum.inl,
            eval₂HomMapAlgebraMap_specialize_eq_field]
        rfl
      have h28 := eq_gt_inclOf_eq_gt (K := ModP.Fbar p) hn (fun l => t (.inl l)) h
      have h29 : ev (ModP.Fbar p) (fun _ : OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ OptionBoolDef ζ φ => n) x
          (inclOf p _ _ (rename (fun s => Sum.inl (OptionFinAbbrevEqOption.fn42 s)) (sumMem e h))) =
          iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (ModP.Fbar p) _ (fun l => t (.inl l)) (A i) *
              ev (ModP.Fbar p) _ (fun l => t (.inl l)) (Q i) := by
        rw [eq_gt_inclOf_eq_gt hn, aeval_rename, aeval_sumMem_eq_pow_mul_aeval he _ (fun l => iterateFrobeniusSubOne p n S (t (.inl l)))
          (fun l => by
            change iterateFrobeniusSubOne p n S (x (.inl (.inl (some (.inl l))))) =
              iterateFrobeniusSubOne p n S (x (.inl (.inl none))) * iterateFrobeniusSubOne p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← h28, h6, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (ModP.Fbar p) _ x
          (eqGt10 p _ n Sum.inl (eval₂HomMapAlgebraMapEqGtGenPtSpecialize p _ n c' cof (A' i))) =
          iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) *
            (iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (ModP.Fbar p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(h8 _ Sum.inl_injective).2.2.1, eval₂HomMapAlgebraMapEqGtGenPtSpecialize, map_mul, map_pow,
          eval₂HomMapAlgebraMap_eq_gt_genPt hn (fun a => a), (h8 _ injective_eq2).2.2.1,
          eval₂HomMapAlgebraMap_specialize_eq_field, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ OptionFinAbbrevEqOption.fn42)
            (fun l => t (.inl l)) (coeff_zero_ne_zero3 hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, e3, h29, map_sum]
      simp only [map_mul, hAv, genPtInlInr, genPt_eq_iterateFrobenius hn, h27]
      refine (mul_left_inj' x10).1 ?_
      rw [zero_mul]
      have hs : (∑ i, iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) *
            (iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (ModP.Fbar p) _ (fun l => t (.inl l)) (A i)) *
            (iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (ModP.Fbar p) _ x (eqGt10 p _ n (absNoneEq3 true f) (R' i f)))) *
            ∏ f, iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) =
          iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) * iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^
            (n * k) * iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1)))) *
            iterateFrobeniusSubOne p n S (sumInrInl (n * k) (x ∘ Sum.inl) (field3 cc t 𝒜.D)
              (fun f => field8 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (ModP.Fbar p) _ (fun l => t (.inl l)) (A i) *
              ev (ModP.Fbar p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) *
          iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (ModP.Fbar p) _ (fun l => t (.inl l)) (A i) *
          iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (ModP.Fbar p) _ (fun l => t (.inl l)) (A i) *
        ev (ModP.Fbar p) _ (fun l => t (.inl l)) (Q i)) * h26 - hs
  refine ⟨m, fun i => genPtInlInr p _ n (R' i), fun i => falseAddGenPt p _ n (R' i),
    fun i => eval₂HomMapAlgebraMapEqGtGenPtSpecialize p _ n c' cof (A' i), sumMem e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    sumMem_ne_zero3 he h0, sumMem_isHomogeneous he,
    field173 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add (genPt_mem_wtLE_eq hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_wtLE_dep_add (mem_wtLE_dep3 (genPt_mem_wtLE_eq hn τ _) (hτ f).2.1) (h14 i f))) (le_of_eq ?_)
    ring
  · exact mem_wtLE_dep3 (mul_mem_wtLE_dep_add (genPt_mem_wtLE_eq_gt_one hn _) (h11 i 2 true)) (by linarith)
  · exact add_mem (mem_wtLE_dep3 (h11 i 3 false) (by linarith))
      (mem_wtLE_dep3 (mul_mem_wtLE_dep_add (genPt_mem_wtLE_eq_gt_one hn _) (h11 i 2 true)) (by linarith))
  · refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add (eval₂HomMapAlgebraMap_genPt_eq_gt_coeff hn _)
      ((h8 _ injective_eq2).1 1 _ _ (by
        rw [Pi.one_comp]; exact NSAevalSubZero.mem_wtLE_dep5 (hA' i).1))) ?_
    have := x3 (WittVector p (ModP.Fbar p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ x2 := by exact_mod_cast this
    linarith
  · exact field173 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
