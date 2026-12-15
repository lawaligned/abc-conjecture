import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.NSAddCoeffEq
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def weightVarTEq2 (p m : ℕ) {κ : Type} (a : Mon fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : VarT fun _ : κ => m + 1 => pow4 p m v.1.2) a

def eqGt6 (p m : ℕ) {μ ν : Type} (a : Mon fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : VarT fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def eq13 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (Alg Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ eqGt6 p m a ∨ t ≤ weightVarTEq2 p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold eqGt6; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold weightVarTEq2; rw [map_add]; exact Nat.le_add_left _ _)

def carrierEqAbsEq (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (Alg S fun _ : κ => m + 1) where
  carrier := {P | Pred43 p m t P}
  zero_mem' := by simp [Pred43]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def inlOneDefAevalEqField {μ ν : Type} (v : VarT fun _ : μ => m + 1) : VarT fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def aevalEqGtPowElim (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (Alg Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (Alg Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def elimZeroEq {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))

omit [Fact p.Prime] in
theorem mem_iff_mem_support {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : Alg Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ eq13 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ eqGt6 p m a ∨ t ≤ weightVarTEq2 p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem mul_mem_add {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : Alg Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ eq13 p m μ ν Ω t d) (hP' : P' ∈ eq13 p m μ ν Ω t e) :
    P * P' ∈ eq13 p m μ ν Ω t (d + e) := by
  classical
  rw [mem_iff_mem_support] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : eqGt6 p m (b + c) = eqGt6 p m b + eqGt6 p m c := by
    simp only [eqGt6, map_add]
  have hl : weightVarTEq2 p m (b + c) = weightVarTEq2 p m b + weightVarTEq2 p m c := by
    simp only [weightVarTEq2, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem mem_zero {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : Alg Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ eq13 p m μ ν Ω t 0 :=
  mem_iff_mem_support.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem le142 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    eq13 p m μ ν Ω t d ≤ eq13 p m μ ν Ω t d' := by
  intro P hP
  rw [mem_iff_mem_support] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem eqGt_eq_sum_pdeg {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : Mon fun _ : μ ⊕ ν => m + 1) : eqGt6 p m a = ∑ k, pdeg p a (.inr k) := by
  simp only [eqGt6, pdeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem pow_mem3 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : Alg Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ eq13 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ eq13 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using mem_zero (p := p) (t := t) (1 : Alg Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_add ih h

omit [Fact p.Prime] in
theorem prod_eq_gt_pow {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (VarT fun _ : ν' => m + 1) → Alg Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ eq13 p m μ ν Ω t (p ^ u.1.2)) (a : Mon fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ eq13 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using mem_zero (p := p) (t := t) (1 : Alg Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact mul_mem_add (pow_mem3 (hg u) _) ih

theorem aeval_mem_mul_pow {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (VarT fun _ : ν' => m + 1) → Alg Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ eq13 p m μ ν Ω t (p ^ u.1.2))
    {P : Alg K fun _ : ν' => m + 1} (hP : P ∈ wtGE p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ eq13 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold wtGE at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (le142 ?_ (prod_eq_gt_pow g hg a))
  have h8 : (θ : ℝ) ≤ wdeg p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : wdeg p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, varWt, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
  exact_mod_cast h2

theorem eval₂_add_sub_eval₂_mem {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

theorem add_coeff_eq_coeff {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem eval₂_coeff_eq_eval₂ {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : WittPt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem eq_gt_add_one_eval₂HomMapAlgebraMap_genPt_eq {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : WittPt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((NSEq.eval₂HomMapAlgebraMap p K
        (genPt p (fun _ : ι => m + 1) K) f).coeff j) =
      (NSEq.eval₂HomMapAlgebraMap p K x f).coeff j := by
  set φ := CoreLib.JetTheory.Jet.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have h6 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (Alg K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((NSEq.eval₂HomMapAlgebraMap p K (CoreLib.JetTheory.Jet.genPt p
          (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (NSEq.eval₂HomMapAlgebraMap p K (CoreLib.JetTheory.Jet.genPt p
            (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom]
  rw [eval₂_comp_left, h6]
  refine eval₂_coeff_eq_eval₂ _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, CoreLib.JetTheory.Jet.genPt,
    WittVector.coeff_mk]
  split
  · rw [hφ, CoreLib.JetTheory.Jet.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

omit [Fact p.Prime] in
theorem injective_inlOne_eq {μ ν : Type} : Function.Injective (inlOneDefAevalEqField (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [inlOneDefAevalEqField, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem pred_rename {μ ν S : Type} [CommRing S] {t : ℕ} {P : Alg S fun _ : μ => m + 1}
    (h : Pred43 p m t P) : Pred43 p m t (rename (inlOneDefAevalEqField (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective injective_inlOne_eq, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, inlOneDefAevalEqField] using this

theorem varT_eq_gt_elim_zero_eq {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : WittPt p ι S)
    (J : ι → μ → S) (x₀ : WittPt p ι (Alg S fun _ : μ => m + 1)) (h : VarTEqGt p m x J x₀) :
    VarTEqGt p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (inlOneDefAevalEqField (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have fn94 := pred_rename (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* Alg S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (inlOneDefAevalEqField (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert fn94 using 1
  rw [map_sub]
  congr 1
  simp only [mulSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (inlOneDefAevalEqField (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : VarT fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem mulSum_eq_sum_one_pow_one_mul {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : VarT fun _ : ι => m + 1) :
    mulSum p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold mulSum
  exact aeval_X _ _

theorem varT_add (h8 : FactPrimeCommRingCharPFintype) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : WittPt p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : WittPt p ι (Alg S fun _ : κ => m + 1))
    (h₁ : VarTEqGt p m x J₀ x₁) (h₂ : VarTEqGt p m 0 J₁ y) : VarTEqGt p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : VarTEqGt p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [mulSum_eq_sum_one_pow_one_mul] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [mulSum_eq_sum_one_pow_one_mul] at this ⊢
      simpa using this
  have h := (h8 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have h9 : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, h9] at h
  exact h

theorem constantCoeff_eval₂HomMapAlgebraMap_coeff_zero {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : WittPt p ι Ω) (J : ι → κ → Ω) (x' : WittPt p ι (Alg Ω fun _ : κ => m + 1)) (h : VarTEqGt p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((NSEq.eval₂HomMapAlgebraMap p K x' f).coeff 0) = (NSEq.eval₂HomMapAlgebraMap p K x f).coeff 0 :=
        by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        mulSum p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra h8
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact h8)
      simp at this
    have hs : ∀ a b : WittVector p (Alg Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [mulSum_eq_sum_one_pow_one_mul] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have h6 : (WittVector.map (p := p) (constantCoeff : (Alg Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (Alg Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((NSEq.eval₂HomMapAlgebraMap p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (Alg Ω fun _ : κ => m + 1) →+* Ω)
          (NSEq.eval₂HomMapAlgebraMap p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom]
        rw [eval₂_comp_left, h6]
        rfl
    _ = (NSEq.eval₂HomMapAlgebraMap p K x f).coeff 0 := by
        simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom]
        refine eval₂_coeff_eq_eval₂ _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end ExplicitBounds2.NS393.Zero4.NSAddCoeffEq
