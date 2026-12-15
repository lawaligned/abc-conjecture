import Arithmetic.ExplicitBounds.Zero.VarTEqGt
import Arithmetic.ExplicitBounds.Zero.VarTEqGtCoeffZeroMulSome

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial CoreLib.JetTheory.Jet
open NS393.Zero4.FactPrimeField23

private lemma coeff_zero_pow_mul_pow_mul_mulSum (hL : FactPrimeCommRingCharPFintype) (hI : FactPrimeField26) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : NSEq.AlgEqGt K (m +
        1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : Alg K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : WittPt p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, NSEq.LtCoeffEq (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : WittPt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : Mon fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : Pred43 p m (weightVarTEqGtAdd p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (mulSum p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (eq7 p m (weightVarTEqGtAdd p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (elimEqGt15 p m (weightVarTEqGtAdd p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := weightVarTEqGtAdd p m I with hw
  obtain ⟨x', x2, hx0, hrel⟩ := varT_eq_gt_coeff_zero_mul_some (m := m) hL e x u' u y w hu hxu
  obtain ⟨x3, h6⟩ := hI p m K Ω ι μ Q x _ x' w hA x2
  set mk := Ideal.Quotient.mk (eq13 p m μ Ω w) with x4
  set U := fn93 m u (y none) with hU
  set U' : WittPt p ι (Alg Ω fun _ : μ => m + 1) := fun l => fn93 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → Alg Ω fun _ : μ => m + 1 := fun l => mulSumMem m w ((t l).coeff 0) (y (some l)) with hT
  have h8 : U.coeff 0 = C (u.coeff 0) + sumMulEq m (y none) := coeff_zero_eq_coeff_zero_add_sumMul m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [h8, map_add, constantCoeff_sumMul_eq_zero, constantCoeff_C, add_zero]
  have h9 : (Ideal.Quotient.mkₐ K (eq13 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((Alg Ω fun _ : μ => m + 1) ⧸ eq13 p m μ Ω w) (WittPt.map mk x') (WittPt.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [WittPt.map, WittVector.map_coeff]
      exact isUnit7 (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnit7 (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have h10 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + sumMulEq m (y (some l))) := by
        rw [hU', coeff_zero_eq_coeff_zero_add_sumMul, sumMul_eq_gt_mul2]; ring
      rw [WittPt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, h10, hT]
      simp only [mulSumMem]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-sumMulEq m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + sumMulEq m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-sumMulEq m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-sumMulEq m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (pow_mem3 (by rw [map_neg, constantCoeff_sumMul_eq_zero, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [h8, show y none = fun _ => 0 from funext (hy h)]
        simp [sumMulEq, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, WittPt.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (elimEqGt15 p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (WittPt.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← h9, ← map_eq3]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (WittPt.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (elimEqGt15 p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (map_eq3 (Ideal.Quotient.mkₐ K (eq13 p m μ Ω w)) _ R).symm
      rw [h9]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, WittPt.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := constantCoeff_mul_coeff_eq x3 hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← h6]
  simp only [eq7, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def weightVarTEq (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : Mon dep) : ℕ :=
  Finsupp.weight (fun v : VarT dep => p ^ v.1.2) a

private def absMemSupport (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (Alg K dep)
    :=
  {x | ∀ a ∈ x.support, (weightVarTEq p a : ℤ) ≤ γ}

private lemma mul_mem_absMem_add {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : Alg K dep} (hx : x ∈ absMemSupport p dep K γ) (hy : y ∈ absMemSupport p dep K δ) :
    x * y ∈ absMemSupport p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold weightVarTEq at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

private lemma aux401 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : Alg K dep} (hx : x ∈ absMemSupport p dep K γ) (h : γ ≤ δ) : x ∈ absMemSupport p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma mem_absMem_pow_one {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : VarT dep) :
    X v ∈ absMemSupport p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [weightVarTEq, Finsupp.weight_apply, Finsupp.sum_single_index]

private def eq59 (p m : ℕ) (ζ μ K : Type) [Field K] :
    NSAux32.RFiltration (Alg (Alg K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ absMemSupport p (fun _ : ζ => m + 1) K (γ + weightVarTEq p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [weightVarTEq]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mul_mem_absMem_add (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : weightVarTEq p b = weightVarTEq p b₁ + weightVarTEq p b₂ := by rw [← hb]; unfold weightVarTEq; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

private lemma monotone17 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (eq59 p m ζ μ K).F :=
  fun _ _ h _ hP b => aux401 (hP b) (by linarith)

private lemma alg_eq_gt_add_one_mem {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : Alg K fun _ : ζ => m + 1}
    (hc : c ∈ absMemSupport p _ K γ) : (C c : Alg _ fun _ : μ => m + 1) ∈ (eq59 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [weightVarTEq] using hc a ha
  · simp at ha

private lemma alg_eq_gt_add_one_eq_gt {p m : ℕ} {ζ μ K : Type} [Field K] (v : VarT fun _ : μ => m + 1) :
    (X v : Alg (Alg K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (eq59 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [weightVarTEq, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

private lemma leCoeff_sum_mem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, NSAux32.LeCoeffMemMulPow Φ γ m (f i)) :
    NSAux32.LeCoeffMemMulPow Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma leCoeff6 {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    NSAux32.LeCoeffMemMulPow (eq59 p m ζ μ K) (-1) m (genPt p (fun _ : μ => m + 1) (Alg K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [genPt, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := alg_eq_gt_add_one_eq_gt (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : VarT fun _ : μ
      => m + 1)
  simpa using this

private lemma leCoeff_one {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (Alg K fun _ : ζ => m + 1)) (c : μ → Alg K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ absMemSupport p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ absMemSupport p _ K 2) :
    NSAux32.LeCoeffMemMulPow (eq59 p m ζ μ K) 1 m (fn93 m a c) := by
  unfold fn93
  refine NSAux32.LeCoeffMemMulPow.add ?_ (leCoeff_sum_mem _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := alg_eq_gt_add_one_mem (μ := μ) (ha j hj)
    simpa using this
  · have h := (NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (m := m) (p := p) (alg_eq_gt_add_one_mem (μ := μ) (hc k))).mul (leCoeff6 (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma pow_mem_zero2 {S : Type} [CommRing S] (Φ : NSAux32.RFiltration S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma mulSum_mem_one {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : Alg K fun _ : ζ => m + 1} {c : μ → Alg K fun _ : ζ => m + 1} (ht : t ∈ absMemSupport p _ K 1)
    (hc : ∀ k, c k ∈ absMemSupport p _ K 1) : mulSumMem m w t c ∈ (eq59 p m ζ μ K).F 1 := by
  unfold mulSumMem
  have hL : sumMulEq m c ∈ (eq59 p m ζ μ K).F 0 := by
    unfold sumMulEq
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (eq59 p m ζ μ K).mul (alg_eq_gt_add_one_mem (μ := μ) (hc k))
      (alg_eq_gt_add_one_eq_gt (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : VarT fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-sumMulEq m c) ^ i ∈ (eq59 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => pow_mem_zero2 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (eq59 p m ζ μ K).mul (alg_eq_gt_add_one_mem (μ := μ) ht) hs

private lemma genPt_eq_gt_add3 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (genPt p (fun _ : ζ => m + 1) K v).coeff j ∈ absMemSupport p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := mem_absMem_pow_one (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [genPt, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma genPt_eq_gt_add_one_coeff_zero2 {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (genPt p (fun _ : ζ => m + 1) K v).coeff 0 ∈ absMemSupport p (fun _ : ζ => m + 1) K 1 := by
  simpa using genPt_eq_gt_add3 (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma wdeg_one_mul_pow_eq_mul {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : Mon fun _ : ζ => m + 1) :
    wdeg p 1 a * (p : ℝ) ^ m = weightVarTEq p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [wdeg, weightVarTEq, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [varWt, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma weight_varT_eq_gt2 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : Mon dep) :
    Finsupp.weight (fun v : VarT dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (weightVarTEq p a : ℤ) := by
  simp only [weightVarTEq, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma univ2 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : Alg K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ wtLE p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : Mon fun _ : μ => m + 1)
    (hI : wdeg p 1 I ≤ θ) :
    let univ := genPt p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (elimEqGt15 p m (weightVarTEqGtAdd p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      wtLE p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := monotone17 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := eq59 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with x2
  have hargs : ∀ z, NSAux32.LeCoeffMemMulPow Φ 1 m (elimEqGt15 p m (weightVarTEqGtAdd p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact leCoeff_one _ _ (fun j hj => genPt_eq_gt_add3 _ j hj)
        (fun k => aux401 (genPt_eq_gt_add_one_coeff_zero2 _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          absMemSupport p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := mul_mem_absMem_add
          (genPt_eq_gt_add_one_coeff_zero2 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (genPt_eq_gt_add_one_coeff_zero2 (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact leCoeff_one _ _ (fun j hj => genPt_eq_gt_add3 _ j hj) hc
    · exact NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (mulSum_mem_one (genPt_eq_gt_add_one_coeff_zero2 _) fun k => genPt_eq_gt_add_one_coeff_zero2 _)
  have hG : ev K _ (elimEqGt15 p m (weightVarTEqGtAdd p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine NSAux32.RFiltration.aeval_mem3 Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine alg_eq_gt_add_one_mem (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [weightVarTEq]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [weight_varT_eq_gt2]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := wdeg_one_mul_pow_eq_mul (p := p) a
      have h6 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (weightVarTEq p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 h6.le
      exact_mod_cast this
  rw [wtLE, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := wdeg_one_mul_pow_eq_mul (p := p) a
  have h3 := wdeg_one_mul_pow_eq_mul (p := p) I
  have h6 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change wdeg p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h8 : (weightVarTEq p a : ℝ) ≤ k * (p : ℝ) ^ m + weightVarTEq p I := by exact_mod_cast h1
  have h4 : wdeg p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI h6.le
  have : wdeg p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this h6

theorem factPrime49 : FactPrimeImpFactPrime5 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, x2, hR⟩ := hT
  refine ⟨_, univ2 k θ R x2 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = weightVarTEqGtAdd p m I := hw.symm
  subst hww
  rw [coeff_zero_pow_mul_pow_mul_mulSum hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : Alg (Alg K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have h6 : (MvPolynomial.mapAlgHom (σ := VarT fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, map_eq3 (MvPolynomial.mapAlgHom φ), h6, map_elimEq_eq_elimEq_map_eq_gt]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := VarT fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, NSEq.LtCoeffEq (m + 1) (Sum.elim (Sum.elim
      (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (genPt p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [genPt, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (genPt p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := elimEq_eq_elimEq (K := K) m (weightVarTEqGtAdd p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have h8 : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (genPt p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((genPt p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [h8, hy0]

end ExplicitBounds2.NS393.Zero4
