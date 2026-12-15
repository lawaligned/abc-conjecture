import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.FactPrimeField4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma mulSum_eq_sum_one_pow_one_mul {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : VarT fun _ : ι => m + 1) :
    mulSum p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma mulSum_alg_eq_gt_add_one_eq {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    mulSum p m J (C s : Alg S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma mulSum_eq_mulSum_eq_gt_sum_mul {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : Alg S fun _ : ι => m + 1) :
    mulSum p m B (mulSum p m J P) = mulSum p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (mulSum p m B).comp (mulSum p m J) = mulSum p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, mulSum_eq_sum_one_pow_one_mul, mulSum_eq_sum_one_pow_one_mul, map_sum]
    simp only [map_mul, mulSum_alg_eq_gt_add_one_eq, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [mulSum_eq_sum_one_pow_one_mul]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma mulSum_map_eq_mulSum_eq_gt_map {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : Alg S fun _ : ι => m + 1) :
    (mulSum p m J P).map f = mulSum p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (mulSum p m J).toRingHom =
      (mulSum p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mulSum_alg_eq_gt_add_one_eq,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mulSum_eq_sum_one_pow_one_mul,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma eq_map_ringHom {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : WittPt p ι S) (Q : Alg K dep) :
    f (ev K dep z Q) = ev K dep (WittPt.map (f : S →+* S') z) Q := by
  simp only [CoreLib.JetTheory.Jet.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma shift_map_ringHom_eq {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : WittPt p ι S) (Q : NSEq.AlgEqGt K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (WittPt.map (f : S →+* S') x) Q := by
  have h := eq_map_ringHom (MvPolynomial.mapAlgHom (σ := VarT fun _ : ι => m + 1) f)
    (WittPt.map (C : S →+* Alg S fun _ : ι => m + 1) x + genPt p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : WittPt.map ((MvPolynomial.mapAlgHom (σ := VarT fun _ : ι => m + 1) f :
      Alg S (fun _ : ι => m + 1) →ₐ[K] Alg S' fun _ : ι => m + 1) :
      Alg S (fun _ : ι => m + 1) →+* Alg S' fun _ : ι => m + 1)
      (WittPt.map (C : S →+* Alg S fun _ : ι => m + 1) x + genPt p _ S) =
      WittPt.map (C : S' →+* Alg S' fun _ : ι => m + 1) (WittPt.map (f : S →+* S') x) + genPt p _ S' := by
    funext l
    simp only [WittPt.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, CoreLib.JetTheory.Jet.genPt, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma map_eq_map14 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : Alg S fun _ : ι => m + 1) : (eq7 p m w P).map f = eq7 p m w (P.map f) := by
  classical
  ext a
  simp only [eq7, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma map_eq_map11 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : Alg S fun _ : ι => m + 1} (h : Pred43 p m w P) : Pred43 p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma shift_eq_shift2 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : WittPt p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : NSEq.AlgEqGt K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply CoreLib.JetTheory.Jet.eq152
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [WittPt.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma genPt_dep_coeff_eq_dep {ι S : Type} [CommRing S] (v : VarT fun _ : ι => m + 1) :
    (CoreLib.JetTheory.Jet.genPt p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold CoreLib.JetTheory.Jet.genPt
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma genPt_monomial_one_eq_monomial_one {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : Mon fun _ : ι => m + 1) :
    ev K _ (genPt p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [CoreLib.JetTheory.Jet.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (genPt_dep_coeff_eq_dep (p := p) v)

lemma shift_coeff_eq {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : WittPt p ι S)
    (Q : NSEq.AlgEqGt K (m + 1) ι) (a : Mon fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := mul_mul (WittPt.map (C : S →+* Alg S fun _ : ι => m + 1) x) (genPt p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (WittPt.map (C : S →+* Alg S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [CoreLib.JetTheory.Jet.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, genPt_monomial_one_eq_monomial_one, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [eq_field_dep_coeff, h, map_zero]

lemma pdeg_le_pdeg {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : WittPt p ι S) (Q : NSEq.AlgEqGt K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, pdeg p a l ≤ pdeg p b l := by
  intro a ha
  rw [mem_support_iff, shift_coeff_eq] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := pdeg_eq_pdeg_add2 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeff_eq_constantCoeff {ι K : Type} [Field K] (Q : NSEq.AlgEqGt K (m + 1) ι)
    (a : Mon fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : WittPt p ι K) Q = Q := by
    have h0 : WittPt.map (C : K →+* Alg K fun _ : ι => m + 1) (0 : WittPt p ι K) + genPt p _ K =
        genPt p _ K := by
      funext l
      simp [WittPt.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [CoreLib.JetTheory.Jet.ev]
    congr 2
    funext v
    exact genPt_dep_coeff_eq_dep v
  have h2 := shift_coeff_eq (p := p) (m := m) (0 : WittPt p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [CoreLib.JetTheory.Jet.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma le_pdeg_one {ι : Type} [DecidableEq ι] (a : Mon fun _ : ι => m + 1)
    (v : VarT fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ pdeg p a v.1.1 := by
  classical
  rw [pdeg, Finsupp.weight_apply, Finsupp.sum]
  by_cases fn94 : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) fn94)
    simp
  · rw [Finsupp.notMem_support_iff.mp fn94, zero_mul]
    exact Nat.zero_le _

lemma pred_shift_and_shift {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : WittPt p ι Ω)
    (Q : NSEq.AlgEqGt K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, Pred43 p m w (shift p m x Q) ∧ eq7 p m w (shift p m x Q) ≠ 0 := by
  classical
  have h6 : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (pdeg p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := pdeg_eq_pdeg_add2 ha'
      have hle : pdeg p I ≤ pdeg p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have x2 := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, pdeg p a' l = 0 := by
        intro l
        have h1 := x2 l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra fn94
      have h1 := le_pdeg_one (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero fn94) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at fn94
      omega
    have h8 : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeff_eq_constantCoeff (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, zero_mvPolynomial_coeff_eq]
    rw [shift_coeff_eq, h8] at h1
    simp only [CoreLib.JetTheory.Jet.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h6)
  obtain ⟨a₀, ha₀, x3⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => pow4 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : VarT (fun _ : ι => m + 1) => pow4 p m v.1.2) a₀,
    fun a ha => x3 a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : Alg Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [zero_mvPolynomial_coeff_eq] at h1
  rw [eq7, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma sum_mem_pdeg_eq {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : Mon dep)
    (U : Finset ι) :
    ∑ k ∈ U, pdeg p a k =
      Finsupp.weight (fun v : VarT dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [pdeg, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma weight_single_one_eq2 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma weight_le_add {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma weight_le_mul {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := weight_le_add ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma support_weight_le_sum {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact weight_le_add ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma sum_mem_pdeg_le {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : Alg S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (mulSum p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, pdeg p a k ≤ ∑ l ∈ V, pdeg p b l := by
  classical
  set h6 : VarT (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set h8 : VarT (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : VarT (fun _ : ι => m + 1), ∀ a ∈ (mulSum p m J (X v)).support,
      Finsupp.weight h6 a ≤ h8 v := by
    intro v a ha
    simp only [mulSum, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have x2 := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst x2
    rw [zero_add]
    erw [weight_single_one_eq2]
    simp only [h6, h8]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have h9 : ∀ (b : Mon fun _ : ι => m + 1) (c : S), ∀ a ∈ (mulSum p m J (monomial b c)).support,
      Finsupp.weight h6 a ≤ Finsupp.weight h8 b := by
    intro b c a ha
    simp only [mulSum, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (Alg S fun _ : κ => m + 1) c).support, Finsupp.weight h6 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := support_weight_le_sum h6 b.support (fun v => (mulSum p m J (X v)) ^ b v) (fun v => b v * h8 v)
      (fun v _ => weight_le_mul h6 (hX v) (b v))
    have := weight_le_add h6 h1 (by simpa [Finsupp.prod, mulSum] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sum_mem_pdeg_eq, sum_mem_pdeg_eq]
  exact h9 b _ a hab

lemma wdeg_eq_sum_pdeg_div {ι : Type} [Fintype ι] [DecidableEq ι] (I : Mon fun _ : ι => m + 1) :
    wdeg p (1 : ι → ℝ) I = ((∑ i, pdeg p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, pdeg p I i) = ∑ i ∈ Finset.univ, pdeg p I i from rfl, sum_mem_pdeg_eq]
  simp only [wdeg, varWt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma aeval_isWeightedHomogeneous {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma weight_eq_gt_pow {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : Alg S fun _ : ι => m + 1) :
    ∀ a ∈ (mulSum p m J (eq7 p m w P)).support,
      Finsupp.weight (fun v => pow4 p m v.1.2) a = w := by
  intro a ha
  have hom := aeval_isWeightedHomogeneous
    (w := fun v : VarT (fun _ : ι => m + 1) => pow4 p m v.1.2)
    (w' := fun v : VarT (fun _ : κ => m + 1) => pow4 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : VarT fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : VarT (fun _ : κ => m + 1) => pow4 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : VarT (fun _ : κ => m + 1) => pow4 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : VarT fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def eqOneEq2 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    VarT (fun _ : μ => m + 1) → VarT (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma injective_eqOne2 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (eqOneEq2 m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [eqOneEq2, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma mulSum_eq_gt_symm {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : Alg S fun _ : μ => m + 1) :
    mulSum p m (fun i j => a (e.symm i) (e.symm j)) (rename (eqOneEq2 m e) P) =
      rename (eqOneEq2 m e) (mulSum p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [mulSum, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [eqOneEq2]
  · exact (rename_X (R := S) (eqOneEq2 m e) (⟨(k, v.1.2), v.2⟩ : VarT fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma pdeg_mapDomain_eq_pdeg {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : Mon fun _ : μ => m + 1) (i : μ) :
    pdeg p (Finsupp.mapDomain (eqOneEq2 m e) I) (e i) = pdeg p I i := by
  unfold pdeg
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [eqOneEq2]

lemma mulSum_coeff_eq_prod (hT : FactPrimeCommRingAlgFin) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : Alg S fun _ : μ => m + 1)
    (I : Mon fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => pdeg p I' (e.symm i)) ≤
      toLex (fun i => pdeg p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (mulSum p m a P).coeff I = (∏ i, a i i ^ pdeg p I i) * P.coeff I := by
  classical
  have h6 : ∀ J : Mon fun _ : μ => m + 1,
      pdeg p (Finsupp.mapDomain (eqOneEq2 m e) J) = fun i => pdeg p J (e.symm i) := by
    intro J
    funext i
    simpa using pdeg_mapDomain_eq_pdeg (p := p) e J (e.symm i)
  have key := hT p m n S (rename (eqOneEq2 m e) P) (Finsupp.mapDomain (eqOneEq2 m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [mulSum_eq_gt_symm, coeff_rename_mapDomain _ (injective_eqOne2 m e),
      coeff_rename_mapDomain _ (injective_eqOne2 m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [pdeg_mapDomain_eq_pdeg]
  · intro I' hI'
    rw [support_rename_of_injective (injective_eqOne2 m e), Finset.mem_image] at hI'
    obtain ⟨J, tendstoAtTop, rfl⟩ := hI'
    rw [h6, h6]
    exact hI J tendstoAtTop
  · intro i j hij
    apply ha
    simpa using hij

lemma mulSum_coeff_eq_prod_pow_pdeg_mul (hT : FactPrimeCommRingAlgFin) {r' r : ℕ} {S : Type} [CommRing S]
    (P : Alg S fun _ : Fin r' ⊕ Fin r => m + 1) (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => pdeg p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => pdeg p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (mulSum p m a P).coeff I = (∏ i, a i i ^ pdeg p I i) * P.coeff I :=
  mulSum_coeff_eq_prod hT finSumFinEquiv P I a hI ha

end Helpers

end ExplicitBounds2.NS393.Zero4.FactPrimeField4
