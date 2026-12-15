import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial CoreLib.JetTheory.Jet

section Pred43
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma Pred43.mul {a b : ℕ} {P P' : Alg S fun _ : κ => m + 1} (hP : Pred43 p m a P)
    (hP' : Pred43 p m b P') : Pred43 p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma Pred43.pow {a : ℕ} {P : Alg S fun _ : κ => m + 1} (hP : Pred43 p m a P) (n : ℕ) :
    Pred43 p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end Pred43

namespace FactPrimeField23

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def weightVarTEqGtAdd (p : ℕ) (m : ℕ) {κ : Type} (a : Mon fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : VarT fun _ : κ => m + 1 => pow4 p m v.1.2) a

def eq13 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (Alg S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < weightVarTEqGtAdd p m a})

lemma zero_lt_pow5 (v : VarT fun _ : κ => m + 1) : 0 < pow4 p m v.1.2 := by
  have fn94 := v.2
  unfold pow4
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at fn94; omega)

lemma zero_lt_weightVar {a : Mon fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < weightVarTEqGtAdd p m a := by
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.mp ha
  unfold weightVarTEqGtAdd
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • pow4 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr fn94))
  exact Nat.mul_pos (Nat.pos_of_ne_zero fn94) (zero_lt_pow5 v)

omit [Fact p.Prime] in
lemma mem_iff_mem_support_lt_weightVar {w : ℕ} {P : Alg S fun _ : κ => m + 1} :
    P ∈ eq13 p m κ S w ↔ ∀ a ∈ P.support, w < weightVarTEqGtAdd p m a := by
  unfold eq13
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold weightVarTEqGtAdd
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_eq_zero9 {w : ℕ} {P : Alg S fun _ : κ => m + 1}
    (hP : P ∈ eq13 p m κ S w) {I : Mon fun _ : κ => m + 1} (hI : weightVarTEqGtAdd p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_iff_mem_support_lt_weightVar.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma pred_one {P : Alg S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    Pred43 p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact zero_lt_weightVar this

lemma pow_mem3 {P : Alg S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ eq13 p m κ S w := by
  rw [mem_iff_mem_support_lt_weightVar]
  intro a ha
  have := (pred_one (p := p) (m := m) hP).pow (w + 1) a ha
  unfold weightVarTEqGtAdd
  omega

lemma mul_coeff_eq_constantCoeff {w : ℕ} {F : Alg S fun _ : κ => m + 1} (hF : Pred43 p m w F)
    (c : Alg S fun _ : κ => m + 1) {I : Mon fun _ : κ => m + 1} (hI : weightVarTEqGtAdd p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab h6
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact h6 (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := zero_lt_weightVar (p := p) (m := m) hα
      have h3 : weightVarTEqGtAdd p m I = weightVarTEqGtAdd p m α + weightVarTEqGtAdd p m β := by
        rw [← hab]; unfold weightVarTEqGtAdd; rw [map_add]
      unfold weightVarTEqGtAdd at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma isUnit7 {w : ℕ} {b : Alg Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (eq13 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (eq13 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (eq13 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem3 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma constantCoeff_mul_coeff_eq {w : ℕ} {F G a b : Alg Ω fun _ : κ => m + 1} (hF : Pred43 p m w F)
    (h : Ideal.Quotient.mk (eq13 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (eq13 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : Mon fun _ : κ => m + 1} (hI : weightVarTEqGtAdd p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (eq13 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, fn94⟩ := (isUnit7 (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, fn94]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_eq_zero9 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_eq_zero9 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [weightVarTEqGtAdd])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, mul_coeff_eq_constantCoeff hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma ltCoeff_iff_truncate_eq_truncate {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    NSEq.LtCoeffEq n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma eq152 {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : WittPt p ι S} (h : ∀ l, NSEq.LtCoeffEq (m + 1) (x l) (x' l)) (Q : Alg K
        fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma map_eq3 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : WittPt p ι S) (Q : Alg K dep) :
    f (ev K dep x Q) = ev K dep (WittPt.map f.toRingHom x) Q := by
  unfold ev WittPt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def fn93 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (Alg S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * genPt p (fun _ : μ => m + 1) S k

def sumMulEq (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    Alg S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := VarT fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma constantCoeff_sumMul_eq_zero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (sumMulEq m c) = 0 := by
  unfold sumMulEq
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def mulSumMem (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    Alg S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-sumMulEq m c) ^ i

lemma map_sumMul_eq_sumMul (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (sumMulEq m c) = sumMulEq m (f ∘ c) := by
  simp only [sumMulEq, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma map_mulSum_eq_mulSum (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (mulSumMem m w t c) = mulSumMem m w (f t) (f ∘ c) := by
  unfold mulSumMem
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, map_sumMul_eq_sumMul]

variable (p) in
def elimEqGt15 (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    WittPt p (Option ι ⊕ ι) (Alg S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (fn93 m u (y none))
      fun l => fn93 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (mulSumMem m w (t l) (y (some l)))

lemma map_genPt_eq {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (genPt p dep S k) = genPt p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [genPt, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma map_eq_map_comp3 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (fn93 m a c) = fn93 m (WittVector.map f a) (f ∘ c) := by
  unfold fn93
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, map_genPt_eq, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma map_elimEq_eq_elimEq_map_eq_gt (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    WittPt.map (MvPolynomial.map f) (elimEqGt15 p m w u u' t y) =
      elimEqGt15 p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [WittPt.map, elimEqGt15, map_eq_map_comp3]; rfl
  · simp [WittPt.map, elimEqGt15, map_eq_map_comp3, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, map_mulSum_eq_mulSum]
    rfl

lemma ltCoeff_add_one (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : NSEq.LtCoeffEq (m + 1) a a') (c : μ → S) : NSEq.LtCoeffEq (m + 1) (fn93 m a c)
        (fn93 m a' c) := by
  have hC : NSEq.LtCoeffEq (m + 1) (WittVector.map (C : S →+* Alg S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [ltCoeff_iff_truncate_eq_truncate] at hC ⊢
  unfold fn93
  rw [map_add, map_add, hC]

lemma elimEq_eq_elimEq {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : NSEq.LtCoeffEq (m + 1) u v)
    (hu' : ∀ l, NSEq.LtCoeffEq (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0)
        (t : ι → S)
    (y : Option ι → μ → S) (R : Alg K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (elimEqGt15 p m w u u' t y) R = ev K _ (elimEqGt15 p m w v v' t y) R := by
  apply eq152
  rintro ((_ | l) | l)
  · exact ltCoeff_add_one m hu _
  · simp only [elimEqGt15, Sum.elim_inl, Option.elim, h0]
    exact ltCoeff_add_one m (hu' l) _
  · exact fun _ _ => rfl

lemma coeff_zero_eq_coeff_zero_add_sumMul (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (fn93 m a c).coeff 0 = C (a.coeff 0) + sumMulEq m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : fn93 m a c = fn93 m a c)
  simp only [fn93, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, genPt, sumMulEq]

end Witt

end FactPrimeField23

end ExplicitBounds2.NS393.Zero4
