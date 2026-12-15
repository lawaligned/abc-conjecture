import Arithmetic.ExplicitBounds.NSAlgAlgEq.LtCoeffIffTruncateEq
import Arithmetic.ExplicitBounds.NSAlgAlgEq.FactPrime

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Sec24
variable {p : ℕ} [Fact p.Prime]

def eqCarrierEqAbsLeCoeff {S : Type} [CommRing S] (Φ : NSAux32.RFiltration S) (m : ℕ) : NSAux32.RFiltration (WittVector p S) where
  F γ := { carrier := {a | NSAux32.LeCoeffMemMulPow Φ γ m a}
           zero_mem' := NSAux32.LeCoeffMemMulPow.trivObj
           add_mem' := fun ha hb => NSAux32.LeCoeffMemMulPow.add ha hb
           neg_mem' := fun ha => NSAux32.LeCoeffMemMulPow.sub6 ha }
  one := NSAux32.LeCoeffMemMulPow.one_one
  mul := fun ha hb => NSAux32.LeCoeffMemMulPow.mul ha hb

theorem monotone_eqCarrier_eq4 {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (eqCarrierEqAbsLeCoeff (p := p) Φ m).F := fun _ _ h _ ha => NSAux32.LeCoeffMemMulPow.mono hΦ ha h

def eqCarrierEqGt (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : NSAux32.RFiltration (Alg S fun _ : κ => n) :=
  NSAux32.eqCarrierEqAbsMem S fun v => -pow4 p v

omit [Fact p.Prime] in
private theorem weight_varT_eq_gt_sub_pow_eq {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    Finsupp.weight (fun v : VarT dep => -pow4 p v) a = -Finsupp.weight (pow4 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem mem_eqCarrier_zero2 {S κ : Type} [CommRing S] {n : ℕ} (P : Alg S fun _ : κ => n) :
    P ∈ (eqCarrierEqGt p S κ n).F 0 := by
  refine NSAux32.mem_eqCarrier_iff_mem_support_weight_le.2 fun a _ => ?_
  rw [weight_varT_eq_gt_sub_pow_eq, neg_nonpos]
  exact zero_le_weight_pow a

theorem mem_eqCarrier_add_one {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : Alg S fun _ : κ => m + 1} (h : P ∈ wtGE p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (eqCarrierEqGt p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine NSAux32.mem_eqCarrier_iff_mem_support_weight_le.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ wdeg p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (pow4 p) a := by
    rw [← wdeg_one_mul_pow_eq_mul]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ wdeg p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (pow4 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (pow4 p) a := by exact_mod_cast h3
  rw [weight_varT_eq_gt_sub_pow_eq]
  linarith

omit [Fact p.Prime] in
theorem genPt_eq_gt_add_one_coeff_mem {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (genPt p (fun _ : κ => m + 1) S i).coeff j ∈ (eqCarrierEqGt p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (genPt p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [genPt, hj]
  rw [h]
  simpa [pow4, eqCarrierEqGt] using
    NSAux32.mem_eqCarrier (R := S) (fun v : VarT (fun _ : κ => m + 1) => -pow4 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem truncate_add_one_map {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : VarT (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (genPt p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  have h : (genPt p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [genPt, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem isNilpotent_one_coeff_one {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : WittPt p κ A)
    (hε : ∀ J : Mon fun _ : κ => m + 1, (t : ℝ) ≤ wdeg p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : VarT (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h9 : (t : ℝ) ≤ wdeg p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := wdeg_one_mul_pow_eq_mul (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, pow4] at h
    push_cast at h
    have hd : wdeg p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ h9
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Sec24

def supEqGt {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def carrierEqAbsMemSupport (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

def carrierEqZero_mem' {R : Type} [CommRing R] (𝔉 : NSAux32.RFiltration R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem field_eq_field_eq (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (field3 c x Q) = field3 (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem field_eq_field_comp (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (field8 c x Θ a) = field8 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [field8, Polynomial.hom_eval₂, field8]
  congr 1
  exact RingHom.ext fun Q => field_eq_field_eq g c x Q

private theorem field_mem_totalDegree (𝔉 : NSAux32.RFiltration B) (h6 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    field3 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [field3, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have fn94 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (NSAux32.RFiltration.aux167 𝔉 (Q.coeff a))
    (NSAux32.RFiltration.aux5 𝔉 fun i (_ : i ∈ a.support) => NSAux32.RFiltration.pow 𝔉 (fn94 i) (a i))
  refine h6 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem field_mem_supEq (𝔉 : NSAux32.RFiltration B) (h6 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    field8 c x Θ a ∈ 𝔉.F (supEqGt a) := by
  rw [field8, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => h6 ?_ (𝔉.mul (field_mem_totalDegree 𝔉 h6 hc hx (a.coeff k))
    (by simpa using NSAux32.RFiltration.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem field_sub_field_mem2 (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : field3 c x Q - field3 c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, field_eq_field_eq, field_eq_field_eq, h]

private theorem field_sub_field_mem (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ field60 : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - field60 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    field8 c x Θ a - field8 c x' field60 a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, field_eq_field_comp, field_eq_field_comp, h, Ideal.Quotient.eq.2 hΘ]

private theorem inr_mvPolynomial_mem_carrierEq {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ carrierEqAbsMemSupport ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem inl_mvPolynomial_pow_mem {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ carrierEqAbsMemSupport ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem field_add_inl_sub {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    field8 c x (Θ + X (.inl u)) a - field8 c x Θ a -
      field8 c x Θ (Polynomial.derivative a) * X (.inl u) ∈ carrierEqAbsMemSupport ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (carrierEqAbsMemSupport ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inl_mvPolynomial_pow_mem u
  rw [map_sub, map_sub, map_mul, field_eq_field_comp, field_eq_field_comp, field_eq_field_comp, map_add]
  simp only [field8, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)

def maxOneAdd : ℕ :=
  max (1 + max (supEqGt 𝓜.W) (supEqGt (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def supEqGtSupEqAdd [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => supEqGt (𝓜.el f)) + 2 + 2 * maxOneAdd 𝓜

variable {S : Type} [CommRing S]

def subMulFieldCompEq (c : γ → S) (T : Fin s → S) (Θ s3 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C s3 * (field8 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    field8 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    field8 (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def subMulField (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (field3 (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - field3 (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def fn258 (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (field8 c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - field8 c T Θ (𝓜.el f) * vb)

theorem subMul_mem_carrierEq_unit_fin (c : γ → S) (T : Fin s → S) (Θ s3 : S) :
    subMulFieldCompEq 𝓜 c T Θ s3 ∈ carrierEqAbsMemSupport Unit (Fin s) S := by
  have h1 := field_sub_field_mem (carrierEqAbsMemSupport Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (field60 := C Θ + X (.inl ()))
    (fun i => by simpa using inr_mvPolynomial_mem_carrierEq (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := field_add_inl_sub (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [subMulFieldCompEq]
  convert Ideal.mul_mem_left _ (-C s3) (add_mem h1 h2) using 2
  ring

theorem subMul_mem_carrierEq_unit (c : γ → S) (T : Fin s → S) (vb : S) :
    subMulField 𝓜 c T vb ∈ carrierEqAbsMemSupport Unit (Fin s) S := by
  have h := field_sub_field_mem2 (carrierEqAbsMemSupport Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using inr_mvPolynomial_mem_carrierEq (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section fn224
variable (𝔉 : NSAux32.RFiltration S) (h6 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include h6

theorem subMul_mem_eqEq_zero_maxOne (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ s3 : S}
    (hΘ : Θ ∈ 𝔉.F 1) (h9 : s3 ∈ 𝔉.F 1) :
    subMulFieldCompEq 𝓜 c T Θ s3 ∈ (eqEq2 𝔉 0).F (maxOneAdd 𝓜) := by
  have hm := monotone_eqEq2 h6 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (eqEq2 𝔉 0).F 1 :=
    fun v => hm zero_le_one (mem_eqEq v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (eqEq2 𝔉 0).F 1 :=
    mem_eqEq2 0
  have hc' : ∀ g, (C ∘ c) g ∈ (eqEq2 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := field_mem_supEq _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := field_mem_supEq _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (eqEq2 𝔉 0).mul
    (field_mem_supEq _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (mem_eqEq (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (supEqGt 𝓜.W : ℤ) (supEqGt (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((eqEq2 𝔉 0).mul (neg_mem (hC h9)) h4)
  simp only [maxOneAdd]
  push_cast
  omega

theorem subMul_mem_eqEq_zero (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : subMulField 𝓜 c T vb ∈ (eqEq2 𝔉 0).F (maxOneAdd 𝓜) := by
  have hm := monotone_eqEq2 h6 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (eqEq2 𝔉 0).F 1 :=
    fun v => hm zero_le_one (mem_eqEq v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (eqEq2 𝔉 0).F 1 :=
    mem_eqEq2 0
  have hc' : ∀ g, (C ∘ c) g ∈ (eqEq2 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := field_mem_totalDegree _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := field_mem_totalDegree _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((eqEq2 𝔉 0).mul ((eqEq2 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [maxOneAdd]
  push_cast
  omega

theorem mem_one_add_supEq (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (fn94 : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (h8 : η' ∈ 𝔉.F 0) (f : Φ) :
    fn258 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (supEqGt (𝓜.el f) + 1)) := by
  have h1 := field_mem_supEq 𝔉 h6 hc (fun i => add_mem (hT i) (h6 zero_le_one (hε i)))
    (add_mem hΘ (h6 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h6 zero_le_one h8))
  have h3 := 𝔉.mul (field_mem_supEq 𝔉 h6 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (fn94 _) (sub_mem h2 h3)

end fn224

theorem mem30 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (h8 : η' ∈ I) (f : Φ) :
    fn258 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := field_sub_field_mem I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (field60 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : fn258 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((field8 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          field8 c T Θ (𝓜.el f)) * (vb + η') +
        field8 c T Θ (𝓜.el f) * η') := by
    rw [fn258]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ h8))

variable {S' : Type} [CommRing S']

theorem eq_comp (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (fn258 𝓜 c T Θ vb v ε η η' f) =
      fn258 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [fn258, map_mul, map_sub, map_add, field_eq_field_comp, Function.comp_def]

theorem eval₂Hom_subMul_eq_sub_mul_field_comp (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ s3 : S) :
    eval₂Hom g y (subMulFieldCompEq 𝓜 c T Θ s3) =
      -g s3 * (field8 (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        field8 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        field8 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [subMulFieldCompEq, map_mul, map_neg, map_sub, map_add, field_eq_field_comp,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem eval₂Hom_subMul_eq_sub (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (subMulField 𝓜 c T vb) =
      -g vb * (field3 (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - field3 (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [subMulField, map_mul, map_neg, map_sub, map_add, field_eq_field_eq, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)

theorem isUnit_add_field_and {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : IsUnitFieldAnd 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * field3 c T 𝓜.dl = 1)
    (he : v e * field8 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h9 : ∀ i, IsNilpotent ((ε i).coeff 0)) (h10 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (field8 c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - field8 c T Θ 𝓜.W -
        field8 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (h8 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (field3 c
          (fun i => T i + ε i) 𝓜.dl - field3 c T 𝓜.dl) * (v b + η'))) :
    ∃ (field60 : WittVector p A) (v' : Φ → WittVector p A), IsUnitFieldAnd 𝓜 c (T + ε) field60 v' ∧
      ∀ f, NSEq.LtCoeffEq (m + 1) (v' f) (v f * (1 + fn258 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h9 i)
  have h11 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h10
  have h14 : IsUnit (WittVector.constantCoeff (field3 c x 𝓜.dl)) := by
    have h := field_sub_field_mem2 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← field_eq_field_eq, ← field_eq_field_eq] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : NSEq.LtCoeffEq (m + 1)
      ((Polynomial.C (field3 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [ltCoeff_iff_truncate_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at h8
    linear_combination (tr (field3 c T 𝓜.dl)) * h8 +
      (1 - (tr (field3 c x 𝓜.dl) - tr (field3 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h15 : IsUnit (((Polynomial.derivative
      (Polynomial.C (field3 c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using h14
  obtain ⟨d, hd, h16⟩ := factPrime81 p A (m + 1) _ _ (Nat.succ_pos m) hD h15
  have h17 : field3 c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : NSEq.LtCoeffEq (m + 1) ((𝓜.W.map (field3 c x)).eval (Θ + η)) 0 := by
    rw [ltCoeff_iff_truncate_eq, Polynomial.eval_map, map_zero]
    change tr (field8 c x (Θ + η) 𝓜.W) = 0
    have h18 := congrArg tr hP.2.1
    have h19 := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h18 h19
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (field8 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (field8 c x (Θ + η) 𝓜.W)) * h19 +
      (tr (v e) * tr (field8 c T Θ (Polynomial.derivative 𝓜.W))) * h18 +
      (tr (field8 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * h19
  have h20 :
      IsUnit (((Polynomial.derivative (𝓜.W.map (field3 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (field8 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := field_sub_field_mem (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 h11
      (Polynomial.derivative 𝓜.W)
    rw [← field_eq_field_comp, ← field_eq_field_comp] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨field60, h22, h24⟩ := factPrime81 p A (m + 1) _ _ (Nat.succ_pos m) hW h20
  rw [Polynomial.eval_map] at h22
  refine ⟨field60, fun f => d * field8 c x field60 (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d h17, h22, fun f => ?_⟩, fun f => ?_⟩
  · change field3 c x 𝓜.dl * (d * field8 c x field60 (𝓜.el f)) =
      field8 c x field60 (𝓜.el f)
    rw [← mul_assoc, h17, one_mul]
  · rw [ltCoeff_iff_truncate_eq] at h16 h24 ⊢
    have h25 : tr (field8 c x field60 (𝓜.el f)) =
        tr (field8 c x (Θ + η) (𝓜.el f)) := by
      rw [field_eq_field_comp, field_eq_field_comp, h24]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h16, h25]
    simp only [fn258, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (field8 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (field8 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end ExplicitBounds2.NSAlgAlgEq
