module
public import Arithmetic.CoreLib.JetTheory.ZeroConstantCoeffEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq22
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def aux45 (l : ι) (k : ℕ) (h : k < dep l) : VarT dep := ⟨(l, k), h⟩

theorem pdeg_zero_mon_dep_eq_zero : pdeg p (0 : Mon dep) = 0 := funext fun _ => map_zero _

theorem pdeg_add_eq_pdeg_add_pdeg (I J : Mon dep) : pdeg p (I + J) = pdeg p I + pdeg p J := funext fun _ => map_add _ _ _

theorem pdeg_smul_eq_smul (n : ℕ) (I : Mon dep) : pdeg p (n • I) = n • pdeg p I := funext fun _ => map_nsmul _ _ _

theorem pdeg_single_one_eq_one_eq_pow (v : VarT dep) (s : ℕ) : pdeg p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [pdeg, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem pdeg_single_aux_eq (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    pdeg p (Finsupp.single (aux45 l k h) s) = Pi.single l (s * p ^ k) :=
  pdeg_single_one_eq_one_eq_pow _ _

theorem one_le_pdeg (hp : 0 < p) {I : Mon dep} (hI : I ≠ 0) : ∃ l, 1 ≤ pdeg p I l := by
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 fn94))
  refine ⟨v.1.1, ?_⟩
  rw [← e, pdeg_add_eq_pdeg_add_pdeg, pdeg_single_one_eq_one_eq_pow, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def Eq2 (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (Alg A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (pdeg p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, pdeg_zero_mon_dep_eq_zero]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, pdeg_add_eq_pdeg_add_pdeg]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_dep {J : Mon dep} {a : A} (ha : a ∈ Φ (pdeg p J)) : monomial J a ∈ Eq2 p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def closureAbsExists (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem gradedMonoid_closureAbs (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (closureAbsExists w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [closureAbsExists, closureAbsExists, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (closureAbsExists w₀ ν) := gradedMonoid_closureAbs w₀ ν

omit [DecidableEq ι] in
theorem eq_smul_and_eq {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ closureAbsExists w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : closureAbsExists w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : closureAbsExists w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem mul_coeff_single_one (v : VarT dep) (P Q : Alg A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : Alg A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem prod_mem_coeff_single {β : Type} (v : VarT dep) (s : Finset β) {f : β → Alg A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, mul_coeff_single_one, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def carrierEqAbsZeroConstantOne_mem' : Submonoid (Alg A dep) where
  carrier := {T | ZeroConstantCoeffEq p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_carrierEq_dep_iff {T : Alg A dep} : T ∈ carrierEqAbsZeroConstantOne_mem' p dep A ↔ ZeroConstantCoeffEq p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : Alg A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_spanAbs_pdeg (T : Alg A dep) (I : Mon dep) : T.coeff I ∈ spanAbsExistsPdegEq p K T (pdeg p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem gradedMonoid_spanAbs (h : ZeroConstantCoeffEq p T) : SetLike.GradedMonoid (spanAbsExistsPdegEq p K T) where
  one_mem := by
    have := coeff_mem_spanAbs_pdeg (p := p) K T 0
    rwa [pdeg_zero_mon_dep_eq_zero, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem4 K hx hy

theorem coeff_single_aux_one (hp : (p : A) = 0) (h : ZeroConstantCoeffEq p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (aux45 l k hk) 1) = T.coeff (Finsupp.single (aux45 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff_single_dsimp_only hp l k 1 hk).symm

theorem coeff_single_aux_zero (hp : (p : A) = 0) (h : ZeroConstantCoeffEq p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (aux45 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.coeff_single_pow_eq hp (aux45 l k (by omega)) hk.symm one_ne_zero
  rw [coeff_single_aux_one hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end CoreLib.JetTheory.Jet.NSEq22
