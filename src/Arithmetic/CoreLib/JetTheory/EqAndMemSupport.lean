module
public import Mathlib

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.AuxPoly
open MvPolynomial

variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}

variable (f e) in
def up : (σ →₀ ℕ) →+ (τ →₀ ℕ) :=
  Finsupp.liftAddHom fun v => (Finsupp.singleAddHom (f v)).comp (AddMonoidHom.mulLeft (e v))

theorem single_eq_single_mul (v : σ) (k : ℕ) : up f e (Finsupp.single v k) = Finsupp.single (f v) (e v * k) := by
  simp [up]

theorem eq_mul (hf : Function.Injective f) (a : σ →₀ ℕ) (v : σ) : up f e a (f v) = e v * a v := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
  | single u k =>
    rw [single_eq_single_mul, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, hf.ne h]

theorem eq_zero17 (a : σ →₀ ℕ) {w : τ} (hw : w ∉ Set.range f) : up f e a w = 0 := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb]
  | single u k => rw [single_eq_single_mul, Finsupp.single_apply, ite_eq_right fun h => hw ⟨u, h⟩]

theorem injective4 (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) : Function.Injective (up f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [eq_mul hf, eq_mul hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this

theorem eq155 [Finite σ] (hf : Function.Injective f) {b : τ →₀ ℕ} (h0 : ∀ w ∉ Set.range f, b w = 0)
    (hd : ∀ v, e v ∣ b (f v)) : ∃ a, up f e a = b := by
  choose a ha using hd
  refine ⟨Finsupp.equivFunOnFinite.symm a, Finsupp.ext fun w => ?_⟩
  by_cases hw : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hw
    rw [eq_mul hf, ha]
    rfl
  · rw [eq_zero17 _ hw, h0 w hw]

theorem weight_eq_weight {w : σ → ℝ} {w' : τ → ℝ} (h : ∀ v, e v * w' (f v) = w v) (a : σ →₀ ℕ) :
    Finsupp.weight w' (up f e a) = Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [single_eq_single_mul, Finsupp.weight_single, Finsupp.weight_single, ← h u, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    ring

variable {K : Type} [CommRing K]

theorem monomial_one_eq_monomial {A : Type} [CommRing A] [Algebra K A] {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ A}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) (a : σ →₀ ℕ) : φ (monomial a 1) = monomial (up f e a) 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ← mul_one (1 : K), ← mul_one (1 : A), ← monomial_mul_monomial, ← monomial_mul_monomial, map_mul,
      ha, hb]
  | single u k => rw [single_eq_single_mul, ← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, hφ, pow_mul]

theorem monomial_eq_monomial {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) (a : σ →₀ ℕ) (c : K) : φ (monomial a c) = monomial (up f e a) c := by
  have h1 : (monomial a c : MvPolynomial σ K) = c • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, monomial_one_eq_monomial hφ, smul_monomial, smul_eq_mul, mul_one]

theorem aux115 {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {Q : MvPolynomial σ K} {b : τ →₀ ℕ} (hb : b ∈ (φ Q).support) :
    ∃ a ∈ Q.support, up f e a = b := by
  classical
  rw [Q.as_sum, map_sum] at hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [monomial_eq_monomial hφ] at hab
  exact ⟨a, ha, (Finset.mem_singleton.1 (support_monomial_subset hab)).symm⟩

theorem eq_and_mem_support {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {R : MvPolynomial τ K} (hR : ∀ b ∈ R.support, ∃ a, up f e a = b) :
    ∃ Q, φ Q = R ∧ ∀ a ∈ Q.support, up f e a ∈ R.support := by
  classical
  choose! g hg using hR
  refine ⟨∑ b ∈ R.support, monomial (g b) (R.coeff b), ?_, fun a ha => ?_⟩
  · rw [map_sum]
    conv_rhs => rw [R.as_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [monomial_eq_monomial hφ, hg b hb]
  · obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 (support_sum ha)
    rw [Finset.mem_singleton.1 (support_monomial_subset hab), hg b hb]
    exact hb

end CoreLib.JetTheory.Jet.AuxPoly
