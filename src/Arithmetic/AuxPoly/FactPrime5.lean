import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

private theorem killCompl_coeff_eq_coeff {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have h6 : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [h6]
  | add G H hG hH => simp [hG, hH]

private theorem weight_mapDomain_eq_eq {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem weight_varT_eq_gt_one (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : Mon dep) :
    weight (fun v : VarT dep => p ^ v.1.2) a = ∑ l, pdeg p a l := by
  simp only [pdeg, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_varT_eq_gt_pow_one_eq (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : Mon dep}
    (h : pdeg p b = pdeg p a + pdeg p c) :
    weight (fun v : VarT dep => p ^ v.1.2) b =
      weight (fun v : VarT dep => p ^ v.1.2) a + weight (fun v : VarT dep => p ^ v.1.2) c := by
  rw [weight_varT_eq_gt_one, weight_varT_eq_gt_one, weight_varT_eq_gt_one, h, ← Finset.sum_add_distrib]
  rfl

private theorem pow_one_le_pdeg (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : Mon dep} {u : VarT dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ pdeg p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : VarT dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [pdeg] using h

private theorem pdeg_single_one_eq_one_eq_pow (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : VarT dep) (l : ι) :
    pdeg p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [pdeg, weight_single]

private theorem pdeg_single_one_eq {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : Mon dep} {v : VarT dep} (ha : a ∈ (D p K I (X v)).support) :
    pdeg p (Finsupp.single v 1) = pdeg p a + pdeg p I := by
  obtain ⟨b, hb, e⟩ := pdeg_eq_pdeg_add2 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def killComplEqAlg (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (VarT dep)) :
    Alg K dep →ₐ[K] MvPolynomial {v // v ∉ S} (Alg K dep) :=
  ((killCompl (R := Alg K dep) Subtype.val_injective).restrictScalars K).comp (field42 p dep K)

private theorem killCompl_coeff_eq_mapDomain {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (VarT dep)) (Q : Alg K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (killComplEqAlg p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  killCompl_coeff_eq_coeff _ _ _

theorem factPrime60 : FactPrimeField34 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨killComplEqAlg p K S, ⟨fun v fn94 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, killCompl_coeff_eq_mapDomain S⟩
  · have h8 : v ∈ S := by
      by_contra h
      exact fn94 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [killCompl_coeff_eq_mapDomain, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, zero_eq8]
      rfl
    · by_contra h6
      obtain ⟨a, ha⟩ := ne_zero_iff.1 h6
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (pdeg_single_one_eq (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := pow_one_le_pdeg p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [pdeg_single_one_eq_one_eq_pow, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h8 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, killCompl_coeff_eq_mapDomain] at hβ
    rw [← weight_mapDomain_eq_eq]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (eq_imp_single_one (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (Alg K (constDep r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_varT_eq_gt_pow_one_eq p (pdeg_single_one_eq (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeff_eq_coeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : VarT (constDep r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [killCompl_coeff_eq_mapDomain] at ha
    obtain ⟨b, hb, e⟩ := pdeg_eq_pdeg_add2 ha
    rw [← weight_mapDomain_eq_eq, ← weight_varT_eq_gt_pow_one_eq p e]
    exact hQ b hb

end Arithmetic2.AuxPoly
