import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.WeightEqIndWtEq

noncomputable section
namespace Arithmetic2.Assembly
open CoreLib.JetTheory.TransferProp (Fpbar)
open CoreLib.JetTheory.Jet (Mon VarT Alg weightEqGt)
open CoreLib.JetTheory.Jet.NSDepLeMem (weight_eq_sum2 weightEq_add_eq_weightEq weightEq_single_eq_mul)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem sumOne_add_eq_sumOne (ω : ι → ℝ) (t s : VarT dep → ℕ) :
    sumOneMul p ω (t + s) = sumOneMul p ω t + sumOneMul p ω s := by
  simp only [sumOneMul, divPowOne, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem sumOne_eq_weightEq (ω : ι → ℝ) (s : Mon dep) :
    sumOneMul p ω s = weightEqGt p ω s := by
  rw [weightEqGt, weight_eq_sum2]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [divPowOne]
  ring

variable (p) in
private def ImpEqAdd (a : Mon dep) (t u : VarT dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, sumOneMul p ω u = sumOneMul p ω t + weightEqGt p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem impEq_add {a b : Mon dep} {t e u : VarT dep → ℕ} (hb : ImpEqAdd p b t e)
    (ha : ImpEqAdd p a e u) : ImpEqAdd p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, weightEq_add_eq_weightEq]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem impEq_add2 (t : VarT dep → ℕ) (s : Mon dep) : ImpEqAdd p s t (t + s) := by
  refine ⟨fun ω => by rw [sumOne_add_eq_sumOne, sumOne_eq_weightEq], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem weightEq_eq_weightEq_single {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : VarT dep} {s : Mon dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weightEqGt p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : weightEqGt p ω s = weightEqGt p ω (Finsupp.single β 1) := by
  have key : weightEqGt p ω s = ω β.1.1 * weightEqGt p 1 s := by
    rw [weightEqGt, weightEqGt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, weightEq_single_eq_mul]
  ring

namespace FinSystemZeroFpbarVarTDep
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : FinSystemZeroFpbarVarTDep p dep)

private def Eq10 (R : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop) (f : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem sum_mem_eq_one2 : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem eq_sum_mem_support_sum_mem_support (f : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.sum_mem_eq_one2, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem mul_mul_eq_mul (f g : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (t u : VarT dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.sum_mem_eq_one2, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem zero11 (R : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop) : Z.Eq10 R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem add8 {R : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop} {f g : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (hf : Z.Eq10 R f) (hg : Z.Eq10 R g) : Z.Eq10 R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases h8 : Z.G.π u * f * Z.G.π t = 0
  · rw [h8, zero_add] at h
    exact hg t u h
  · exact hf t u h8

private theorem sum_mem3 {R : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (h : ∀ k ∈ s, Z.Eq10 R (f k)) : Z.Eq10 R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.Eq10 R) (fun _ _ => Z.add8) (Z.zero11 R) h

private theorem smul6 {R : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop} {f : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (c : Fpbar p) (hf : Z.Eq10 R f) : Z.Eq10 R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem mul16 {R R' R'' : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop}
    {f g : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : Z.Eq10 R f) (hg : Z.Eq10 R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.Eq10 R'' (f * g) := fun t u h6 => by
  rw [Z.mul_mul_eq_mul] at h6
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h6
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem aux320 {R : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop}
    {f : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (s : VarT dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.Eq10 R f := fun t u h6 => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.neImpImp u _ hu, zero_mul] at h6
    exact (h6 rfl).elim

private theorem aux396 {R R' : (VarT dep → ℕ) → (VarT dep → ℕ) → Prop} {f : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (hf : Z.Eq10 R f) (h : ∀ t u, R t u → R' t u) : Z.Eq10 R' f :=
  fun t u h6 => h t u (hf t u h6)

section Sec48
variable [Fintype ι]

private theorem zero_one : Z.Eq10 (ImpEqAdd p 0) 1 :=
  Z.aux320 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using impEq_add2 (p := p) t 0

private theorem impEq_single_one (β : VarT dep) :
    Z.Eq10 (ImpEqAdd p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.add8 (Z.aux320 (Pi.single β 1) (Z.eq71 β) fun t => ?_)
    (Z.sum_mem3 _ _ fun s hs => Z.aux320 s (Z.mulEqAdd β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact impEq_add2 t _
  · have hl := Z.memSupport β s hs
    have h6 : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [weightEqGt, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 h6
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(impEq_add2 (p := p) t s).1, weightEq_eq_weightEq_single hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem impEq_single_pow (β : VarT dep) (k : ℕ) :
    Z.Eq10 (ImpEqAdd p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.zero_one
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.mul16 ih (Z.impEq_single_one β) fun _ _ _ hb ha => impEq_add hb ha

private theorem impEq_monomial_one (a : Mon dep) :
    Z.Eq10 (ImpEqAdd p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.zero_one
  | add a b ha hb =>
    rw [← mul_one (1 : Fpbar p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.mul16 ha hb fun _ _ _ hb' ha' => impEq_add hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.impEq_single_pow β k

end Sec48

private theorem isNilpotent [Finite ι] (ψ : Alg (Fpbar p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have h8 : Z.Eq10 (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.sum_mem3 _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.smul6 _ (Z.aux396 (Z.impEq_monomial_one a) fun t u h => by have := h.2; omega)
  have h9 : ∀ m : ℕ, Z.Eq10 (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.aux320 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.mul16 ih h8 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.eq_sum_mem_support_sum_mem_support (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra h6
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := h9 (top + 1) t u h6
  omega

end FinSystemZeroFpbarVarTDep

theorem factPrime8 : FactPrimeFintype2 := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.impEq_monomial_one a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.isNilpotent (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end Arithmetic2.Assembly
