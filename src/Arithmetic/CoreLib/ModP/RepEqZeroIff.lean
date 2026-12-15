module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace CoreLib.ModP.GenImpFin

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_onePoint_eq_one_zero : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem rep_onePoint_eq_one (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def fn44 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem rep_eq_zero_iff {s t : OnePoint K} : fn44 (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [fn44, sub_eq_zero]

theorem smul_eq_mul5 (r : K) (x y : Fin 2 → K) : fn44 (r • x) y = r * fn44 x y := by
  simp only [fn44, Pi.smul_apply, smul_eq_mul]
  ring

theorem mul_eq_mul11 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    fn44 (M *ᵥ x) (M *ᵥ y) = M.det * fn44 x y := by
  simp only [fn44, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem ne_zero_and_mul (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem smul_eq4 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := ne_zero_and_mul γ c
  have hw : fn44 (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, smul_eq_mul5]
    simp [fn44, mul_comm]
  rw [smul_eq_mul5] at hw
  exact rep_eq_zero_iff.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem smul_onePoint_eq_and {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : fn44 (rep s) (rep t) ≠ 0 := fun h => h₁ (rep_eq_zero_iff.1 h)
  have ha : fn44 (rep u) (rep t) ≠ 0 := fun h => h₃ (rep_eq_zero_iff.1 h).symm
  have hb : fn44 (rep s) (rep u) ≠ 0 := fun h => h₂ (rep_eq_zero_iff.1 h)
  set a := fn44 (rep u) (rep t) with ha'
  set b := fn44 (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have h6 : M.det ≠ 0 := by
    have : M.det = a * b * fn44 (rep s) (rep t) := by
      simp only [M, det_fin_two_of, fn44]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M h6, smul_eq4 (r := a) ?_,
    smul_eq4 (r := b) ?_, smul_eq4 (r := fn44 (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', fn44] <;> ring

theorem smul_eq_and_smul {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := smul_onePoint_eq_and h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := smul_onePoint_eq_and h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end CoreLib.ModP.GenImpFin
