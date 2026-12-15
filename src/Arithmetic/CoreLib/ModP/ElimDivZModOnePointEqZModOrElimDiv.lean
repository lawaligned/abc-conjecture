module

public import Arithmetic.CoreLib.ModP.IsCoprimeAndZeroLe
public import Arithmetic.CoreLib.ModP.SumMemRangeAddOne

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSContinuousGeZero

section Sec49
variable {k : Type} [Field k] [DecidableEq k]

theorem smul_elimDiv_smul_eq (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < defOnePointEq (fun _ => a) N f g) (s : OnePoint k) : γ • elimDivCoeff f g (γ • s) = elimDivCoeff f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := isCoprime_sumMem_maxNat_sumMem γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := isCoprime_one_zero_mul_add_one_mul γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := sumMemRangeAddOne γ (maxNatDegreeDef f g) f
  set g₁ := sumMemRangeAddOne γ (maxNatDegreeDef f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : defOnePointEq (fun _ => a) N f₂ g₂ = mul5 (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [defOnePointEq, mul5, id]
    congr 1
    exact Finset.sum_congr rfl fun v fn94 => by rw [hγ v fn94]
  have e₄ : mul5 (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = defOnePointEq (fun _ => a) N f g := by
    simp only [defOnePointEq, mul5, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : defOnePointEq (fun _ => a) N f₂ g₂ = defOnePointEq (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have h6 := elimDiv_eq_elimDiv3 h₂ h (mul_eq_mul12 (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, h6]

def fn5 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem smul_onePoint_eq (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    fn5 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [fn5, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem eq_or_eq2 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : fn5 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [fn5] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [fn5, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem smul_zero_onePoint_eq (h2 : (2 : k) ≠ 0) : fn5 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  smul_onePoint_eq h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem smul_onePoint_eq_zero (h2 : (2 : k) ≠ 0) : fn5 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  smul_onePoint_eq h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem smul_onePoint_eq3 (h2 : (2 : k) ≠ 0) : fn5 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  smul_onePoint_eq h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem smul_onePoint_eq2 (h2 : (2 : k) ≠ 0) : fn5 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  smul_onePoint_eq h2 (fun e => h2 (by linear_combination e)) (by ring)
end Sec49

variable {p : ℕ} [Fact p.Prime]

theorem mem_zeroFinset_iff_eq {v : OnePoint (ZMod p)} :
    v ∈ zeroFinsetZMod p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [zeroFinsetZMod, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem zMod_ne_zero (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem elimDiv_zMod_onePoint_eq_zMod_or_elimDiv (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < defOnePointEq (fun _ => a) (zeroFinsetZMod p) f g) :
    elimDivCoeff f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      elimDivCoeff f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := zMod_ne_zero hp
  have hN : ∀ v ∈ zeroFinsetZMod p, fn5 h2 • v ∈ zeroFinsetZMod p ∧ fn5 h2 • fn5 h2 • v = v := by
    intro v fn94
    rcases mem_zeroFinset_iff_eq.1 fn94 with rfl | rfl | rfl <;> simp [mem_zeroFinset_iff_eq, smul_zero_onePoint_eq, smul_onePoint_eq3, smul_onePoint_eq_zero]
  have := smul_elimDiv_smul_eq (fn5 h2) (fun v fn94 => (hN v fn94).1) (fun v fn94 => (hN v fn94).2) ha h hpos (6 : ZMod p)
  rw [smul_onePoint_eq2] at this
  exact eq_or_eq2 h2 this

end CoreLib.ModP.NSContinuousGeZero
