module

public import Arithmetic.CoreLib.ProjLine.LinFactorEqLeZero

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)

private theorem app_boxProd_eq_boxProd_eq_gt_app {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (boxProd A) = boxProd (M := N) fun j => φ.app Unit (A j) := by
  rw [boxProd, boxProd, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.app_inf_eq_inf _ _).trans (congrArg _ (funext fun _ => φ.fintypeMatrix3 _ _))

private theorem app_iSup_eq_iSup_app {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_sup_eq_sup _ _

theorem eq541 (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) (c : OppositePair M)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (c' : OppositePair N)
    (hz : c'.z = FinSystem.fn101 φ hφ c.z) (hz' : c'.z' = FinSystem.fn101 φ hφ c.z') :
    (𝔟.hom φ).fn275 g c' = φ.app Unit (𝔟.fn275 g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have step_sub_eq_abs : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : IntegralIn c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.app_top_eq_top], by rw [step, c.int.2.2, φ.appBotEqBot]⟩
  rw [← eq429 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.opposite2, int⟩) rfl rfl, SatIsSaturatedNamespace.fn275, SatIsSaturatedNamespace.fn275, app_iSup_eq_iSup_app]
  simp only [SatIsSaturatedNamespace.fn237, step, step_sub_eq_abs, φ.app_eq_app, φ.appEqApp2, φ.fintypeMatrix2, app_boxProd_eq_boxProd_eq_gt_app, 𝔟.eq_app_fin φ hφ]
end Hom

private theorem eqGt_ge_zero_smul {z : M.F} {R : ℕ} (hz : IntegralIn z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : eqGt4 ((q : ℝ≥0) • z) k ≤ eqGt4 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [eqGt4, RFiltration.smul_step_step (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine antitone_eqGt z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem actOn_zero_eq {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : actOn M.W (zero4 K q r e) x j = x k := by
  rw [actOn_eq_sum_smul, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), zero4, ite_eq_left h, one_smul]
  rw [zero4, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem eq_gt_mem_mul (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (fn2.pull q (𝔟.fn125 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.fn125 g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.map_trunc_eq hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.fn125 g _).pullback (zero4 K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [actOn_trunc_eq le]
  exact funext fun i => actOn_zero_eq x _ _ (hf i)

theorem pull_ptMatrix_eq_ptMatrix_one (𝔟 : SatIsSaturatedNamespace M) (c : OppositePair M) (Λ : Struct34 K) (s : OnePoint K) :
    (𝔟.pull Λ).fn275 (ptMatrix s) (c.smul Λ.q) = 𝔟.fn275 (ptMatrix (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (ptMatrix s).det ≠ 0 := fun s => by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  refine FinSystem.eq282 ?_ (by rw [dimOf_eq4 (hg _), dimOf_eq4 (hg _), (𝔟.pull_eq3 Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [eq_iSup_fin_mul, eq_iSup_fin_mul]
  refine iSup_le fun j' => le229 fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have h6 : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, h6⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := mem_oneComap_iff_exists_mem.1 hw.1
    rw [𝔟.pull_eq_pull2] at hx
    refine oneComap_le_oneComap (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.fn237 (ptMatrix (Λ.up 1 s)) c.z c.R j ⊓ eqGt4 c.z' (-(c.R - j))) ⟨j, h6⟩) (mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨mem_oneComap_iff_exists_mem.2
        ⟨_, eq_gt_mem_mul (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine oneComap_le_oneComap (eqGt_ge_zero_smul c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine oneComap_le_oneComap (eqGt_ge_zero_smul c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine oneComap_le_oneComap (eqGt_ge_zero_smul c.integralIn2 Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [eq_zero90 (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (oneComap_le_oneComap (eqGt_ge_zero_smul c.int Λ.q_pos (by linarith)) (oneComap_le_oneComap (le135 _ _ _ j') hw.1))
      (oneComap_le_oneComap (eqGt_ge_zero_smul c.integralIn2 Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end ProjLine.NSDimOfEq
end CoreLib
