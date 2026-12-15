module

public import Arithmetic.CoreLib.ProjLine.EqGenAdd
public import Arithmetic.CoreLib.ProjLine.GenEqGenOne

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSEqGenAdd
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem gen_eq_gen_one {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) :
    Pred36.hom φ hφ (Pred36.gen Λ f 𝔟 h) = Pred36.gen Λ f (𝔟.hom φ) ((𝔟.eq_and_bddAbove_iff φ hφ).2.1.2 h) :=
  Pred36.ext fun _ => (𝔟.eq443 φ hφ _).symm

section Sec132
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem smul_eq_smul9 (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.fn21 f (γ • s) = γ' • Λ.fn21 f s := by
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.fn21 f = OnePoint.map ψ := by rw [Struct34.fn21, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem gen_eq_gen_one3 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.fn21 f (γ • s) = γ' • Λ.fn21 f s) (𝔟 : SatIsSaturatedNamespace M)
    (h : 𝔟.BddAboveRangeEq) : Pred36.fn217 γ (Pred36.gen Λ f 𝔟 h) = Pred36.gen Λ f (𝔟.fn217 γ') ((𝔟.eq_and_bddAbove_iff2 γ').2.1.2 h) := Pred36.ext fun s => by
  change 𝔟.eq20 (pointOf (Λ.fn21 f (γ • s))) = (𝔟.fn217 γ').eq20 (pointOf (Λ.fn21 f s))
  obtain ⟨u, hu, e⟩ := ne_zero_and_zero γ' (Λ.fn21 f s)
  rw [𝔟.eq461, e, 𝔟.smul_eq_smul38 _ hu, hγ]
end Sec132

omit [Infinite K] in
theorem zero_pow_ne_zero (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace EqGenAdd
variable {j : ℕ} {s : OnePoint K} {c c' : OppositePair M} {F F' : Pred36 Λ M →o M.Sub Unit} (hF : EqGenAdd j s c F)
include hF

theorem pred5 (x : Pred36 Λ M) : RFiltration.Pred37 c.z c.z' (F x) := by
  refine c.opposite2.pred_bot_and_pred_top_and_supClosed.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, imp2⟩ := mem_absExists3 j x ε hε
  refine ⟨_, ?_, (hF.spread_le _ _).trans_lt imp2⟩
  have aux25 := 𝔟.pred89 (ptMatrix_det_ne_zero (Λ.fn21 (j + i) s)) (c.smul (Λ.q ^ i))
  rw [RFiltration.Pred37, smul_eq_ge_zero_smul, smul_eq_ge_zero, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, ← mul_add, mul_eq_zero] at aux25
  rw [hF.gen]
  exact aux25.resolve_left (by exact_mod_cast zero_pow_ne_zero i)

theorem trivObj (hz : c.z = 0) (x : Pred36 Λ M) : F x = x.1 s := by
  refine eq515 j F.mono (Pred36.ev s).mono hF.val (Pred36.eq66 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, ptMatrixTheoremOnePoint, 𝔟.eq518 (ptMatrix_det_ne_zero _) _ (by rw [smul_eq_ge_zero_smul, hz, MetricCone.smul_zero_eq_zero])]
  change _ = 𝔟.eq20 (pointOf (Λ.fn21 (j + i) s))
  rcases subZero_ptMatrix_eq_pointOf (Λ.fn21 (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.smul_eq_smul38 _ (neg_ne_zero.2 one_ne_zero)]

theorem aux42 : EqGenAdd (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact ptMatrix_eq_ptMatrix _ (by rw [smul_eq_smul_mul, pow_add, pow_one, mul_comm]) (by rw [smul_eq_smul_mul2, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.aux30 m) (hz' : c'.z' = c.z'.aux30 (-m)) : EqGenAdd j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.eq542 (ptMatrix_det_ne_zero _) _ (ptMatrix_det_ne_zero _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [smul_eq_ge_zero_smul, smul_eq_ge_zero_smul, hz, smul_aux_eq_smul_aux (zero_pow_ne_zero i), Int.cast_mul, Int.cast_natCast]
  · rw [smul_eq_ge_zero, smul_eq_ge_zero, hz', smul_aux_eq_smul_aux (zero_pow_ne_zero i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem eq301 (hF' : EqGenAdd j s c F') (x : Pred36 Λ M) : F x = F' x :=
  eq515 j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem fn217 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : EqGenAdd j t c F') (e : s = γ • t) (x : Pred36 Λ M) :
    F' (Pred36.fn217 γ x) = F x := by
  refine eq515 j (F := fun x => F' (Pred36.fn217 γ x)) (F'.mono.comp (Pred36.fn217 γ).monotone) F.mono
    (fun x => (hF'.val _).trans (Pred36.eq514 γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := smul_eq_smul9 (Λ := Λ) γ (j + i)
  rw [gen_eq_gen_one3 γ hγ, hF'.gen, hF.gen, e, ptMatrixTheoremOnePoint, ptMatrixTheoremOnePoint, eq531, hγ]

theorem hom {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) {d : OppositePair N} {G : Pred36 Λ N →o N.Sub Unit}
    (hG : EqGenAdd j s d G) (hz : d.z = FinSystem.fn101 φ hφ c.z) (hz' : d.z' = FinSystem.fn101 φ hφ c.z') (x : Pred36 Λ M) :
    G (Pred36.hom φ hφ x) = φ.app Unit (F x) := by
  refine eq515 j (L := N.Sub Unit) (F := fun x => G (Pred36.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (Pred36.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (Pred36.eq400 φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [gen_eq_gen_one, hG.gen, hF.gen]
  refine 𝔟.eq541 (ptMatrix_det_ne_zero _) _ φ hφ _ ?_ ?_
  · rw [smul_eq_ge_zero_smul, smul_eq_ge_zero_smul, hz, FinSystem.fn101, FinSystem.fn101, RFiltration.pushforward_smul_eq_smul]
  · rw [smul_eq_ge_zero, smul_eq_ge_zero, hz', FinSystem.fn101, FinSystem.fn101, RFiltration.pushforward_smul_eq_smul]

theorem spread2 (hF' : EqGenAdd j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, Pred54 A B (c.z.step a) ∧ Pred54 A B (c.z'.step a) ∧ Pred54 A B (c'.z.step a) ∧
      Pred54 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : Pred36 Λ M) :
    ModularVal.spread (F x) (F' x) ≤ 4 * FinSystem.dimOf B := by
  refine ModularVal.le134 (mem_absExists3 j) (f := fun x => ModularVal.spread (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y imp2 => ?_⟩) ?_ x
  · linarith [ModularVal.le_add18 (F x) (F y) (F' x), ModularVal.le_add18 (F y) (F' y) (F' x), hF.spread_le x y,
      hF'.spread_le y x, ModularVal.spread_eq_spread2 y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (zero_pow_ne_zero i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.spread_le_mul_dimOf (ptMatrix_det_ne_zero _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smul_eq_ge_zero_smul, smul_eq_ge_zero, RFiltration.smul_step_step hq]
    exacts [hs _, he _]

end EqGenAdd

end ProjLine.NSEqGenAdd
end CoreLib
