module

public import Arithmetic.CoreLib.LatticeSystem.BotFintypeEqGtAbs

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R]

theorem Sub.pullback_fromRows_bot_sub_eq_pullback_bot {M : LatticeSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.pullback (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.pullback k ⊥ ⊓ Sub.pullback p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.one_eq_one3, Submodule.mem_inf, Sub.mem_pullback_one_iff_actOn_mem_one, Sub.bot_sub_one_eq, Submodule.mem_bot, actOn_fromRows_eq_elim,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem aux382 (M N : LatticeSystem.{u} R) : ∃ (P : LatticeSystem.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := app_iInf_eq (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := app_iInf_eq (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨iInfOneComap (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end LatticeSystem

namespace FinSystem
open LatticeSystem
variable {R : Type} [CommRing R] {M N : FinSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem dimOf_pullback_bot_map_sub_eq_dimOf (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    dimOf ((S ⊓ Sub.pullback k ⊥).map p : M.Sub ι) =
      dimOf (S.map (Matrix.fromRows p k) : M.Sub _) - dimOf (S.map k : M.Sub κ) := by
  have h₁ := dimOf_eq_dimOf_map k S
  have h₂ := dimOf_eq_dimOf_map (Matrix.fromRows p k) S
  have h₃ := dimOf_eq_dimOf_map p (S ⊓ Sub.pullback k ⊥)
  rw [Sub.pullback_fromRows_bot_sub_eq_pullback_bot, ← inf_assoc] at h₂
  linarith

theorem piProd_map_eq_iSup (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.piProd U).map t = (⨆ i, Sub.along (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (iSup_along_eq_gt_eq_piProd (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    dimOf (M := M) (⨆ i, Sub.along (fun k => t k i) (U (a i))) = dimOf (M := N) (⨆ i, Sub.along (fun k => t k i) (V (a i))))
include hU hV h

theorem dimOf_eq_app_eq {P : LatticeSystem.{u} R} (φ : P.Hom M.toLatticeSystem) (ψ : P.Hom N.toLatticeSystem) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : Struct70 (Set.range W) ι A) : dimOf (M := N) (ψ.app ι A) = dimOf (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.eq_eq6
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.app_top_eq_top, hU], by rw [e, ψ.app_top_eq_top, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.fintypeMatrix2, Hom.app_eq_app, Hom.fintypeMatrix3, Hom.appBotEqBot, Hom.app_piProd_eq_piProd_eq_gt_app, ha, ha', dimOf_pullback_bot_map_sub_eq_dimOf,
    piProd_map_eq_iSup]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem app_unit_eq_and (hgen : ∀ (ι : Type) [Fintype ι],
      ModularVal.absExistsZero (L := M.Sub ι) {A | Struct70 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toLatticeSystem.Hom N.toLatticeSystem, (∀ j, χ.app Unit (U j) = V j) ∧ FintypeSubDimOf χ := by
  obtain ⟨P, φ, ψ, pair⟩ := aux382 M.toLatticeSystem N.toLatticeSystem
  choose W hφ hψ using fun j => pair (U j) (V j)
  have fn129 := botFintype_eq_gt_abs (Set.range W)
  have word : ∀ ι [Fintype ι] A, Struct70 (Set.range W) ι (fn129.fn120.app ι A) := fun ι _ A =>
    fn129.range_app_eq.le ⟨A, rfl⟩
  have dense : Hom.FintypeSubGt (N := M.toLatticeSystemRelFintypeSubImp) (φ.comp fn129.fn120) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, x2⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.eq563 (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := fn129.range_app_eq.ge hA'
    refine ⟨A'', lt_trans ?_ x2⟩
    rw [rel_eq_ofReal_rel, rel_eq_ofReal_rel, ← ENNReal.ofReal_add (ModularVal.zero_le_rel ..) (ModularVal.zero_le_rel ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← ModularVal.spread_eq_rel_add, ModularVal.spread_eq_spread2]
    exact d
  have statement_eq : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp fn129.fn120).app ι A) ((ψ.comp fn129.fn120).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp fn129.fn120).app ι A) ((φ.comp fn129.fn120).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, rel_eq_ofReal_rel, rel_eq_ofReal_rel, ModularVal.rel, ModularVal.rel, ← Hom.app_eq_app,
      ← Hom.app_eq_app]
    simp only [eq_dimOf, Hom.comp_app_eq_app, dimOf_eq_app_eq hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.FintypeSubGt.extend2 (N := M.toLatticeSystemStrictFintypeSubRel) (P := N.toLatticeSystemStrictFintypeSubRel) dense (ψ.comp fn129.fn120) 1 statement_eq
  refine ⟨χ, fun j => ?_, fintypeSub6 fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := fn129.range_app_eq.ge (Struct70.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.comp_app_eq_app, Hom.comp_app_eq_app, hA, hφ, hψ] at this
end Tagged
end FinSystem

end CoreLib
