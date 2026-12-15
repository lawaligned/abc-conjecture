module

public import Arithmetic.CoreLib.Closed.AppOneTheoremOne
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports
import Arithmetic.CoreLib.NSFintypeMatrixImp.OneSemilatticeEvalPure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
open LatticeSystem.Sub Closed2 NSFintypeMatrixImp
universe u

structure InclOfFintypeSub (M : FinSystem.{0} ℚ) (T : Closed2) where
  inclOf : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.MemAndLe (inclOf S) ∧ T.fn262 (inclOf S) = FinSystem.dimOf S
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    inclOf (S.oplus S' : M.Sub (ι ⊕ κ)) = (inclOf S).oplus (inclOf S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    inclOf (S ⊓ S'.pullback (castMat ℚ t)) = inclOf S ⊓ (inclOf S').pullback t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (inclOf S).map t ≤ inclOf (S.map (castMat ℚ t))

theorem inclOf_eq2 (M : FinSystem.{0} ℚ) (hm : M.totalOf = 1) (T : Closed2) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.exists2 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.MemAndLe (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.fn262 (T.eq2 (LatticeSystem.Sub.fn46 v fun i => V (a i))) = FinSystem.dimOf (iSupAlongEq v fun i => U (a i))) :
    ∃ b : InclOfFintypeSub M T, ∀ a, b.inclOf (U a) = V a := by
  obtain ⟨f, atom, h6, h8, map_f⟩ := eq425 gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (h8 ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (castMat ℚ t))).1 := fun t S => by
    rw [map_f]
    exact le_oneSemilattice_one (T.fintypeMatrixMemMapMem t _ (f _ S).2.1) (map_le_pow t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.pullback (castMat ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.pullback t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.eq135 (hS.field52 t hB) (le_inf (mono ι inf_le_left)
      (map_le_iff_le_pullback.1 ((map_le t _).trans (mono κ (map_le_iff_le_pullback.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := eq_map_add_pullback2 (hS.field52 t hB) t
    have h₂ := eq_map_add_pullback2 hS t
    have h₃ := FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) (S ⊓ B.pullback (castMat ℚ t))
    have h₄ := FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) S
    have h₅ : T.fn262 (T.eq2 ((f ι S).1.map t)) = FinSystem.dimOf (S.map (castMat ℚ t) : M.Sub κ) := by
      rw [← h6, map_f]; rfl
    have h₆ : T.fn262 (T.eq2 ((f ι S).1.map t) ⊓ (f κ B).1) = FinSystem.dimOf (S.map (castMat ℚ t) ⊓ B : M.Sub κ) := by
      rw [← h6, h8, map_f]; rfl
    rw [pullback_map_eq_map, inf_assoc, ← LatticeSystem.Sub.pullback_eq_pullback, inf_bot_eq] at h₁ h₃
    rw [eq431 (T.fintypeMatrixMemMapMem t _ hS.1) (map_le_pow t hS.2.1) hB.1 hB.2.1, eq331 hB] at h₁
    rw [h6] at h₂ ⊢
    linarith
  have h9 : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.eq135 memAnd_pow_pow.1 (f ι ⊤).2.2.1 (by rw [memAnd_pow_pow.2, h6, FinSystem.dimOf_top_sub_eq, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, h6 _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.oplus B)).1 = (f ι S).1.oplus (f κ B).1
  rw [oplus_eq_pullback_selMat, ← top_inf_eq (S.pullback _), ← castMat_selMat_eq_selMat (R := ℚ), ← castMat_selMat_eq_selMat (R := ℚ), comap_f, comap_f, h9,
    inf_assoc, ← oplus_eq_pullback_selMat, pow_eq_pow_oplus_pow, inf_eq_right.2 (oplus_le_oplus (f ι S).2.2.1 (f κ B).2.2.1)]

namespace InclOfFintypeSub
variable {M : FinSystem.{0} ℚ} {T : Closed2} (b : InclOfFintypeSub M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem inclOf_top_eq (hm : M.totalOf = 1) : b.inclOf (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.eq135 memAnd_pow_pow.1 (b.pure ⊤).1.2.1 (by rw [memAnd_pow_pow.2, (b.pure ⊤).2, FinSystem.dimOf_top_sub_eq, hm, mul_one])
theorem inclOf_bot_eq_bot : b.inclOf (⊥ : M.Sub ι) = ⊥ :=
  (memAnd_bot_sub_bot_sub.1.eq135 (b.pure ⊥).1 bot_le (by rw [memAnd_bot_sub_bot_sub.2, (b.pure ⊥).2, FinSystem.dimOf_bot_sub_eq])).symm
theorem inclOf_eq_inclOf3 (S S' : M.Sub ι) : b.inclOf (S ⊓ S') = b.inclOf S ⊓ b.inclOf S' := by
  classical
  simpa only [castMat_one_matrix_eq_one, pullback_one_matrix_eq] using b.comap 1 S S'
private theorem field76 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.inclOf (S.map (castMat ℚ t)) = T.eq2 ((b.inclOf S).map t) := by
  have hS := (b.pure S).1
  refine ((memAnd_and_le_and2 (T.fintypeMatrixMemMapMem t _ hS.1) (map_le_pow t hS.2.1)).1.eq135 (b.pure _).1
    (le221 (T.fintypeMatrixMemMapMem t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := eq_map_add_pullback2 hS t
  rw [← b.inclOf_bot_eq_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) S]
theorem inclOf_eq_inclOf2 (S S' : M.Sub ι) : b.inclOf (S ⊔ S') = T.eq2 (b.inclOf S ⊔ b.inclOf S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((memAnd_and_le_and2 mem (sup_le hS.2.1 hS'.2.1)).1.eq135 (b.pure _).1
    (le221 mem (b.pure _).1 (b.inclOf.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := add_eq_add22 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [eq331 hS, eq331 hS', eq331 (hS.aux41 hS'), ← b.inclOf_eq_inclOf3, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf S S']
theorem rel_window_le_ofReal_mul (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.inclOf S) (T.window φ (b.inclOf S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.rel_window_le_ofReal_mul (b.pure S').1 hφ).trans_eq ?_
  rw [← b.inclOf_eq_inclOf3, (b.pure _).2, (b.pure _).2, ← FinSystem.rel_toReal_eq_dimOf inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (FinSystem.rel_ne6 _ _), M.fintypeSubRelEqRel]

section SysAction
variable {Γ : Type} [Group Γ] (a : LatticeSystem.SysAction Γ M.toLatticeSystem) (a' : T.SysAction Γ) (g : Γ)

private theorem app_inclOf_eq_inclOf (hm : M.totalOf = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.inclOf U) = b.inclOf ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : LatticeSystem.Struct70 𝒰 ι S) :
    a'.app g (b.inclOf S) = b.inclOf ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [LatticeSystem.Hom.appBotEqBot, b.inclOf_bot_eq_bot, a'.bot_bot]
  | inf _ _ e e' => rw [LatticeSystem.Hom.app_eq_app, b.inclOf_eq_inclOf3, b.inclOf_eq_inclOf3, a'.aux41 g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [LatticeSystem.Hom.appEqApp2, b.inclOf_eq_inclOf2, b.inclOf_eq_inclOf2,
      a'.eq2 g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := isUnit_and_eq_smul_castMat t
    rw [map_smul_eq_map2 hc, LatticeSystem.Hom.fintypeMatrix2, b.field76, b.field76,
      a'.eq2 g (T.fintypeMatrixMemMapMem t _ hA.1) (map_le_pow t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := isUnit_and_eq_smul_castMat t
    rw [pullback_smul_eq_pullback hc, LatticeSystem.Hom.fintypeMatrix3, ← top_inf_eq (B.pullback _),
      ← top_inf_eq (((a.hom g).app _ B).pullback _), b.comap, b.comap, b.inclOf_top_eq hm,
      a'.field52 g t _ mem54 _ (b.pure B).1.1, a'.o, e]
end SysAction

theorem app_inclOf_eq_inclOf_app (hm : M.totalOf = 1) {Γ : Type} [Group Γ] (a : LatticeSystem.SysAction Γ M.toLatticeSystem)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := M) ((a.hom g).app ι S) = FinSystem.dimOf S) (a' : T.SysAction Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.exists2 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.inclOf U) = b.inclOf ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.inclOf S) = b.inclOf ((a.hom g).app ι S) := by
  let f : M.Sub ι → SubDivMemAnd T ι := fun S => ⟨a'.app g (b.inclOf S), (a'.memAnd3 g (b.pure S).1).1⟩
  let f' : M.Sub ι → SubDivMemAnd T ι := fun S => ⟨b.inclOf ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.le_iff_le3 g (b.pure A).1.1 (b.pure B).1.1).2 (b.inclOf.mono le)
  have hf' : Monotone f' := fun A B le => b.inclOf.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (ModularVal.eq194 (s := {B | LatticeSystem.Struct70 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (ModularVal.spread_le_spread5 hf fun A => (a'.memAnd3 g (b.pure A).1).2.trans (b.pure A).2)
    (ModularVal.spread_le_spread5 hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.app_inclOf_eq_inclOf a a' g hm (h g) hB)) S)
end InclOfFintypeSub

end CoreLib
