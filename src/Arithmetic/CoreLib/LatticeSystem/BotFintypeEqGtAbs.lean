module

public import Arithmetic.CoreLib.FinSystem.EqDimOf

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M N : LatticeSystem.{u} R} {ι : Type} [hι : Fintype ι]

structure BotFintypeBot (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.pullback t ∈ C ι

theorem botFintype_eq_gt_abs (𝒰 : Set (M.Sub Unit)) : BotFintypeBot fun ι _ => {A | Struct70 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace BotFintypeBot
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem exists_one_mem_fintype (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : BotFintypeBot C)
include h

theorem botMem : Bot_memFintypeBot R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (exists_one_mem_fintype ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (exists_one_mem_fintype (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (exists_one_mem_fintype (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (exists_one_mem_fintype (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  fintypeMatrixMemImpComap := fun t A ⟨a, ha⟩ => (exists_one_mem_fintype (Sub.pullback t ⟨A, a⟩)).2 (h.comap t ha)

def eqGtEq6 : LatticeSystem.{u} R :=
  LatticeSystem.ofData M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.botMem

def fn120 : h.eqGtEq6.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  fintypeMatrix2 _ _ := rfl
  fintypeMatrix3 _ _ := rfl

theorem range_app_eq : Set.range (h.fn120.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (exists_one_mem_fintype A).2 hA⟩, rfl⟩⟩

theorem mem11 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : Struct70 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.eqGtEq6 where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (exists_one_mem_fintype _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appEqApp2 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_eq_app A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top_eq_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appBotEqBot (ι := ι)) :) }
  fintypeMatrix2 t A := Subtype.ext (congrArg Subtype.val (φ.fintypeMatrix2 t A) :)
  fintypeMatrix3 t A := Subtype.ext (congrArg Subtype.val (φ.fintypeMatrix3 t A) :)
end BotFintypeBot

theorem Hom.botFintype_eq_gt_abs_exists_struct_and (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    BotFintypeBot fun ι _ => {B | ∃ A, Struct70 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.appBotEqBot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.app_eq_app A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.appEqApp2 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.fintypeMatrix2 t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.fintypeMatrix3 t A⟩

theorem Hom.eq563 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : Struct70 𝒰 ι B) :
    ∃ A, Struct70 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.botFintype_eq_gt_abs_exists_struct_and 𝒱).mem11 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end LatticeSystem

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem botFintype_eq_gt_absExists (h : LatticeSystem.BotFintypeBot C) : LatticeSystem.BotFintypeBot fun ι _ => ModularVal.absExistsZero (L := M.Sub ι) (C ι) where
  bot ι _ := ModularVal.subset_absExists _ (h.bot ι)
  inf a b := ModularVal.infClosed_absExists (fun _ a _ b => h.inf a b) a b
  sup a b := ModularVal.supClosed_absExists (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (spread_map_sub_map t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.pullback t, h.comap t hB, (spread_pullback_sub_pullback t A B).trans_lt d⟩

theorem fintypeSub_eqGt_eq_gt (h : LatticeSystem.BotFintypeBot C) :
    FintypeSubLe h.eqGtEq6 fun A B => M.rel (h.fn120.app _ A) (h.fn120.app _ B) where
  rel2 l := M.rel2 (h.fn120.mono l)
  fintypeSubRelEqRel A B := by rw [h.fn120.app_eq_app, M.fintypeSubRelEqRel]
  rel_add l l' := M.rel_add (h.fn120.mono l) (h.fn120.mono l')
  rel_map t A B := by rw [h.fn120.appEqApp2, h.fn120.fintypeMatrix2, h.fn120.fintypeMatrix3, M.rel_map]

theorem mem_absExists2 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ModularVal.absExistsZero s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [rel_eq_ofReal_rel, rel_eq_ofReal_rel, ← ENNReal.ofReal_add (ModularVal.zero_le_rel ..) (ModularVal.zero_le_rel ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [ModularVal.spread_eq_spread2, ModularVal.spread_eq_rel_add]

theorem strictFintype_ofData_eqGt_eq (h : LatticeSystem.BotFintypeBot C) (hc : ∀ ι [Fintype ι], ModularVal.absExistsZero (L := M.Sub ι) (C ι) ⊆ C ι) : StrictFintypeSub
    (LatticeSystemRelFintypeSubImp.ofData h.eqGtEq6 (fun A B => M.rel (h.fn120.app _ A) (h.fn120.app _ B)) (fintypeSub_eqGt_eq_gt h)) where
  strict e := M.strict e
  complete := LatticeSystemRelFintypeSubImp.completeVarieties2 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.aux363 (fun n => h.fn120.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range_app_eq.ge (hc ι (mem_absExists2 (fun n => h.range_app_eq.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end FinSystem

end CoreLib
