module

public import Arithmetic.CoreLib.NSStruct.CellEqAndExists

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace CoreLib.NSStruct8
variable {L : Type*} [ValLattice L] {K : Sublattice L}

structure Struct3 (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem eq_iff_eq_add {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := ModularVal.modular (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, ValLattice.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (ModularVal.eq179 (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace Struct3
variable {e e' f f' : L}

theorem symm (h : Struct3 K e e') : Struct3 K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : Struct3 K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le152 (h : Struct3 K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem eq351 (h : Struct3 K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ModularVal.eq179 (h.le152 hf c.disjoint.symm) ?_
  have h₁ := ModularVal.modular e f
  have h₂ := ModularVal.modular e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem aux139 (h : Struct3 K e e') (g : Struct3 K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le152 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem eq81 (h : Struct3 K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem aux41 (h : Struct3 K e e') (g : Struct3 K f f') : Struct3 K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.eq81 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem aux20 (h : Struct3 K e e') (g : Struct3 K f f') : Struct3 K (e ⊔ f) (e' ⊓ f') := (h.symm.aux41 g.symm).symm

theorem struct_iSup_iInf (closed : ModularVal.absExistsZero (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, Struct3 K (e n) (e' n))
    (mono : Monotone e) : Struct3 K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).aux139 (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, ValLattice.iSup_eq_iSup3 mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [ValLattice.iInf_eq_iInf5 anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (eq_iff_eq_add compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((ValLattice.tendsto_eq_gt_atTop_iSup mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [ModularVal.spread_eq_spread2, ModularVal.spread_eq_sub (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((ValLattice.tendsto_eq_gt_atTop_iInf anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [ModularVal.spread_eq_sub (iInf_le e' n)]; linarith⟩
  · have up := ValLattice.tendsto_eq_gt_atTop_iSup (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := ValLattice.tendsto_eq_gt_atTop_iInf (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [ValLattice.iSup_eq_iSup3 mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (eq_iff_eq_add (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end Struct3

def carrierEqAbsExistsStruct (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', Struct3 K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.aux20 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.aux41 g⟩

theorem iInf_mem_carrierEq (closed : ModularVal.absExistsZero (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ carrierEqAbsExistsStruct K)
    (anti : Antitone e) : ⨅ n, e n ∈ carrierEqAbsExistsStruct K := by
  choose e' he using h
  exact ⟨_, (Struct3.struct_iSup_iInf closed (fun n => (he n).symm) fun m n l => (he n).aux139 (he m) (anti l)).symm⟩

theorem mem_carrierEq_exists_measurableSet.{u} {L : Type u} [ValLattice L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : ModularVal.absExistsZero (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasureFinIsFiniteMeasure Ω L),
      (∀ e ∈ carrierEqAbsExistsStruct K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.Pred37 S := by
  let _ : BoundedOrder (carrierEqAbsExistsStruct K) := Subtype.boundedOrder ⟨_, (Struct3.top hb ht).symm⟩ ⟨_, Struct3.top hb ht⟩
  let _ : DistribLattice (carrierEqAbsExistsStruct K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.eq81 hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (carrierEqAbsExistsStruct K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (carrierEqAbsExistsStruct K)
  let ι : BoundedLatticeHom (carrierEqAbsExistsStruct K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := cell_eq_and_exists (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, Struct3.struct_iSup_iInf closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurableSet4 (⟨e, he⟩ : carrierEqAbsExistsStruct K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.isCompl_cell hE
  rw [h₁, h₂] at compl ⊢
  exact he.eq351 hf.mem compl ▸ he.cut S hS

end CoreLib.NSStruct8
