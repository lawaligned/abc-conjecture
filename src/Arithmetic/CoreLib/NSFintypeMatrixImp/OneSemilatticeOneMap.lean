module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel
public import Arithmetic.CoreLib.ModularVal.SpreadLeSpread

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib
namespace NSFintypeMatrixImp
open LatticeSystem LatticeSystem.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_powerOf_pow_ne (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.powerOf φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_ne9 hS, (T.fin _ (powerOf_mem φ (T.mem_unit ι))).2⟩)
    (T.rel_le_rel_add_rel _ _ _)

theorem le258 (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.fn87 S φ ≤ T.fn87 S' φ :=
  ENNReal.toReal_mono (rel_powerOf_pow_ne hS' φ) (T.rel_le_rel7 h _)

theorem le234 (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.fn262 S ≤ T.fn262 S' := le258 hS' h 1

theorem eq331 (hS : T.MemAndLe S) : T.eq2 S = S :=
  le_antisymm (le221 hS.1 hS le_rfl) (memAnd_and_le_and2 hS.1 hS.2.1).2.1

theorem map_le_pow (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_le_map2 t h).trans (pow_map_le_pow t T.o)

theorem le_rel_window_toReal (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.fn87 S φ ≤ (T.rel S (T.window φ S')).toReal + T.fn87 S' φ := by
  have h := T.rel_le_rel_add_rel S (T.window φ S') (T.powerOf φ (T.o.pow ι))
  rw [window, T.rel_eq_rel8] at h
  have fin : T.rel S (T.window φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (rel_powerOf_pow_ne hS φ) (T.rel_le_rel3 S le_sup_right)
  rw [fn87, fn87, ← ENNReal.toReal_add fin (rel_powerOf_pow_ne hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, rel_powerOf_pow_ne hS' φ⟩) h

theorem memAnd_and_tendsto_eq {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.MemAndLe (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.fn87 (A x) φ) l (𝓝 (T.fn87 S φ))) :
    T.MemAndLe S ∧ Tendsto (fun x => T.fn262 (A x)) l (𝓝 (T.fn262 S)) := by
  refine ⟨(eq_mul_of_memAnd_iff hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((eq_mul_of_memAnd_iff (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm

theorem memAnd_and_le_and_tendsto_eq_gt {A : ℕ → T.Sub ι} (hA : ∀ n, T.MemAndLe (A n)) (mono : Monotone A) :
    ∃ S, T.MemAndLe S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.fn262 (A n)) atTop (𝓝 (T.fn262 S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := memAnd_range_existsMem_range_and_tendsto_eq (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) mem54 fun _ => (hA _).2.1
  set S := T.existsMemAndBotDefSub (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have le' : ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho : S ≤ T.o.pow ι := lub _ mem54 (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (memAnd_and_tendsto_eq hA hS ho fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel S (T.window φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.fn87 S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => le258 hS (le' n) φ
  exact sub_le_iff_le_add'.2 (le_rel_window_toReal hS (hA n).1 φ)

theorem memAnd_and_le_and {A : ℕ → T.Sub ι} (hA : ∀ n, T.MemAndLe (A n)) (anti : Antitone A) :
    ∃ S, T.MemAndLe S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.fn262 (A n)) atTop (𝓝 (T.fn262 S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := memAnd_range_existsMem_range (A := fun t : ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.existsMemAndBot (Set.range fun t : ℝ => A ⌊t⌋₊)
  have le' : ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (memAnd_and_tendsto_eq hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel (A n) (T.window φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.fn87 S φ))
    (fun n => le258 (hA n).1 (le' n) φ) fun n => le_rel_window_toReal (hA n).1 hS φ

variable (T ι) in
def SubDivMemAnd : Type := {S : T.Sub ι // T.MemAndLe S}

def oneSemilatticeInfSubDiv (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : SubDivMemAnd T ι := ⟨T.eq2 S, (memAnd_and_le_and2 hS ho).1⟩

instance : SemilatticeInf (SubDivMemAnd T ι) := Subtype.semilatticeInf fun _ _ => MemAndLe.aux41

theorem le_oneSemilattice_one (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (oneSemilatticeInfSubDiv S hS ho).1 := (memAnd_and_le_and2 hS ho).2.1

instance : Lattice (SubDivMemAnd T ι) where
  sup X Y := oneSemilatticeInfSubDiv (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (le_oneSemilattice_one _ _)
  le_sup_right _ _ := le_sup_right.trans (le_oneSemilattice_one _ _)
  sup_le X Y Z h h' := le221 ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (SubDivMemAnd T ι))

theorem add_eq_add18 (X Y : SubDivMemAnd T ι) : T.fn262 (X ⊔ Y).1 + T.fn262 (X ⊓ Y).1 = T.fn262 X.1 + T.fn262 Y.1 := by
  have e := add_eq_add22 X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [eq331 X.2, eq331 Y.2, eq331 (X.2.aux41 Y.2)] at e

theorem strictMono_subDiv_eq_gt : StrictMono fun X : SubDivMemAnd T ι => T.fn262 X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.eq135 Y.2 h.le h'))

instance : ModularVal (SubDivMemAnd T ι) where
  val X := T.fn262 X.1
  modular := add_eq_add18
  strict := strictMono_subDiv_eq_gt
  up A h _ := (memAnd_and_le_and_tendsto_eq_gt (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (memAnd_and_le_and (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def oneSemilatticeOneMap (t : Matrix κ ι ℤ) (X : SubDivMemAnd T ι) : SubDivMemAnd T κ :=
  oneSemilatticeInfSubDiv (X.1.map t) (T.fintypeMatrixMemMapMem t _ X.2.1) (map_le_pow t X.2.2.1)

theorem monotone_oneSemilattice_eq (t : Matrix κ ι ℤ) : Monotone (oneSemilatticeOneMap (T := T) t) := fun X Y h =>
  le221 (T.fintypeMatrixMemMapMem t _ X.2.1) (oneSemilatticeOneMap t Y).2 ((map_le_map2 t h).trans (le_oneSemilattice_one _ _))

theorem eq_map_add_pullback2 (hS : T.MemAndLe S) (t : Matrix κ ι ℤ) :
    T.fn262 S = T.fn262 (T.eq2 (S.map t)) + T.fn262 (S ⊓ pullback t ⊥) := by
  have e := eq_map_add_pullback_bot t hS.1 hS.2.1
  rwa [eq331 hS, eq331 (hS.field52 t memAnd_bot_sub_bot_sub.1)] at e

theorem spread_oneSemilattice_le_spread (t : Matrix κ ι ℤ) (X Y : SubDivMemAnd T ι) : ModularVal.spread (oneSemilatticeOneMap t X) (oneSemilatticeOneMap t Y) ≤ ModularVal.spread X Y := by
  refine ModularVal.spread_le_spread2 (monotone_oneSemilattice_eq t) (fun X Y h => ?_) X Y
  have h' : T.fn262 (Y.1 ⊓ pullback t ⊥) ≤ T.fn262 (X.1 ⊓ pullback t ⊥) :=
    le234 (X.2.field52 t memAnd_bot_sub_bot_sub.1).1 (inf_le_inf_right _ h)
  change T.fn262 (T.eq2 (X.1.map t)) - T.fn262 (T.eq2 (Y.1.map t)) ≤ T.fn262 X.1 - T.fn262 Y.1
  linarith [eq_map_add_pullback2 X.2 t, eq_map_add_pullback2 Y.2 t]

end NSFintypeMatrixImp
end CoreLib
