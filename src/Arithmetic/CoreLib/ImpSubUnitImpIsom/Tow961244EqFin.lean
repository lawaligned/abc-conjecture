module

public import Arithmetic.CoreLib.AbsGenUnit.FintypeAbsGenRel
public import Arithmetic.CoreLib.SubUnitFintype.ShiftSubOne

@[expose] public section

open Filter Topology
open scoped ENNReal CoreLib.NSAbsZeroEq2
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub AbsGenUnit

structure ImpSubUnitImpIsom {R : Type} [CommRing R] (M : LatticeSystemStrictFintypeSubRel.{u} R) (A : Type) where
  U : A → M.toLatticeSystem.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, FintypeAbsGenRel U (U ∘ σ s)
  addEq : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  zeroEq : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  zeroLeImp : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace ImpSubUnitImpIsom
variable {R : Type} [CommRing R] {M : LatticeSystemStrictFintypeSubRel.{u} R} {A : Type} (X : ImpSubUnitImpIsom M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toLatticeSystem.Sub ι) where
  carrier := absExistsZero X.U ι
  supClosed' _ h _ h' := mem46 h h'
  infClosed' _ h _ h' := mem41 h h'

def fn281 (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).mem57 S.2).choose, mem_absExists4 ((X.isom s).mem57 S.2).choose_spec⟩

theorem one_mem_comp (s : ℝ) (S : X.L ι) : (S.1, (X.fn281 s S).1) ∈ fn106 X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).mem57 S.2).choose_spec

theorem one_eq12 {s : ℝ} {S : X.L ι} {S' : M.toLatticeSystem.Sub ι} (h : (S.1, S') ∈ fn106 X.U (X.U ∘ X.σ s) ι) :
    (X.fn281 s S).1 = S' := (X.isom s).eq301 (X.one_mem_comp s S) h

theorem eq_add14 (s t : ℝ) (S : X.L ι) : X.fn281 (s + t) S = X.fn281 s (X.fn281 t S) := by
  refine Subtype.ext (X.one_eq12 ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.addEq s t)]
  exact (X.isom s).mem_comp (X.one_mem_comp t S) (X.one_mem_comp s _)

theorem zero_eq16 (S : X.L ι) : X.fn281 0 S = S := by
  refine Subtype.ext (X.one_eq12 ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.zeroEq]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.fn281 s
  invFun := X.fn281 (-s)
  left_inv S := by rw [← eq_add14, neg_add_cancel, zero_eq16]
  right_inv S := by rw [← eq_add14, add_neg_cancel, zero_eq16]
  map_rel_iff' := (X.isom s).le_iff_le3 (X.one_mem_comp s _) (X.one_mem_comp s _)

theorem pow_powMem_one_eq (s : ℝ) (a : A) :
    (X.fn281 s ⟨(X.U a).pow ι, pow_mem4 a⟩).1 = (X.U (X.σ s a)).pow ι := X.one_eq12 (pow_mem4 a)

theorem rel_pow_ne_and {S : M.toLatticeSystem.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := edist_eval_lt hS zero_lt_one
  have h6 : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.eval_eq_gt_eq_pow]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top h6 (NSAbsZeroEq2.rel_le_edist2 _ _),
      e.rel_eval_ne fun a => (X.fin a).1⟩) (M.rel_le_rel_add_rel _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.rel_eval_ne fun a => (X.fin a).2,
      ne_top_of_le_ne_top h6 (NSAbsZeroEq2.rel_le_edist _ _)⟩) (M.rel_le_rel_add_rel _ _ _)

theorem rel_pow_eq_ofReal {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.rel_pow_eq_card, X.zeroLeImp s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def tow961244EqFin : SubUnitFintype.{u} R where
  toLatticeSystemStrictFintypeSubRel := M
  o := X.U X.o
  L := X.L
  mem_unit _ _ := pow_mem4 X.o
  fin _ h := X.rel_pow_ne_and h
  field135 t _ h _ h' := pullback_mem2 t h h'
  field73 t _ h _ h' := map_mem3 t h h'
  map_mem' _ s x2 :=
    ⟨fun _ h => map_mem4 (existsEq_iff_exists_matrix_mul_eq_one.2 ⟨s, x2⟩) h, fun _ h => pullback_mem x2 h⟩
  field127 _ h _ h' := oplus_mem2 h h'
  closed _ _ h hlim := isClosed_absExists.mem_of_tendsto (NSAbsZeroEq2.tendsto_iff_tendsto_eq_gt_rel_add.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.eq_add14 s t
  fintypeRelShift s _ _ S T := (X.isom s).rel_eq_rel12 (X.one_mem_comp s S) (X.one_mem_comp s T)
  fintypeZeroLe s _ _ hs :=
    ⟨le186 (X.chain s hs) (X.one_mem_comp s ⟨_, pow_mem4 X.o⟩),
      (congrArg (M.rel · _) (X.pow_powMem_one_eq s X.o)).trans (X.rel_pow_eq_ofReal hs)⟩
  fintypeMatrix4 s _ _ _ _ t S B := X.one_eq12 (map_mem3 t (X.one_mem_comp s S) (X.one_mem_comp s B))
  fintypeMatrix s _ _ _ _ t S B := X.one_eq12 (pullback_mem2 t (X.one_mem_comp s S) (X.one_mem_comp s B))
  fintypeDecidableEqMatrix r _ _ _ _ _ _ s x2 S :=
    ⟨X.one_eq12 (map_mem4 (existsEq_iff_exists_matrix_mul_eq_one.2 ⟨s, x2⟩) (X.one_mem_comp r S)),
      X.one_eq12 (pullback_mem x2 (X.one_mem_comp r S))⟩
  fintype2 r _ _ _ _ S B := X.one_eq12 (oplus_mem2 (X.one_mem_comp r S) (X.one_mem_comp r B))

theorem shiftSub_eq_pow (φ : ℝ) (ι : Type) [Fintype ι] : X.tow961244EqFin.shiftSubOne φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.pow_powMem_one_eq (-φ) X.o

theorem gen : X.tow961244EqFin.GeneralPosition X.U :=
  ⟨fun a => eval_mem2 (.gen a), fun _ _ _ hS _ hε => edist_eval_lt hS hε⟩

theorem shift_unit_one_eq (s : ℝ) (a : A) (h : X.U a ∈ X.tow961244EqFin.L Unit) :
    (X.tow961244EqFin.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.one_eq12 (eval_mem2 (.gen a))

theorem tendsto_eq_gt_rel_pow_add_rel {α : Type} {l : Filter α} {V V' : α → M.toLatticeSystem.Sub Unit}
    (h : ∀ a, M.Eq7 l (fun _ => X.U a) V) (h' : ∀ a, M.Eq7 l V' fun _ => X.U a) {S : M.toLatticeSystem.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := edist_eval_lt hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [eval_eq_gt_eq_pow, add_zero] using Tendsto.add (e.eq_gt_eval_eq (V := fun x _ => V x) h)
      (e.eq_gt_eval_eq (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.rel_le_rel_add_rel _ _ _) (M.rel_le_rel_add_rel _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [NSAbsZeroEq2.edist_eq_rel_add_rel]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem struct2 (h : ∀ a, M.Eq7 atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.Eq7 atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.tow961244EqFin.Struct8 where
  chain s hs _ _ S := le186 (X.chain s hs) (X.one_mem_comp s S)
  tails S hS := by
    simp only [shiftSub_eq_pow, neg_neg]
    exact X.tendsto_eq_gt_rel_pow_add_rel h h' hS
end ImpSubUnitImpIsom

end CoreLib
