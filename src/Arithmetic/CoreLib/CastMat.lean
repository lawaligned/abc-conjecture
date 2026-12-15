module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.NSEq.IInfEqIInf
import Arithmetic.CoreLib.LatticeSystem.MapLeIffLe
import Arithmetic.CoreLib.NSFintypeImpMatrix.EvalEqEvalPullback

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

abbrev castMat (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def ExistsEq {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem existsEq_iff_exists_matrix {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    ExistsEq v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem existsEq_iff_surjective_actOn {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : ExistsEq v ↔ Function.Surjective (actOn R v) := by
  classical
  exact existsEq_iff_exists_matrix.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem ExistsEq.fn86 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : ExistsEq t) : ExistsEq (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem ExistsEq.aux33 {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : ExistsEq (Matrix.fromRows k p)) : ExistsEq k :=
  existsEq_iff_surjective_actOn.2 fun y =>
    let ⟨x, hx⟩ := existsEq_iff_surjective_actOn.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((actOn_fromRows_eq_elim k p x).symm.trans hx)).1⟩

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R}

def Sub.fn46 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.along (fun j => v j i) (U i)

theorem Sub.eq_piProd_map_unit {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.fn46 v U = (Sub.piProd U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.sup_one_eq_sup ..).trans (Finset.sup_univ_eq_iSup _)).trans (NSEq23.iSup_along_eq_gt_eq_piProd v U))
theorem Sub.map_eq_mul {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.fn46 v U).map p = Sub.fn46 (p * v) U := by
  rw [Sub.eq_piProd_map_unit, Sub.eq_piProd_map_unit]
  exact Sub.map_eq_map_mul ..
private theorem Sub.piProd_map_eq_gt2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.piProd U).map t = Sub.fn46 (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.eq_piProd_map_unit (Matrix.of fun r j => t r ((), j)) U).symm
end LatticeSystem

theorem FinSystem.sub_eq_iSup_along {R : Type} [CommRing R] {M : FinSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (LatticeSystem.Sub.fn46 v U : M.Sub ρ) = ⨆ i, LatticeSystem.Sub.along (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive AbsAbs (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : AbsAbs R A Unit
  | bot (ι : Type) [Fintype ι] : AbsAbs R A ι
  | inf {ι : Type} [Fintype ι] (w w' : AbsAbs R A ι) : AbsAbs R A ι
  | sup {ι : Type} [Fintype ι] (w w' : AbsAbs R A ι) : AbsAbs R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : AbsAbs R A ι) : AbsAbs R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : AbsAbs R A κ) : AbsAbs R A ι

inductive AbsGenUnit (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : AbsGenUnit R A Unit
  | oplus {ι κ : Type} [Fintype ι] [Fintype κ] (e : AbsGenUnit R A ι) (e' : AbsGenUnit R A κ) : AbsGenUnit R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : ExistsEq t) (e : AbsGenUnit R A ι) : AbsGenUnit R A κ
  | fn60 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : AbsGenUnit R A ι) (e' : AbsGenUnit R A κ) :
      AbsGenUnit R A ι

variable {R : Type} [CommRing R] {A : Type}

def AbsAbs.eval {M : LatticeSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], AbsAbs R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @AbsAbs.bot _ _ _ _ _ => ⊥
  | _, _, @AbsAbs.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @AbsAbs.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @AbsAbs.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @AbsAbs.comap _ _ _ _ _ _ _ t w => (w.eval U).pullback t

def AbsGenUnit.eval {M : LatticeSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], AbsGenUnit R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @AbsGenUnit.oplus _ _ _ _ _ _ _ e e' => (e.eval U).oplus (e'.eval U)
  | _, _, @AbsGenUnit.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @AbsGenUnit.fn60 _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).pullback t

theorem LatticeSystem.struct_range_iff_exists {M : LatticeSystem.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    LatticeSystem.Struct70 (Set.range U) ι S ↔ ∃ w : AbsAbs R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem AbsAbs.eval_eval {ι : Type} [Fintype ι] (w : AbsAbs R A ι) : ∃ d : NSFintypeImpMatrix.FintypeImpMatrix2 R (Option A) ι,
    ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.gen_eval_eq]; rfl⟩
  | bot ι => exact ⟨.bot_bot ι, fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.botBot_eval_eq_bot]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.fn60 1 d', fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.eval_eq_eval_pullback, LatticeSystem.Sub.pullback_one_matrix_eq, AbsAbs.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.aux20 d', fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.eval_eq_eval3, AbsAbs.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.map_eval_eq_eval_map, AbsAbs.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(NSFintypeImpMatrix.FintypeImpMatrix2.pow none _).fn60 t d, fun M U => by
      rw [NSFintypeImpMatrix.FintypeImpMatrix2.eval_eq_eval_pullback, NSFintypeImpMatrix.FintypeImpMatrix2.pow_eval_eq_pow, Option.elim_none, LatticeSystem.Sub.pow_top_sub_unit_eq_top, top_inf_eq, AbsAbs.eval, hd]⟩

private theorem AbsGenUnit.eval_eval {ι : Type} [Fintype ι] (e : AbsGenUnit R A ι) : ∃ d : NSFintypeImpMatrix.FintypeImpMatrix2 R A ι, d.ExistsEq ∧
    ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, NSFintypeImpMatrix.FintypeImpMatrix2.gen_fintypeImp_unit_existsEq a, fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.gen_eval_eq]; rfl⟩
  | oplus _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.oplus d', h.oplus h', fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.oplus_eval_eq_eval, AbsGenUnit.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (existsEq_iff_surjective_actOn.1 ht), fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.map_eval_eq_eval_map, AbsGenUnit.eval, hd]⟩
  | fn60 t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.fn60 t d', h.fn60 t h', fun M U => by rw [NSFintypeImpMatrix.FintypeImpMatrix2.eval_eq_eval_pullback, AbsGenUnit.eval, hd, hd']⟩

theorem AbsAbs.eq_eq6 {ι : Type} [Fintype ι] (w : AbsAbs R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit),
        w.eval U = (LatticeSystem.Sub.piProd (fun j => (a j).elim ⊤ U) ⊓ LatticeSystem.Sub.pullback k ⊥).map p :=
  let ⟨d, hd⟩ := w.eval_eval
  let ⟨n, m, a, k, p, _, h⟩ := d.aux252
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem AbsGenUnit.eq_eq6 {ι : Type} [Fintype ι] (e : AbsGenUnit R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ExistsEq (Matrix.fromRows k p) ∧ ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit),
        e.eval U = (LatticeSystem.Sub.piProd (fun j => U (a j)) ⊓ LatticeSystem.Sub.pullback k ⊥).map p :=
  let ⟨d, field49, hd⟩ := e.eval_eval
  let ⟨n, m, a, k, p, surj, h⟩ := d.aux252
  ⟨n, m, a, k, p, existsEq_iff_surjective_actOn.2 (surj field49), fun M U => (hd M U).trans (h M U)⟩

theorem AbsAbs.dimOf_eq_eval_eq_dimOf_eq {ι : Type} [Fintype ι] (w : AbsAbs R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : FinSystem.{u} R) (U : A → M.Sub Unit), FinSystem.dimOf (M := M) (w.eval U) =
        FinSystem.dimOf (M := M) (LatticeSystem.Sub.fn46 v fun j => (a j).elim ⊤ U) -
          FinSystem.dimOf (M := M) (LatticeSystem.Sub.fn46 v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.eq_eq6
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, NSFintypeImpMatrix.dimOf_pullback_bot_map_sub_eq_dimOf, LatticeSystem.Sub.piProd_map_eq_gt2, LatticeSystem.Sub.piProd_map_eq_gt2]
theorem AbsAbs.tendsto_eq_gt_dimOf_eq_gt_dimOf {I : Type*} (l : Filter I) (M : I → FinSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : FinSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => FinSystem.dimOf (M := M i) (LatticeSystem.Sub.fn46 v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FinSystem.dimOf (M := N) (LatticeSystem.Sub.fn46 v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : AbsAbs R A ι) :
    Tendsto (fun i => FinSystem.dimOf (M := M i) (w.eval (U i))) l (𝓝 (FinSystem.dimOf (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := AbsAbs.dimOf_eq_eval_eq_dimOf_eq.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem AbsAbs.spread_eq_eval_le {ι : Type} [Fintype ι] (w : AbsAbs R A ι) : ∃ (l : List A), ∀ (M : FinSystem.{u} R)
    (U V : A → M.Sub Unit), ModularVal.spread (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => ModularVal.spread (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [AbsAbs.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (ModularVal.spread_eq_zero _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ModularVal.le_add18 _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((ModularVal.spread_le_spread4 ..).trans (h ..)) ?_)
    rw [AbsAbs.eval, inf_comm, inf_comm (w.eval V)]
    exact (ModularVal.spread_le_spread4 ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ModularVal.le_add18 _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((ModularVal.spread_le_spread7 ..).trans (h ..)) ?_)
    rw [AbsAbs.eval, sup_comm, sup_comm (w.eval V)]
    exact (ModularVal.spread_le_spread7 ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FinSystem.spread_map_sub_map ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FinSystem.spread_pullback_sub_pullback ..).trans (h ..)⟩
theorem eq_castMat {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : LatticeSystem.{u} ℚ) (U : κ → M.Sub Unit), LatticeSystem.Sub.fn46 v U = LatticeSystem.Sub.fn46 (castMat ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [LatticeSystem.Sub.eq_piProd_map_unit, LatticeSystem.Sub.eq_piProd_map_unit, ← LatticeSystem.Sub.map_smul_eq_map2 unit (fun j p => castMat ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace SubUnitFintype
variable (N : SubUnitFintype.{u} R)
private theorem map_mem2 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : ExistsEq t)
    {S : N.toLatticeSystem.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := existsEq_iff_exists_matrix.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_mem_eval {U : A → N.toLatticeSystem.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : AbsGenUnit R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | oplus _ _ a b => exact N.field127 _ a _ b
  | map t ht _ a => exact N.map_mem2 ht a
  | fn60 t _ _ a b => exact N.field135 t _ a _ b
theorem mem10 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (fn94 : ExistsEq v)
    {U : κ → N.toLatticeSystem.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : LatticeSystem.Sub.fn46 v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := fn94
  rw [LatticeSystem.Sub.eq_piProd_map_unit]
  refine N.map_mem2 (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (mem42 hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def GeneralPosition (U : A → N.toLatticeSystem.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : AbsGenUnit R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end SubUnitFintype

theorem AbsGenUnit.eval_eq_gt_sub {ι : Type} [Fintype ι] (e : AbsGenUnit R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ExistsEq v ∧ ExistsEq v' ∧ ∀ (N : SubUnitFintype.{u} R) (U : A → N.toLatticeSystem.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.fn269 (e.eval U) = N.fn269 (LatticeSystem.Sub.fn46 v fun j => U (a j)) - N.fn269 (LatticeSystem.Sub.fn46 v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, field49, h⟩ := e.eq_eq6
  refine ⟨n, m, a, _, _, field49.fn86, field49.aux33.fn86, fun N U hU => ?_⟩
  rw [h, NSFintypeImpMatrix.pullback_bot_map_eq N _ k p (N.map_mem2 field49 (SubUnitFintype.mem42 fun j => hU (a j))),
    LatticeSystem.Sub.piProd_map_eq_gt2, LatticeSystem.Sub.piProd_map_eq_gt2]
theorem AbsGenUnit.eq_eq8 (N N' : SubUnitFintype.{u} R) (U : A → N.toLatticeSystem.Sub Unit) (U' : A → N'.toLatticeSystem.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), ExistsEq v →
      N'.fn269 (LatticeSystem.Sub.fn46 v fun j => U' (a j)) = c * N.fn269 (LatticeSystem.Sub.fn46 v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : AbsGenUnit R A ι) : N'.fn269 (e.eval U') = c * N.fn269 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have fn269 : ∀ e : AbsGenUnit R A ι, N'.fn269 (e.eval U') = c * N.fn269 (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', fn94, hv', value⟩ := e.eval_eq_gt_sub
    rw [value N U hU, value N' U' hU', h v a fn94, h v' a hv', mul_sub]
  have rel : ∀ (P : SubUnitFintype.{u} R) (V : A → P.toLatticeSystem.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.fn269 (e.eval V) - P.fn269 ((e.fn60 1 e').eval V)) := fun P V hV => by
    rw [AbsGenUnit.eval, LatticeSystem.Sub.pullback_one_matrix_eq]
    exact SubUnitFintype.rel_eq_ofReal_rel ⟨_, P.eval_mem_eval hV e⟩ ⟨_, P.eval_mem_eval hV e'⟩
  refine ⟨fn269 e, ?_⟩
  rw [rel N U hU, rel N' U' hU', fn269, fn269, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end CoreLib
