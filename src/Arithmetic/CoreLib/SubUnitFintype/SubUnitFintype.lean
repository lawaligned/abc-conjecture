module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.FintypeSubGt
public import Arithmetic.CoreLib.PosPath.IsLUBRangeEqGt
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure SubUnitFintype (R : Type) [CommRing R] extends LatticeSystemStrictFintypeSubRel.{u} R where
  o : toLatticeSystem.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toLatticeSystem.Sub ι)
  mem_unit : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  field135 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.pullback t ∈ L ι
  field73 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.pullback s ∈ L κ
  field127 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.oplus B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toLatticeSystem.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  fintypeRelShift : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  fintypeZeroLe : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, mem_unit ι⟩).1 ∧
    rel (shift s ι ⟨_, mem_unit ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  fintypeMatrix4 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, field73 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  fintypeMatrix : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, field135 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.pullback t
  fintypeDecidableEqMatrix : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.pullback s
  fintype2 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, field127 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.oplus (shift r κ B).1

namespace SubUnitFintype
variable {R : Type} [CommRing R] (N : SubUnitFintype.{u} R) (ι : Type) [Fintype ι]
def fn269 {ι : Type} [Fintype ι] (A : N.toLatticeSystem.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toLatticeSystem.Sub ι}
private theorem rel_ne2 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.rel_le_rel_add_rel A _ B)
private theorem rel_toReal_sub_rel {D : N.toLatticeSystem.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.fintypeSubRelEqRel] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.fintypeSubRelEqRel]] at e'
  rw [e, e', ENNReal.toReal_add (rel_ne2 hA hB) (rel_ne2 hAB hD), ENNReal.toReal_add (rel_ne2 hB hA) (rel_ne2 hAB hD)]
  ring
private theorem sub_eq_rel_toReal (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.fn269 A - N.fn269 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.mem_unit ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have h6 : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have h8 : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [fn269, fn269, rel_toReal_sub_rel hA ho hD h6 inf_le_right, rel_toReal_sub_rel hB ho hD h8 inf_le_right, rel_toReal_sub_rel hA hB hD h6 h8]
  ring
private theorem sub_eq_rel_toReal2 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.fn269 A - N.fn269 B = (N.rel A B).toReal := by
  rw [sub_eq_rel_toReal hA hB, N.rel2 h, ENNReal.toReal_zero, sub_zero]
private theorem rel_eq_ofReal_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.fn269 A - N.fn269 B) := by
  rw [sub_eq_rel_toReal2 hA hB h, ENNReal.ofReal_toReal (rel_ne2 hA hB)]
private theorem shift_zero_eq (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem shift_one_eq_one_add_shift_memUnit (s : ℝ) (A : N.L ι) :
    N.fn269 (N.shift s ι A).1 = N.fn269 A.1 + N.fn269 (N.shift s ι ⟨_, N.mem_unit ι⟩).1 := by
  have h := sub_eq_rel_toReal (N.shift s ι A).2 (N.shift s ι ⟨_, N.mem_unit ι⟩).2
  rw [N.fintypeRelShift, N.fintypeRelShift] at h
  rw [fn269.eq_1 N A.1, ← h, sub_add_cancel]
private theorem shift_one_eq_one {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.fn269 (N.shift s ι A).1 = N.fn269 A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.fintypeZeroLe s ι hs
  rw [shift_one_eq_one_add_shift_memUnit, fn269.eq_1 N (N.shift s ι _).1, h', N.rel2 h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem add_eq_add23 (A B : N.L ι) : N.fn269 (A ⊔ B).1 + N.fn269 (A ⊓ B).1 = N.fn269 A.1 + N.fn269 B.1 := by
  have h := sub_eq_rel_toReal2 (A ⊔ B).2 B.2 le_sup_right
  have h' := sub_eq_rel_toReal2 A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toLatticeSystemRelFintypeSubImp.rel_eq_rel8] at h
  rw [Sublattice.coe_inf, N.fintypeSubRelEqRel] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem strictMono_eq_gt_one : StrictMono fun A : N.L ι => N.fn269 A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (rel_ne2 B.2 A.2)
  rwa [← sub_eq_rel_toReal2 B.2 A.2 h.le, sub_pos] at this
theorem le_and_tendsto_eq3 (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.fn269 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.fn269 (a n).1) atTop (𝓝 (N.fn269 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.fn269 (a 0).1)) <| iSup_le fun n => by
      rw [rel_eq_ofReal_sub (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.fn269 B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← sub_eq_rel_toReal2 mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem le_and_tendsto_eq_gt_one_atTop (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.fn269 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.fn269 (a n).1) atTop (𝓝 (N.fn269 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.fn269 (a 0).1 - C)) <| iSup_le fun n => by
      rw [rel_eq_ofReal_sub (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.fn269 B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← sub_eq_rel_toReal2 (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem shift_eq_add_mul (s : ℝ) (A : N.L ι) : N.fn269 (N.shift s ι A).1 = N.fn269 A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact shift_one_eq_one hs A
  · have h := shift_one_eq_one (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_eq] at h
    linarith
theorem eq_zero109 : N.fn269 (N.o.pow ι) = 0 := sub_self _
instance : ShiftLattice (N.L ι) where
  val A := N.fn269 A.1
  modular := add_eq_add23
  strict := N.strictMono_eq_gt_one ι
  up := N.le_and_tendsto_eq3 ι
  down := N.le_and_tendsto_eq_gt_one_atTop ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  shiftEqAdd := N.shift_eq_add_mul ι
  base := ⟨_, N.mem_unit ι⟩
  field102 := N.eq_zero109 ι
  zeroLeImpBaseLe s hs := (N.fintypeZeroLe s ι hs).1
abbrev X := PosPath (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem rel_ne6 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne2 A.2 B.2
theorem rel_eq_ofReal_rel (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ModularVal.rel A B) := by
  rw [← N.fintypeSubRelEqRel]
  exact rel_eq_ofReal_sub A.2 (A ⊓ B).2 inf_le_left
theorem one_sub_one_eq (A B : N.L ι) : N.fn269 A.1 - N.fn269 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  sub_eq_rel_toReal A.2 B.2
private theorem pullback_map_eq_pullback {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toLatticeSystem.Sub ι) :
    (X.pullback j).map j = X ⊓ LatticeSystem.Sub.pullback p ⊥ := by
  refine LatticeSystem.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.2 (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 (by rw [actOn_eq_actOn_mul, h₄, actOn_zero_eq_zero]))⟩
  · have e : actOn N.W j (actOn N.W r x) = x := by
      have := actOn_one_matrix_eq2 (R := R) x
      rwa [← h₃, actOn_add_eq_actOn_add_actOn, actOn_mul_eq_actOn2, actOn_mul_eq_actOn2, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 (LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.1 hp), map_zero, add_zero] at this
    exact ⟨actOn N.W r x, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.2 (e.symm ▸ hx), e⟩
theorem eq441 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toLatticeSystem.Sub ι} (hA : A ∈ N.L ι) :
    N.fn269 A = N.fn269 (A.pullback j) + N.fn269 (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have h6 : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.fn269 X - N.fn269 D =
      N.fn269 (X.map p) - N.fn269 (D.map p) + (N.fn269 (X.pullback j) - N.fn269 (D.pullback j)) := fun X hX D hD h => by
    rw [sub_eq_rel_toReal2 hX hD h, sub_eq_rel_toReal2 (hp X hX) (hp D hD) (LatticeSystem.Sub.map_le_map2 p h),
      sub_eq_rel_toReal2 (hj X hX) (hj D hD) (LatticeSystem.Sub.aux293 j h),
      ← ENNReal.toReal_add (rel_ne2 (hp X hX) (hp D hD)) (rel_ne2 (hj X hX) (hj D hD)),
      ← N.toLatticeSystemRelFintypeSubImp.rel_map_eq_rel_pullback j, pullback_map_eq_pullback h₃ h₄, ← N.toLatticeSystemRelFintypeSubImp.rel_eq_rel_map p h]
  have hD := (N.L ι).inf_mem hA (N.mem_unit ι)
  have e := h6 A hA _ hD inf_le_left
  have e' := h6 _ (N.mem_unit ι) _ hD inf_le_right
  rw [LatticeSystem.Sub.pow_map_eq_pow2 h₂, LatticeSystem.Sub.pow_pullback_eq_pow h₁, eq_zero109, eq_zero109, eq_zero109] at e'
  linarith
omit [Fintype ι] in
private theorem selMat_symm_mul_selMat [DecidableEq ι] (e : κ ≃ ι) : selMat R e.symm * selMat R e = 1 := by
  rw [selMat_mul_selMat_eq, e.self_comp_symm, selMat_imp_eq_one]
private theorem pullback_selMat_mem (e : κ ≃ ι) {X : N.toLatticeSystem.Sub κ} (hX : X ∈ N.L κ) : X.pullback (selMat R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selMat_symm_mul_selMat e)).2 X hX
private theorem shift_one_eq_shift_one_pullback_selMat (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, pullback_selMat_mem e X.2⟩).1 = (N.shift s κ X).1.pullback (selMat R e) := by
  classical
  exact (N.fintypeDecidableEqMatrix s _ _ (selMat_symm_mul_selMat e) X).2
private def eqElimEqGtOne (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem mem42 {J : Type} [Fintype J] {A : J → N.toLatticeSystem.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    LatticeSystem.Sub.piProd A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toLatticeSystem.Sub ι}, (∀ j, A j ∈ N.L ι) → LatticeSystem.Sub.piProd A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert pullback_selMat_mem ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine LatticeSystem.Sub.ext fun x => ?_
    rw [LatticeSystem.Sub.mem_pullback_selMat_one, LatticeSystem.Sub.mem_piProd_one_iff_eq_gt, LatticeSystem.Sub.mem_piProd_one_iff_eq_gt]
    exact e.surjective.forall
  · intro A _
    rw [LatticeSystem.Sub.eq250 (LatticeSystem.Sub.piProd A) (N.o.pow _)]
    exact N.mem_unit _
  · intro α _ ih A h
    convert pullback_selMat_mem (eqElimEqGtOne ι α) (N.field127 _ (ih fun a => h (some a)) _ (h none)) using 1
    refine LatticeSystem.Sub.ext fun x => ?_
    rw [LatticeSystem.Sub.mem_pullback_selMat_one, LatticeSystem.Sub.mem_oplus_one_iff_eq_gt_inl, LatticeSystem.Sub.mem_piProd_one_iff_eq_gt, LatticeSystem.Sub.mem_piProd_one_iff_eq_gt, Option.forall, and_comm]
    rfl
private theorem pow_pullback_selMat_eq (e : κ ≃ ι) (U : N.toLatticeSystem.Sub Unit) : (U.pow κ).pullback (selMat R e) = U.pow ι := by
  classical
  exact LatticeSystem.Sub.pow_pullback_eq_pow (selMat_symm_mul_selMat e) U
private theorem shift_one_eq_shift (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨pow_pullback_selMat_eq e A.1 ▸ pullback_selMat_mem e h, fun s => ?_⟩
    have := shift_one_eq_shift_one_pullback_selMat s e ⟨_, h⟩
    simpa only [hs, pow_pullback_selMat_eq] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => LatticeSystem.Sub.eq250 _ _⟩
    rw [LatticeSystem.Sub.eq250 (A.1.pow _) (N.o.pow _)]
    exact N.mem_unit _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toLatticeSystem.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).oplus U := fun U => by
      rw [LatticeSystem.Sub.pow_eq_pow_oplus_pow, LatticeSystem.Sub.pow_unit_eq2]
    refine ⟨e A.1 ▸ N.field127 _ h _ A.2, fun s => ?_⟩
    have := N.fintype2 s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem pow_mem_pow2 {A : N.toLatticeSystem.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (shift_one_eq_shift ⟨A, h⟩).1
end Laws
end SubUnitFintype

end CoreLib
