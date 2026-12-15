module

public import Arithmetic.CoreLib.OneEqGtZeroTheorem
public import Arithmetic.CoreLib.Lemmas2
import Arithmetic.CoreLib.ExistsImpMem.Lemmas

@[expose] public section

open Finset Filter Topology

namespace CoreLib

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem ExistsImpEqGtDef.eq52 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEqGtDef S T) : ExistsImpEq S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem ExistsImpEqGtDef.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : ExistsImpEqGtDef S T)
    (h' : ExistsImpEqGtDef T U) : ExistsImpEqGtDef S U :=
  existsImp_iff_existsImp_bot.2 ((existsImp_iff_existsImp_bot.1 h).trans (existsImp_iff_existsImp_bot.1 h'))

protected theorem ExistsImpEqGtDef.aux36 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : ExistsImpEqGtDef S T :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.aux36 _ (fun _ _ => intCast_mem _ _) g h)

theorem ExistsImpEqGtDef.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : ExistsImpEqGtDef S T :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.sub' g h)

theorem ExistsImpEqGtDef.extend2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : ExistsImpEqGtDef S T :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.extend2 e he h h0)

protected theorem ExistsImpEqGtDef.aux37 (S : (∀ v, X v) → ℚ) : ExistsImpEqGtDef S S := ExistsImpEqGtDef.sub' (fun _ x => x) fun _ => rfl

protected theorem ExistsImpEqGtDef.tensorProd {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ExistsImpEqGtDef S T) (h' : ExistsImpEqGtDef S' T') :
    ExistsImpEqGtDef (tensorProd S S') (tensorProd T T') :=
  existsImp_iff_existsImp_bot.2 ((existsImp_iff_existsImp_bot.1 h).tensorProd (existsImp_iff_existsImp_bot.1 h'))

protected theorem ExistsImpEqGtDef.aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, ExistsImpEqGtDef (S i) (T i)) :
    ExistsImpEqGtDef (aux3 S) (aux3 T) :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.aux3 fun i => existsImp_iff_existsImp_bot.1 (h i))

protected theorem ExistsImpEqGtDef.powerOf {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEqGtDef S T) (n : ℕ) : ExistsImpEqGtDef (powerOf n S) (powerOf n T) :=
  ExistsImpEqGtDef.aux3 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem ExistsImpEqGtDef.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEqGtDef S T)
    (f : V → V') : ExistsImpEqGtDef (push f S) (push f T) :=
  existsImp_iff_existsImp_bot.2 ((existsImp_iff_existsImp_bot.1 h).push f)

theorem ExistsImpEqGtDef.integral3 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEqGtDef S T) (hT : Integral T) :
    Integral S :=
  integral_iff_mem_bot.2 ((existsImp_iff_existsImp_bot.1 h).mem61 (integral_iff_mem_bot.1 hT))

protected theorem ExistsImpEqGtDef.aux16 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, ExistsImpEqGtDef (S i) T) :
    ExistsImpEqGtDef (∑ i, S i) (CoreLib.tensorProd (allEq (A := ι) univ) T) :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.aux16 fun i => existsImp_iff_existsImp_bot.1 (h i))

theorem ExistsImpEqGtDef.existsImp_eq_gt_sum_mul_eqGt {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    ExistsImpEqGtDef (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (eqGt18 u G) :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.existsImp_eq_gt_sum_mul_eqGt u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem and_mul {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem ExistsImpEq.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : ExistsImpEq S T)
    (h' : ExistsImpEq T U) : ExistsImpEq S U :=
  existsImp_iff_existsImp_top.2 ((existsImp_iff_existsImp_top.1 h).trans (existsImp_iff_existsImp_top.1 h'))

protected theorem ExistsImpEq.aux36 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : ExistsImpEq S T :=
  existsImp_iff_existsImp_top.2 (ExistsImpMem.aux36 a (fun _ _ => Subring.mem_top _) g h)

theorem ExistsImpEq.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : ExistsImpEq S T := (ExistsImpEqGtDef.sub' g h).eq52

protected theorem ExistsImpEq.aux37 (S : (∀ v, X v) → ℚ) : ExistsImpEq S S := (ExistsImpEqGtDef.aux37 S).eq52

protected theorem ExistsImpEq.tensorProd {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ExistsImpEq S T) (h' : ExistsImpEq S' T') : ExistsImpEq (tensorProd S S') (tensorProd T T') :=
  existsImp_iff_existsImp_top.2 ((existsImp_iff_existsImp_top.1 h).tensorProd (existsImp_iff_existsImp_top.1 h'))

protected theorem ExistsImpEq.aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, ExistsImpEq (S i) (T i)) :
    ExistsImpEq (aux3 S) (aux3 T) :=
  existsImp_iff_existsImp_top.2 (ExistsImpMem.aux3 fun i => existsImp_iff_existsImp_top.1 (h i))

protected theorem ExistsImpEq.powerOf {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEq S T) (n : ℕ) : ExistsImpEq (powerOf n S) (powerOf n T) :=
  ExistsImpEq.aux3 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem ExistsImpEq.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEq S T)
    (f : V → V') : ExistsImpEq (push f S) (push f T) :=
  existsImp_iff_existsImp_top.2 ((existsImp_iff_existsImp_top.1 h).push f)

protected theorem ExistsImpEq.aux16 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, ExistsImpEq (S i) T) :
    ExistsImpEq (∑ i, S i) (CoreLib.tensorProd (allEq (A := ι) univ) T) :=
  existsImp_iff_existsImp_top.2 (ExistsImpMem.aux16 fun i => existsImp_iff_existsImp_top.1 (h i))

theorem ExistsImpEq.existsImp_eq_gt_sum_mul_eqGt {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    ExistsImpEq (fun z => ∑ t, a (z u) t * G t z) (eqGt18 u G) :=
  existsImp_iff_existsImp_top.2 (ExistsImpMem.existsImp_eq_gt_sum_mul_eqGt u a (fun _ _ => Subring.mem_top _) G)

protected theorem ExistsImpEq.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : ExistsImpEq (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact ExistsImpEq.aux36 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem ExistsImpEq.ne_zero14 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEq S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (zero_imp_eq_zero A))

theorem ExistsImpEq.existsImp_eq_gt_prod [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    ExistsImpEq (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : ExistsImpEq (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    ExistsImpEq.aux36 a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (ExistsImpEq.smul _ T)

protected theorem ExistsImpEq.twistBy [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : ExistsImpEq T (allEq (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, ExistsImpEq (S a) one := fun a =>
    (ExistsImpEq.smul _ _).trans (ExistsImpEq.existsImp_eq_gt_prod (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have arg18 : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, fn94⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right fn94.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => arg18 a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (ExistsImpEq.aux16 hS).trans (ExistsImpEq.sub' (fun _ z => z.1) fun z => mul_one _)

theorem ExistsImpEq.zero_lt_and_existsImp {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEq S T) :
    ∃ q : ℕ, 0 < q ∧ ExistsImpEqGtDef ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, eqGt5⟩ := and_mul fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, existsImp_iff_existsImp_bot.2 ⟨fun v x y => q * A v x y, fun v x y => eqGt5 ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, fn15, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem allEq_eq_one {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : allEq S z = 1 :=
  ite_eq_left h

private theorem allEq_eq_zero {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : allEq S z = 0 :=
  ite_eq_right h

theorem tensorProd_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tensorProd S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem aux_ne_zero {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    aux3 T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem powerOf_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : powerOf n T ≠ 0 :=
  aux_ne_zero (X := fun _ : Fin n => X) fun _ => hT

theorem push_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem allEq_eq_ne_zero {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : allEq (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [allEq]⟩

protected theorem Integral.tensorProd {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (tensorProd S T) :=
  integral_iff_mem_bot.2 fun _ => mul_mem (integral_iff_mem_bot.1 hS _) (integral_iff_mem_bot.1 hT _)

protected theorem Integral.aux3 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (aux3 T) :=
  integral_iff_mem_bot.2 fun _ => prod_mem fun i _ => integral_iff_mem_bot.1 (h i) _

protected theorem Integral.powerOf {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (powerOf n T) :=
  Integral.aux3 (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem integral_allEq_eq {A : Type} [DecidableEq A] (S : Finset V) : Integral (allEq (A := A) S) := by
  refine integral_iff_mem_bot.2 fun z => ?_
  unfold allEq
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem and_integral_smul (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, eqGt5⟩ := and_mul T
  ⟨q, hq, integral_iff_mem_bot.2 eqGt5⟩

def ExistsImpAndExistsImpTheoremImp (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := ExistsImpEqGtDef S T ∧ ExistsImpEqGtDef T S

theorem ExistsImpAndExistsImpTheoremImp.existsImp12 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : ExistsImpAndExistsImpTheoremImp S T :=
  ⟨ExistsImpEqGtDef.sub' (fun v => e v) h, ExistsImpEqGtDef.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem existsImp_tensorProd2 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : ExistsImpAndExistsImpTheoremImp (tensorProd S T) (tensorProd T S) :=
  ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem existsImp_tensorProd4 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    ExistsImpAndExistsImpTheoremImp (tensorProd (tensorProd S T) U) (tensorProd S (tensorProd T U)) :=
  ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem powerOf_add_powerOf (T : (∀ v, X v) → ℚ) (m n : ℕ) : ExistsImpAndExistsImpTheoremImp (powerOf (m + n) T) (tensorProd (powerOf m T) (powerOf n T)) :=
  ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem existsImp_powerOf_mul_powerOf (T : (∀ v, X v) → ℚ) (m n : ℕ) : ExistsImpAndExistsImpTheoremImp (powerOf (m * n) T) (powerOf m (powerOf n T)) := by
  refine ExistsImpAndExistsImpTheoremImp.existsImp12
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [powerOf, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem existsImp_powerOf_one (T : (∀ v, X v) → ℚ) : ExistsImpAndExistsImpTheoremImp (powerOf 1 T) T :=
  ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem powerOf_tensorProd_powerOf (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    ExistsImpAndExistsImpTheoremImp (powerOf n (tensorProd S T)) (tensorProd (powerOf n S) (powerOf n T)) :=
  ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem existsImp_allEq_eq_allEq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : ExistsImpEqGtDef (allEq (A := A) S) (allEq (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ExistsImpEqGtDef.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [allEq_eq_one hz, allEq_eq_one fun u hu v fn94 => congrArg e (hz u hu v fn94)]
  · rw [allEq_eq_zero hz, allEq_eq_zero fun h => hz fun u hu v fn94 => e.injective (h u hu v fn94)]

theorem existsImp_tensorProd_allEq_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    ExistsImpAndExistsImpTheoremImp (tensorProd (allEq (A := A) S) (allEq (A := B) S)) (allEq (A := A × B) S) :=
  ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.refl _) fun z => by
    simp only [tensorProd, allEq, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem existsImp_powerOf_allEq_eq {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    ExistsImpAndExistsImpTheoremImp (powerOf n (allEq (A := A) S)) (allEq (A := Fin n → A) S) := by
  refine ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, allEq S (fun v => z v i) = allEq S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [allEq_eq_one hz]
    exact prod_eq_one fun i _ => allEq_eq_one fun u hu v fn94 => congrFun (hz u hu v fn94) i
  · rw [allEq_eq_zero hz]
    by_contra h6
    refine hz fun u hu v fn94 => funext fun i => ?_
    by_contra hi
    exact h6 (prod_eq_zero (mem_univ i) (allEq_eq_zero fun h => hi (h u hu v fn94)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem ExistsImpEqGtDef.existsImp_boxProd [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : ExistsImpEqGtDef (T i) (boxProd T) :=
  ExistsImpEqGtDef.sub' (fun _ x => ⟨i, x⟩) fun x => (boxProd_eq_gt_eq2 T i x).symm

theorem ExistsImpEqGtDef.sum_boxProd {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, ExistsImpEqGtDef (S i) (T i)) :
    ExistsImpEqGtDef (∑ i, S i) (CoreLib.boxProd T) :=
  existsImp_iff_existsImp_bot.2 (ExistsImpMem.sum_boxProd fun i => existsImp_iff_existsImp_bot.1 (h i))

theorem ExistsImpEq.sum_boxProd {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, ExistsImpEq (S i) (T i)) :
    ExistsImpEq (∑ i, S i) (CoreLib.boxProd T) :=
  existsImp_iff_existsImp_top.2 (ExistsImpMem.sum_boxProd fun i => existsImp_iff_existsImp_top.1 (h i))

protected theorem Integral.boxProd {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (boxProd T) := by
  refine integral_iff_mem_bot.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [integral_iff_mem_bot.1 (h i) _, zero_mem _]

theorem boxProd_eq_sum_and (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, boxProd T = ∑ i, S i ∧ ∀ i, ExistsImpEqGtDef (S i) (T i) :=
  ⟨oneEqGtZeroTheorem T, boxProd_eq_sum_oneEq T, fun i => ExistsImpEqGtDef.extend2 (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (oneEq_eq_gt_eq T i) fun _ => mem_range_eq_gt⟩
end

def falseEqTrue2 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem ExistsImpEqGtDef.existsImp_eqGt_tensorProd_eqGt {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    ExistsImpEqGtDef (eqGt18 q G) (CoreLib.tensorProd (eqGt18 u G) (allEq (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact ExistsImpEqGtDef.sub' (fun _ x => (x, x.2)) fun z => by simp [tensorProd, allEq]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := eqGt_eq_gt_one (X := X) u q h a₀
  exact existsImp_iff_existsImp_bot.2 ⟨_, fun _ _ _ => mem19 (one_mem _) (zero_mem _), hB G⟩

theorem ExistsImpEqGtDef.existsImp_push_update_tensorProd [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    ExistsImpEqGtDef (CoreLib.push (Function.update f v q) T)
      (CoreLib.tensorProd (CoreLib.push f T) (allEq (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have e3 : ExistsImpEqGtDef (CoreLib.push (Function.update f v q) T) (eqGt18 q G) := by
    have hsum : CoreLib.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : CoreLib.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have h6 : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [h6, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact ExistsImpEqGtDef.existsImp_eq_gt_sum_mul_eqGt (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have e4 : ExistsImpEqGtDef (eqGt18 (f v) G) (CoreLib.push f T) := by
    refine ExistsImpEqGtDef.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact e3.trans ((ExistsImpEqGtDef.existsImp_eqGt_tensorProd_eqGt (f v) q G).trans (e4.tensorProd (ExistsImpEqGtDef.aux37 _)))

section
variable {P : Type}

theorem Struct33.existsFinset_sumLog (x : Struct33 P) : x.ExistsFinsetNe x.sumLogCard :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem Struct33.ExistsFinsetNe.zero_le29 {x : Struct33 P} {N : ℝ} (h : x.ExistsFinsetNe N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem Struct33.ExistsFinsetNe.mono {x : Struct33 P} {N N' : ℝ} (h : x.ExistsFinsetNe N) (hN : N ≤ N') : x.ExistsFinsetNe N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem Struct33.ExistsFinsetNe.le29 {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (defSumLogStruct T y).ExistsFinsetNe N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      ExistsImpAndExistsImpTheoremImp T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, ExistsImpEqGtDef.extend2 (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    ExistsImpEqGtDef.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end CoreLib
