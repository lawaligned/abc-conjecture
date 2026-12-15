module

public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2

open Classical in
def indic (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem indic_eq_one (h : p) : indic p = 1 := ite_eq_left h
theorem indic_eq_zero (h : ¬p) : indic p = 0 := ite_eq_right h
@[simp] theorem indic_true_eq_one : indic True = 1 := indic_eq_one trivial
@[simp] theorem indic_false_eq_zero : indic False = 0 := indic_eq_zero id
theorem indic_eq_indic (h : p ↔ q) : indic p = indic q := by rw [propext h]
theorem indic_eq_one_zero2 [Decidable p] : indic p = if p then 1 else 0 := by
  split_ifs with h
  exacts [indic_eq_one h, indic_eq_zero h]
theorem aux303 (h : indic p ≠ 0) : p := by_contra fun hp => h (indic_eq_zero hp)

theorem indic_and_eq_indic_mul_indic : indic (p ∧ q) = indic p * indic q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prod_indic_eq_indic {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, indic (r i) = indic (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [indic_eq_one h, prod_eq_one fun i _ => indic_eq_one (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [indic_eq_zero h, prod_eq_zero (mem_univ i) (indic_eq_zero hi)]

theorem sum_indic_eq_mul_eq {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, indic (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [indic_eq_zero hi, zero_mul], indic_eq_one rfl, one_mul]

theorem sum_indic_eq_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, indic (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sum_indic_eq_mul_eq]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

def Pred56 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.aux16 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, indic (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_indic_eq_mul_eq (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.aux16 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.loc7 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.aux15 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = indic (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.aux16 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum_indic_eq_mul_eq]

theorem Loc.loc6 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = indic (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have h6 : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * indic (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum_indic_eq_mul_eq (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← indic_and_eq_indic_mul_indic, mul_comm]
  congr 1
  refine indic_eq_indic ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (h6 _ _ r)⟩
  rw [e]
  exact ⟨(h6 _ _ (hrep _)).symm, hrep _⟩

end loc

theorem existsImp_pred [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    ExistsImpEq (Pred56 c' f') (Pred56 c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [fn15, Pred56, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem tensorProd_pred_eq_pred (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensorProd (Pred56 c f) (Pred56 c' f') =
      Pred56 (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [tensorProd, Pred56, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem aux_eq_gt_pred {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    aux3 (fun i => Pred56 (fun _ => 1) (f i)) =
      Pred56 (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [aux3, Pred56, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem eq_eq_mul (F : Flat) (y : P → Plane) (S : Finset P) : F.g (fun v : S => y v) = mul6 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : mul6 ∅ = 0 := le_antisymm (mul_eq_zero19 0 ▸ mul_le_mul10 (Set.empty_subset _) Bornology.isBounded_singleton)
      (zero_le_mul Bornology.isBounded_empty)
    rw [ImpZeroImp.g, F.impFintypeDecidableEqFintypeImp _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.eq_halfPerimeter, halfPerimeter_eq_mul_range2, Set.image_eq_range]
    rfl

def eq11 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  Pred56 (fun _ : A => 1) fun p l x => indic (p ∈ S → x = l)

omit [DecidableEq P] in
theorem ne_zero_and_eq_smul_allEq {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ eq11 A S = c • allEq S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [eq11, Pred56, allEq]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [eq11, Pred56, one_mul, prod_indic_eq_indic, one_smul, allEq, ← indic_eq_one_zero2]
  rw [Fintype.sum_eq_single (x u) fun l hl => indic_eq_zero fun h => hl (h u hu).symm]
  exact indic_eq_indic ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem ne_zero26 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : eq11 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := ne_zero_and_eq_smul_allEq (A := A) S
  rw [h]
  exact smul_ne_zero hc (allEq_eq_ne_zero S)

theorem defSum_eq_mul_log (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → Plane) :
    F.val (defSumLogStruct (eq11 A S) y) = mul6 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := ne_zero_and_eq_smul_allEq (A := A) S
  rw [h, F.smul hc, F.defSum_allEq_eq_gt, eq_eq_mul]

omit [Fintype P] [DecidableEq P] in
def Eq18 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem equivalence_eq {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (Eq18 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem equivalence_eq_gt_one {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section eq44
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def eq44 : (P → ∀ n, L n) → ℚ := Pred56 (fun _ : ∀ n, L n => 1) fun p l x => indic (Eq18 S p x l)

omit [DecidableEq P] in
theorem eq_aux_eq_gt : eq44 L S = aux3 (X := fun n (_ : P) => L n) fun n => eq11 (L n) (S n) := by
  simp only [eq11, aux_eq_gt_pred, prod_indic_eq_indic, eq44, Eq18]

variable [∀ n, Nonempty (L n)]

theorem ne_zero46 : eq44 L S ≠ 0 := eq_aux_eq_gt L S ▸ aux_ne_zero fun n => ne_zero26 (S n)

theorem defSum_eq_sum_mul (F : Flat) (y : P → Plane) :
    F.val (defSumLogStruct (eq44 L S) y) = ∑ n, mul6 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [eq_aux_eq_gt, F.aux3 _ fun n => ne_zero26 (S n)]
  simp only [defSum_eq_mul_log]

end eq44

end CoreLib.Networks.NSAux2
