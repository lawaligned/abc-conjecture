module
public import Support.NSAux.BoolCube
public import Support.NSAux.Cone.IsCompactMemAbsOne

@[expose] public section

namespace NSAux31
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma ExistsImpEq.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : ExistsImpEq S T) (h' : ExistsImpEq T R) : ExistsImpEq S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma ExistsImpEq.aux36 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : ExistsImpEq S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, fn94⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [fn94]), zero_mul]

omit [Fintype X] in
lemma ExistsImpEq.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : ExistsImpEq S T :=
  ExistsImpEq.aux36 (fun _ _ => 1) g (by simpa using h)

lemma ExistsImpEq.aux37 (S : (V → X) → K) : ExistsImpEq S S := ExistsImpEq.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma ExistsImpEq.loc2 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : ExistsImpEq S T :=
  ExistsImpEq.aux36 (fun v x => if v = o then a x else 1) g (by simpa using h)

def tensorProd (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma ExistsImpEq.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : ExistsImpEq S T) (h' : ExistsImpEq S' T') : ExistsImpEq (tensorProd S S') (tensorProd T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [tensorProd, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def eqGt18 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma ExistsImpEq.existsImp_eq_gt_sum_mul_eqGt (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    ExistsImpEq (fun z : V → Y => ∑ t, a (z o) t * G t z) (eqGt18 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra h6
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul h6) v (mem_univ v)
    by_cases fn94 : v = o
    · subst fn94; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ fn94 => by simp [fn94]) (by simp)]
    simp [eqGt18]

lemma ExistsImpEq.existsImp_eqGt2 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : ExistsImpEq S (eqGt18 o G) := by
  rw [funext h]; exact ExistsImpEq.existsImp_eq_gt_sum_mul_eqGt o a G

open Classical in
noncomputable def indic (p : Prop) : K := if p then 1 else 0
lemma indic_eq_one_prj (p : Prop) [Decidable p] : (indic p : K) = if p then 1 else 0 := by
  unfold indic; congr
@[simp] lemma indic_true_eq_one : (indic True : K) = 1 := by simp [indic]
@[simp] lemma indic_false_eq_zero : (indic False : K) = 0 := by simp [indic]
lemma indic_mul_indic_eq_indic_and (p q : Prop) : (indic p * indic q : K) = indic (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_indic_eq_indic (p : X → Prop) : (∏ i, indic (p i) : K) = indic (∀ i, p i) := by
  classical
  simp only [indic_eq_one_prj, prod_boole]; congr 1; simp
@[simp] lemma sum_indic_eq_indic (a : X) (f : X → K) : ∑ i, indic (a = i) * f i = f a := by
  classical simp [indic_eq_one_prj]
@[simp] lemma sum_indic_eq_mul_eq2 (a : X) (f : X → K) : ∑ i, indic (i = a) * f i = f a := by
  classical simp [indic_eq_one_prj]

structure FinFintypeImpAttributeFin (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] FinFintypeImpAttributeFin.fin
abbrev mulFinFintypeEq (f : (V → X) → K) : FinFintypeImpAttributeFin K V := ⟨X, f⟩
instance : Mul (FinFintypeImpAttributeFin K V) := ⟨fun S T => mulFinFintypeEq (tensorProd S.f T.f)⟩
instance : One (FinFintypeImpAttributeFin K V) := ⟨mulFinFintypeEq fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => ExistsImpEq (FinFintypeImpAttributeFin.f S) (FinFintypeImpAttributeFin.f T)

structure MonoImpLe (ψ : FinFintypeImpAttributeFin K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (mulFinFintypeEq (F + G)) ≤ ψ (mulFinFintypeEq F) + ψ (mulFinFintypeEq G)
  zero : ∀ (X : Type) [Fintype X], ψ (mulFinFintypeEq (0 : (V → X) → K)) = 0

variable {ψ φ : FinFintypeImpAttributeFin K V → ℝ}

lemma MonoImpLe.eq52 (h : MonoImpLe ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : ExistsImpEq S T) :
    ψ (mulFinFintypeEq S) ≤ ψ (mulFinFintypeEq T) := h.mono _ _ H
lemma MonoImpLe.aux36 (h : MonoImpLe ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (mulFinFintypeEq S) ≤ ψ (mulFinFintypeEq T) := h.eq52 (ExistsImpEq.sub' g H)

lemma MonoImpLe.aux16 (h : MonoImpLe ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (mulFinFintypeEq (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (mulFinFintypeEq (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma MonoImpLe.sum_le7 (h : MonoImpLe ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (mulFinFintypeEq (F i)) ≤ b) :
    ψ (mulFinFintypeEq G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.aux16 _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma MonoImpLe.zero_le29 (h : MonoImpLe ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (ExistsImpEq.loc2 default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma existsImp_eq_gt_eq (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    ExistsImpEq (fun x => if x = y then F y else 0) T := by
  refine ExistsImpEq.aux36 (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma MonoImpLe.field34 (h : MonoImpLe ψ) (T : FinFintypeImpAttributeFin K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.sum_le7 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert existsImp_eq_gt_eq T.f y (1 : FinFintypeImpAttributeFin K V).f (fun _ => ()) one_ne_zero

lemma cone_finFintype_eq_gt : Cone (fun T : FinFintypeImpAttributeFin K V => (Fintype.card (V → T.X) : ℝ)) {ψ | MonoImpLe ψ} where
  closed := by
    have : {ψ : FinFintypeImpAttributeFin K V → ℝ | MonoImpLe ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : FinFintypeImpAttributeFin K V) (G), {ψ | ψ (mulFinFintypeEq (S.f + G)) ≤ ψ S + ψ (mulFinFintypeEq G)}) ∩
        ⋂ (S : FinFintypeImpAttributeFin K V), {ψ | ψ (mulFinFintypeEq (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (mulFinFintypeEq F) G, fun X _ => h.2 (mulFinFintypeEq (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((ExistsImpEq.aux37 _).mul h),
    fun X _ F G => by
      have : tensorProd S.f (F + G) = tensorProd S.f F + tensorProd S.f G := funext fun z => by simp [tensorProd, mul_add]
      show f (mulFinFintypeEq (tensorProd S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : tensorProd S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [tensorProd]
      show f (mulFinFintypeEq (tensorProd S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (ExistsImpEq.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (ExistsImpEq.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (ExistsImpEq.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  field34 f hf U := ⟨hf.zero_le29 U, hf.field34 U⟩

structure Struct14 (φ : FinFintypeImpAttributeFin K V → ℝ) : Prop extends MonoImpLe φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem MonoImpLe.fn287 (h : MonoImpLe ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × FinFintypeImpAttributeFin K V × ℝ × FinFintypeImpAttributeFin K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, Struct14 φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, h6⟩ := (cone_finFintype_eq_gt.zero3 R).eq6 (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, h6⟩, fun r hr => by simpa [h6, g1] using hg.2 r hr 1⟩

lemma Struct14.mul' (h : Struct14 φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (mulFinFintypeEq (tensorProd S T)) = φ (mulFinFintypeEq S) * φ (mulFinFintypeEq T) := h.mul (mulFinFintypeEq S) (mulFinFintypeEq T)

lemma Struct14.one_le15 (h : Struct14 φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (mulFinFintypeEq T) := by
  rw [← h.one]
  exact h.mono _ _ (ExistsImpEq.loc2 default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma Struct14.mulFin_imp_eq_gt (h : Struct14 φ) (o : V) (a : X → K) : φ (mulFinFintypeEq fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (ExistsImpEq.loc2 o a (fun _ _ => ()) fun x => (mul_one _).symm)

def powerOf (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma Struct14.pow (h : Struct14 φ) (T : (V → X) → K) (n : ℕ) : φ (mulFinFintypeEq (powerOf n T)) = φ (mulFinFintypeEq T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.mulFin_imp_eq_gt default fun _ => 1) (h.one_le15 _ default (by simp [powerOf]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (ExistsImpEq.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (ExistsImpEq.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [powerOf, tensorProd, Fin.prod_univ_succ, Fin.tail]

end NSAux31
