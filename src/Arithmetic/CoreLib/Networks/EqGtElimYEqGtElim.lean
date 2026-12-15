module

public import Arithmetic.CoreLib.Networks.ImpFintypeDecidableEq
public import Arithmetic.CoreLib.Networks.SumMulSection

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def fn43 (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, fn206 X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem inl_eq2 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : fn43 a b (.inl v) = a v := rfl
@[simp] theorem inr_eq (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : fn43 a b (.inr v) = b v := rfl

def eqGt2 (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, fn206 X X' p where
  toFun a := fn43 a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_eq_sum5 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, fn206 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (fn43 a b) := by
  rw [← (eqGt2 X X').sum_comp, Fintype.sum_prod_type]; rfl

def fn169 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, fn206 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def eqGtOne2 (S : fn2 B Z W V X) (T : fn2 B Z' W' V' X') : fn2 B (Z × Z') (W × W') (V ⊕ V') (fn206 X X') :=
  fun z w => fn169 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem ne_zero_iff_exists {T : fn2 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem ne_zero21 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : fn169 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fn43 a b, mul_ne_zero ha hb⟩

theorem eqGt_ne_zero2 {S : fn2 B Z W V X} {T : fn2 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : eqGtOne2 S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := ne_zero_iff_exists.1 hS
  obtain ⟨z', w', b, hb⟩ := ne_zero_iff_exists.1 hT
  exact ne_zero_iff_exists.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fn43 a b, mul_ne_zero ha hb⟩

theorem defTensor_ne_zero_iff {T : (∀ v, X v) → ℚ} : fn2.defTensorProdEq B T ≠ 0 ↔ T ≠ 0 := by
  rw [ne_zero_iff_exists, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem defTensor_zero_imp_eq : fn2.defTensorProdEq B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def sumImpEq (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : fn2 B Z W V X) :
    fn2 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem sumImp_pred (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : fn2 B Z W V X) :
    (sumImpEq f κ c T).Pred28 T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem pred_iff {S : fn2 B Z'' W' V X} {T : fn2 B Z W V X} : S.Pred28 T ↔ ∃ f κ c, S = sumImpEq f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ sumImp_pred f κ c T⟩

omit [Fintype Z''] in
theorem sumImp_eq_sumImp_eq (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : fn2 B Z W V X) :
    sumImpEq f' κ' c' (sumImpEq f κ c T) = sumImpEq (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext x2 w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [sumImpEq, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem sumImp_eq_gt_symm (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : fn2 B Z W V X) (z w x) :
    sumImpEq (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [sumImpEq, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem sumImp_add_eq_sumImp (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : fn2 B Z W V X) :
    sumImpEq f κ c (S + T) = sumImpEq f κ c S + sumImpEq f κ c T := by
  funext z w x
  simp only [sumImpEq, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem sumImp_zero_eq_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    sumImpEq f κ c (0 : fn2 B Z W V X) = 0 := by
  funext z w x; simp [sumImpEq]

theorem sumImp_eq_defTensor_eq (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : fn2 B Z W V X) :
    sumImpEq f κ c T = fn2.defTensorProdEq B (T.fn39 (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [sumImpEq, fn2.defTensorProdEq, fn2.fn39]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def sumMulOmitFintype (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : fn2 B Z W V X) : fn2 B Z W V'' X'' := fun z w => sumMulSection K (T z w)

omit [Fintype Z''] in
theorem sumImp_sumMul_eq_sumMul (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : fn2 B Z W V X) :
    sumImpEq f κ c (sumMulOmitFintype K T) = sumMulOmitFintype K (sumImpEq f κ c T) := by
  funext z w x
  simp only [sumImpEq, sumMulOmitFintype, sumMulSection, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def Eq16 (S : fn2 B Z'' W' V'' X'') (y' : V'' → P) (T : fn2 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = sumMulOmitFintype K (sumImpEq f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem sumMul_zero_eq_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : sumMulOmitFintype K (0 : fn2 B Z W V X) = 0 :=
  funext fun _ => funext fun _ => sumMul_zero_imp_eq K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem sumMul_add_eq_sumMul_add_sumMul (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : fn2 B Z W V X) :
    sumMulOmitFintype K (S + T) = sumMulOmitFintype K S + sumMulOmitFintype K T :=
  funext fun _ => funext fun _ => sumMul_add_eq_sumMul K _ _

omit [Fintype Z''] in
theorem eqGt_sumImp_eq_sumImp {U : fn2 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : fn2 B Z W V X) : eqGtOne2 U (sumImpEq f κ c T) = sumImpEq (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (eqGtOne2 U T) := by
  classical
  funext z w x
  simp only [eqGtOne2, fn169, sumImpEq, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem sumMul_eq_sumMul_x'' (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    fn169 U (sumMulSection K T) = sumMulSection (fun (a : ∀ p, fn206 X' X'' p) (b : ∀ p, fn206 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (fn169 U T) := by
  funext a
  simp only [fn169, sumMulSection, sum_eq_sum5, inl_eq2, inr_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace Eq16
variable {S : fn2 B Z'' W'' V'' X''} {T : fn2 B Z W V X} {U : fn2 B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem trivObj : Eq16 (0 : fn2 B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem ne_zero14 (h : Eq16 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, sumImp_zero_eq_zero, sumMul_zero_eq_zero])

theorem trans (h : Eq16 S y'' T y) (h' : Eq16 T y U y') : Eq16 S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.ne_zero14 h0
  obtain ⟨-, -, x₀, -⟩ := ne_zero_iff_exists.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [sumImp_sumMul_eq_sumMul, sumImp_eq_sumImp_eq]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => sumMul_eq_sumMul_eq ..⟩

theorem y''2 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      sumMulSection K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : Eq16 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, sumMulOmitFintype, sumMulSection, sumImp_eq_gt_symm, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem aux40 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : Eq3 y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : Eq16 S y'' T y := by
  classical
  refine y''2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, sumMulSection]

theorem sumMul_y'' {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : Eq16 (sumMulOmitFintype K T) y'' T y :=
  y''2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [sumMulOmitFintype]

theorem aux282 {S : fn2 B Z'' W'' V X} (h : S.Pred28 T) : Eq16 S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := pred_iff.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [sumMulOmitFintype, sumMulSection]

theorem aux280 {Y : V → Type} {S : fn2 B Z W V Y} (h : S.ExistsImpEq T) : Eq16 S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = sumMulOmitFintype (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ sumMul_y'' (Loc.aux230 y L)

theorem defTensor4 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : CoreLib.ExistsImpEq S T) :
    Eq16 (fn2.defTensorProdEq B S) y (fn2.defTensorProdEq B T) y :=
  let ⟨L, h⟩ := h; aux280 ⟨L, fun _ _ => h⟩

theorem fn39 (u : B → Z → W) (θ : B → Z → ℚ) : Eq16 (fn2.defTensorProdEq B (T.fn39 u θ)) y T y :=
  aux282 (pred_iff.2 ⟨_, _, _, (sumImp_eq_defTensor_eq (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem eq_add_and_y'' {T' : fn2 B Z W V X} (h : Eq16 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ Eq16 R y'' T y ∧ Eq16 R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, trivObj, trivObj⟩
  · exact ⟨_, _, by rw [sumImp_add_eq_sumImp, sumMul_add_eq_sumMul_add_sumMul], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem eq_sum {ι : Type} (s : Finset ι) {T : ι → fn2 B Z W V X} (h : Eq16 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → fn2 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, Eq16 (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => trivObj⟩
  refine ⟨fun i => sumMulOmitFintype K (sumImpEq f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [sumImp_zero_eq_zero, sumMul_zero_eq_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, sumImp_add_eq_sumImp, sumMul_add_eq_sumMul_add_sumMul, ih]

theorem eqGt_elim_y''_eqGt (h : Eq16 S y'' T y) : Eq16 (eqGtOne2 U S) (Sum.elim y' y'') (eqGtOne2 U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [eqGtOne2, fn169])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), Eq3 (Sum.elim y' w) y'
      fun (a : ∀ p, fn206 X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), Eq3 (Sum.elim y' w) w
      fun (a : ∀ p, fn206 X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).loc_eq_gt (l y) (l y'')).mul
    (hK.loc_eq_gt (r y) (r y'')), Eq.trans ?_ (congrArg _ (eqGt_sumImp_eq_sumImp f κ c T))⟩
  funext z w
  exact sumMul_eq_sumMul_x'' ..

theorem eqGt_elim_eqGt_elim : Eq16 (eqGtOne2 T U) (Sum.elim y y') (eqGtOne2 U T) (Sum.elim y' y) :=
  aux40 (.prodComm ..) Prod.swap (g := fun a => fn43 (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem eqGt_elim_y''_eqGt_elim [Fintype W'] (h : Eq16 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : Eq16 (eqGtOne2 S U) (Sum.elim y'' y') (eqGtOne2 T U) (Sum.elim y y') :=
  eqGt_elim_eqGt_elim.trans (h.eqGt_elim_y''_eqGt.trans eqGt_elim_eqGt_elim)

end Eq16

end CoreLib.Networks.NSEq3
