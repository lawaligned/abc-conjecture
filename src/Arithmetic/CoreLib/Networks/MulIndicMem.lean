module

public import Arithmetic.CoreLib.Networks.NotExistsMemInr
public import Arithmetic.CoreLib.Networks.DefSumEqGtIndicMemMulLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : FintypeDecidableEqFintypeDecidableEqFintype B} (t : Imp5 D Z W) (T : fn2 B Z W V X) (T₀ : fn2 B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev Pred67 : Type := W₀ × (Z₀ → t.fn297) × Option Z₀

def eqTrueSome (D : FintypeDecidableEqFintypeDecidableEqFintype B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def univEqTrue (b : B) : Finset (Pred67 Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def tensorProdMemAndNode : (∀ p, fn206 (fun v => X v × X₀ v) (fun _ : D.A => Pred67 Z₀ W₀ t) p) → ℚ :=
  ((T.tensorProd T₀).memAndInr D.node (univEqTrue Z₀ W₀ t)).fn39 (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * indic (z.1.2 ∈ s b) * indic (z.2.2.2 = eqTrueSome D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev ImpDefPred : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.fn297)

def fn158 (h : ImpDefPred Z₀ W₀ X X₀ t) (b : B) : Pred67 Z₀ W₀ t := (h.1.2.2 b, h.2 b, eqTrueSome D b (h.1.2.1 b))

def indicOneMem (h : ImpDefPred Z₀ W₀ X X₀ t) : ℚ :=
  indic (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    eqGtEqGtVariable t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def absInlEq26 : ∀ p, ImpDefPred Z₀ W₀ X X₀ t → fn206 (fun v => X v × X₀ v) (fun _ : Q D => Pred67 Z₀ W₀ t) p → ℚ
  | .inl v, h, x => indic (x = h.1.1 v)
  | .inr q, h, x => indic (q.isLeft → x = fn158 t h (fn180 D q))

def absInlEq8 {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    fn206 Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → fn206 Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem memAnd_eq_indic_mem {A M : Type} (node : A → B) (arg65 : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, fn206 X (fun _ : A => M) p) : T.memAndInr node arg65 z w x =
      indic ((∀ b, (z b).2 ∈ arg65 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [fn2.memAndInr, indic, ite_mul, one_mul, zero_mul]
  congr

theorem pred_indicOne_absInl_eq (x : ∀ p, fn206 (fun v => X v × X₀ v) (fun _ : Q D => Pred67 Z₀ W₀ t) p) :
    Pred56 (indicOneMem t T T₀ s) (absInlEq26 t) x = tensorProdMemAndNode t T T₀ s fun p => absInlEq8 p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.fn297) × (B → Z) → B → (Z × Z₀) × Pred67 Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, eqTrueSome D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [tensorProdMemAndNode, fn2.fn39, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [Pred56, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun oneEqAndAddOne _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (oneEqAndAddOne.2 b, l b, eqTrueSome D b (oneEqAndAddOne.1 b)) ∈ univEqTrue Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [univEqTrue, eqTrueSome, hb]
      simp only [indicOneMem, eqGtEqGtVariable, fn2.fn39, Fintype.prod_sum_type, absInlEq26, prod_indic_eq_indic, e, memAnd_eq_indic_mem, fn2.tensorProd, tensorProd,
        absInlEq8, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = fn158 t ((fun v => x (.inl v), oneEqAndAddOne), l) (fn180 D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [indic_eq_indic key]
      simp only [fn158, fn180, Sum.elim_inl, implies_true, indic_true_eq_one]
      ring
    · obtain ⟨v, fn94⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indic_eq_zero fn94.symm))
  · have : ∃ b, (z b).2.2.2 ≠ eqTrueSome D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [indic_eq_zero hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_univEq_card_le {b : B} (hb : ¬D.pt b = true) : Real.log (univEqTrue Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.fn297) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.fn297) := by
    have := Real.log_natCast_nonneg (Fintype.card t.fn297)
    positivity
  simp only [univEqTrue, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def absInlEqGtNone {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, fn206 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def mulIndicMem (p : V ⊕ Q D) (h : ImpDefPred Z₀ W₀ X X₀ t)
    (x : fn206 (fun v => X v × X₀ v) (fun _ : Q D => Pred67 Z₀ W₀ t) p) : ℚ :=
  absInlEq26 t p h x * indic (∀ b, p ∈ absExistsEqInrAnd V (fun q => fn180 D q = b) → absInlEqGtNone p x = some (fn158 t h b))

def eqGtEqGt3 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.field97) → ℚ :=
  eq44 (fun _ : D.J => Z₀ → t.field97) fun j => absExistsEqInrAnd V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def eqOneEqGtOne : ImpImp Z₀ W₀ X X₀ t ≃ ImpDefPred Z₀ W₀ X X₀ t × (D.J → Z₀ → t.field97) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem existsImp_predAbs_empty_tensorProd : ExistsImpEq (predAbsInlPred t T T₀ s ∅) (tensorProd (Pred56 (indicOneMem t T T₀ s) (mulIndicMem t)) (eqGtEqGt3 t Z₀ V)) := by
  rw [predAbsInlPred, eqGtEqGt3, eq44, tensorProd_pred_eq_pred]
  refine existsImp_pred (eqOneEqGtOne t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc7 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [absInlEqGtIndic, mulIndicMem, absInlEq26, Eq18, eqOneEqGtOne]
  refine Loc.loc6 (equivalence_eq_gt_one eq_equivalence (equivalence_eq
      (fun j => absExistsEqInrAnd V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (fn158 t (eqOneEqGtOne t h).1 (fn180 D q), (eqOneEqGtOne t h).2))
    (fun (y : Pred67 Z₀ W₀ t × (D.J → Z₀ → t.field97)) (x : Omega Z₀ W₀ t) => indic (q.isLeft → x.1.2 = y.1.1) *
      indic (Pred57 ∅ q → some x.1.1 = y.1.2.2) *
        indic (x.2.1 = fun ι => aux15 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [aux15, show m j = m' j from hm j (by simp)]
    · simp only [aux15, show m j = m' j from hm j (by simp)]
  · rw [indic_and_eq_indic_mul_indic, mulIndicMem, absInlEq26, ← indic_and_eq_indic_mul_indic]
    congr 1
    refine indic_eq_indic ⟨fun k => Option.some.inj (k.2 _ (inr_mem_absExists_iff.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inr_mem_absExists_iff.1 hb ▸ congrArg some k
  · simp only [absInlEqGtIndic, gen, eq_indic_eq t (not_existsMem_empty q)]
    congr 2
    · refine indic_eq_indic (forall_congr' fun hq => ?_)
      have h6 : D.pt (fn180 D q) = true := (hq.resolve_left (not_existsMem_empty q)).2
      simp [fn158, eqTrueSome, eqOneEqGtOne, h6]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.And3 ε γ₀) (F : Flat) (y : V → Plane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem nonempty8 (b : B) : (absExistsEqInrAnd V fun q : Q D => q.isLeft ∧ fn180 D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.field49 b
  ⟨.inr (.inl a), inr_mem_absExists_iff.2 ⟨rfl, ha⟩⟩

theorem field102 [Fintype W] (hΦ : FintypeImpFinsetImpMemAnd F.toImpZeroImp (T.tensorProd T₀) y D.node D.pos Φ fun b => mul6 (D.absEqNodePos b))
    (h0 : predAbsInlPred t T T₀ s ∅ ≠ 0) : F.val (defSumLogStruct (predAbsInlPred t T T₀ s ∅) (D.elimPosElimEqGt y)) ≤
      Φ + (∑ b, mul6 (D.absEqNodePos b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.aux32 b := by
  have hsub : ∀ b, (absExistsEqInrAnd V fun q : Q D => q.isLeft ∧ fn180 D q = b) ⊆ absExistsEqInrAnd V fun q => fn180 D q = b :=
    fun b => absExists_subset_absExists2 fun _ h => h.2
  have h6 : ∀ b, ∀ u ∈ absExistsEqInrAnd V fun q : Q D => q.isLeft ∧ fn180 D q = b, ∀ (h : ImpDefPred Z₀ W₀ X X₀ t) x,
      absInlEq26 t u h x ≠ 0 → absInlEqGtNone u x = some (fn158 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_absExists v)
    · obtain ⟨hq, rfl⟩ := inr_mem_absExists_iff.1 hu
      exact congrArg some (aux303 hx hq)
  have hres := existsImp_predAbs_empty_tensorProd t T T₀ s
  have h1 : Pred56 (indicOneMem t T T₀ s) (mulIndicMem t) ≠ 0 := fun h =>
    hres.ne_zero14 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : tensorProdMemAndNode t T T₀ s ≠ 0 := fun h => pred_ne_zero (nonempty8 hD) hsub h6 h1
    (funext fun x => by rw [pred_indicOne_absInl_eq, h]; rfl)
  have v1 : F.val (defSumLogStruct (tensorProdMemAndNode t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.defSum_le_defSum_comp (Sum.map id Sum.inl) (Pred56 (indicOneMem t T T₀ s) (absInlEq26 t)) (tensorProdMemAndNode t T T₀ s) (fun _ _ => 1)
    absInlEq8 (fun x => by rw [pred_indicOne_absInl_eq, prod_const_one, one_mul]) (D.elimPosElimEqGt y)
  rw [show D.elimPosElimEqGt y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, mul6 (D.absEqNodePos b) * Real.log (univEqTrue Z₀ W₀ t b).card ≤ ∑ b, mul6 (D.absEqNodePos b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.fn297)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.eqTrueImp b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_univEq_card_le t hb) (zero_le_mul (isBounded_absEq b))
  have h8 := defSum_pred_eq_gt F (D.elimPosElimEqGt y) (indicOneMem t T T₀ s) (fun _ => absInlEqGtNone) (fun b h => some (fn158 t h b))
    (nonempty8 hD) hsub h6
  simp only [elimPos_absExists_finset_eq, elimPos_abs_isLeft_and] at h8
  have x2 := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (mul_elimPos_abs_le (r := fun q => fn180 D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (Pred67 Z₀ W₀ t))))
  have v6 : F.val (defSumLogStruct (eqGtEqGt3 t Z₀ V) (D.elimPosElimEqGt y)) =
      Fintype.card Z₀ * ∑ j, D.fn115 j * Real.log (Fintype.card t.field97) := by
    simp only [eqGtEqGt3, defSum_eq_sum_mul, elimPos_absExists_finset_eq, mul_elimPos_abs_eq, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have h9 : F.val (defSumLogStruct (predAbsInlPred t T T₀ s ∅) (D.elimPosElimEqGt y)) ≤ _ := (F.eq52 hres _).trans (F.le_add14 ..)
  change F.val (defSumLogStruct (Pred56 (indicOneMem t T T₀ s) (mulIndicMem t)) _) ≤ _ at h8
  simp only [← sum_mul] at v3
  simp only [sum_aux_eq_sum, ← sum_mul] at v6 ⊢
  linarith

end CoreLib.Networks.NSAux2
