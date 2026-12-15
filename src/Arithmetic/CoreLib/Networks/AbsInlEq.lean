module

public import Arithmetic.CoreLib.Networks.NotExistsMemInr

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : FintypeDecidableEqFintypeDecidableEqFintype B}

def absInlEq24 (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → fn206 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => indic (x = h.1 v)
  | .inr q, h, x => indic (q.isLeft → x.2 = h.2.2 (fn180 D q)) * indic (hz q → x.1 = h.2.1 (fn180 D q))

def fn175 (T₀ : fn2 B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, fn206 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  Pred56 (fun h => T₀ h.2.1 h.2.2 h.1) (absInlEq24 hz)

variable (T₀ : fn2 B Z₀ W₀ V X₀)

theorem indic_inr_inl_eq (x : ∀ p, fn206 X₀ (fun _ : Q D => Z₀ × W₀) p) : fn175 T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, indic (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [fn175, Pred56, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), absInlEq24, ← indic_and_eq_indic_mul_indic, prod_indic_eq_indic, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact indic_eq_indic ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, fn94⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indic_eq_zero fn94.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem inr_eq_of_sumImp (x : ∀ p, fn206 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.sumImpSum D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, indic (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [fn2.sumImpSum, indic, ite_mul, one_mul, zero_mul]

def eq48 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, fn206 Y (fun _ => M) p') → fn206 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.fn267 D.fn267) q))

theorem existsImp_push_map_inl : ExistsImpEq (push (Sum.map id Sum.inl) (T₀.sumImpSum D.node)) (fn175 (D := D) T₀ fun _ => True) := by
  refine ExistsImpEq.trans (T := fn175 T₀ fun q => q.isLeft)
    (ExistsImpEq.sub' eq48 fun z => by rw [indic_inr_inl_eq, push, inr_eq_of_sumImp]; rfl) ?_
  refine existsImp_pred (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.loc7 id fun _ _ _ => rfl
  · exact Loc.loc7 id fun _ _ _ => by simp [absInlEq24]
  · exact Loc.aux16 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [absInlEq24] using (sum_indic_eq_mul_eq (h.2.1 (fn180 D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem sumImp_node_ne_zero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.sumImpSum D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [inr_eq_of_sumImp, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (indic_eq_zero fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (indic_eq_zero fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : Imp5 D Z W) (T : fn2 B Z W V X)

def absInlEq30 : ∀ p, (∀ v, X v) × ImpAbbrevAbbrevAux t → fn206 X (fun _ : Q D => AbbrevAuxEq t × Aux t) p → ℚ
  | .inl v, h, x => indic (x = h.1 v)
  | .inr q, h, x => eq22 t (ExistsMemElimEq univ q) q (aux15 t q h.2) x.1 x.2

def actOn : (∀ p, fn206 X (fun _ : Q D => AbbrevAuxEq t × Aux t) p) → ℚ := Pred56 (fun h => eqGtEqGtVariable t T h.2.1 h.1) (absInlEq30 t)

def absInlEq18 : ∀ p, fn206 X t.eqGtEqGtDef p → fn206 X (fun _ : Q D => AbbrevAuxEq t × Aux t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (Aux t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem existsMem_univ_inl_eq (a : D.A) (l l' : t.fn297) (m : t.field97) (o : Aux t) :
    eq22 t (ExistsMemElimEq univ (.inl a)) (.inl a) (l, m) (l', m) o = indic (D.impOption a = none → l' = l) := by
  cases h : D.impOption a with
  | none => rw [eq_indic_eq2 t (by simp [ExistsMemElimEq, elimEqGtSomeEq, h])]; simp
  | some i => rw [eq_post t ⟨i, mem_univ i, h⟩]; simp [post]

theorem impEq_eq_eq (x : ∀ p, fn206 X t.eqGtEqGtDef p) : t.impEqNoneSum T x = actOn t T fun p => absInlEq18 t p (x p) := by
  rw [actOn, Pred56, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, Imp5.impEqNoneSum]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, absInlEq30, absInlEq18, existsMem_univ_inl_eq, eq_post t (existsMem_inr_inl_iff.2 (mem_univ _)),
        eq_indic_eq2 t not_existsMem_inr, prod_indic_eq_indic, post, aux15, Function.update_self, prod_const_one, indic_true_eq_one, eqGtEqGtVariable]
      split_ifs with hx
      · rw [indic_eq_one hx]
        ring
      · rw [indic_eq_zero hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (eq_indic_eq2 t not_existsMem_inr ..).trans (indic_eq_zero fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, fn94⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indic_eq_zero fn94.symm))

theorem existsImp_impEq_actOn : ExistsImpEq (t.impEqNoneSum T) (actOn t T) := ExistsImpEq.sub' (absInlEq18 t) (impEq_eq_eq t T)

end CoreLib.Networks.NSAux2
