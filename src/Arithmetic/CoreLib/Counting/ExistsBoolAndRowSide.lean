module

public import Arithmetic.CoreLib.Counting.OptionFinBool

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : AbbrevTriEq}

def elimEqGtNoneElim (e : Fin (2 ^ l) ≃ BoolCube l) (a : optionFinBool → Term l) :
    Fin (2 ^ l) ⊕ Grid 4 (2 ^ l) ⊕ Bool × Grid (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_eq_sum_term (e : Fin (2 ^ l) ≃ BoolCube l) (f : (Fin (2 ^ l) → F) → GroupRing) :
    ∑ θ, f θ = ∑ θ : Term l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma eq_gt_of_sum (e : Fin (2 ^ l) ≃ BoolCube l) (f : (Fin 4 → Grid (4 + 1) (2 ^ l) → F) → GroupRing) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → Term l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma andSupported_and_andSupported_imp (h : ExistsFinAdd D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (optionFinBool → Term l) → GroupRing) (G : Bool → (Fin 4 → Fin 4 → Term l) → GroupRing),
      (∀ c v, AndSupportedBetweenAdd D j s (A c v)) ∧ (∀ b, AndSupportedBetweenAdd D j s fun a : Fin 4 × Fin 4 → Term l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, Struct6 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, sumFinImpFinImp (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, n746359, x2, cls, zero, fn103⟩ := h
  let e : Fin (2 ^ l) ≃ BoolCube l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → Term l) → Fin 4 × Grid 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (elimEqGtNoneElim e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => n746359 ..⟩,
    fun b => ⟨eq_gt_eq_gt11 (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(fn103 _).f670928 (some b), x2 ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => elimEqGtNoneElim e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact Unary.aux45 _)
  · simpa [elimEqGtNoneElim] using zero c v _ k b (q, e.symm i) hq
  · convert fn103 (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [elimSumFin, Option.elim_none, sumFinImpFinImp, sum_eq_sum_term e, eq_gt_of_sum e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def Pred33 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_option_bool_fin (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, Pred33 hi p.2} = card (Fin (elimEqGtEqCond hi (.inl hi))) := by
  unfold Pred33
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [elimEqGtEqCond]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [elimEqGtEqCond]

lemma andSupported_add_mul_and (h : ExistsFinAdd D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (optionFinBool → Term l) → GroupRing) (G : Bool → (Fin 4 → Fin 4 → Term l) → GroupRing),
      (∀ hi v, AndSupportedBetweenAdd D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, AndSupportedBetweenAdd D j s fun a : Fin 4 × Fin 4 → Term l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ Pred33 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, Struct6 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (sumFinImpFinImp (B false) x + sumFinImpFinImp (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, fn103⟩ := andSupported_and_andSupported_imp h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (AndSupportedBetweenAdd.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [Pred33, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : sumFinImpFinImp (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, sumFinImpFinImp (A c.castSucc) x := by
      simp only [sumFinImpFinImp]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => prod_sum_eq_sum _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert fn103 x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem existsBool_and_row_side (h : ExistsFinAdd D j p 4 (2 ^ l) s) :
    ∃ A : rowBoolImp (Term l), ExistsBoolImp D j p A ∧ ∀ row st side, AndSupportedBetweenAdd D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, fn103⟩ := andSupported_add_mul_and h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => Imp8.zero3 (hB hi) (Pred33 hi) (zero hi) (card_option_bool_fin hi)
  have eqGt15 : ∀ row st, Imp8 D j (1000 * (s + 2 ^ l)) row (Fin (elimEqGtEqCond row st))
      (Sum.elim (fun hi => sumFinImpFinImp (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : elimEqGtEqCond hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (Imp8.imp_add_mul_pow (good hi).eq44 (by simp [elimEqGtEqCond, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (Imp8.imp_add_mul_pow (hG b) (by simp [elimEqGtEqCond])).mono (by omega)
  choose A h1 h2 using eqGt15
  exact ⟨A, ⟨Sum.elim (fun hi => sumFinImpFinImp (B hi)) G, fn103, h2⟩, h1⟩

end
end CoreLib.Counting.NSAux
