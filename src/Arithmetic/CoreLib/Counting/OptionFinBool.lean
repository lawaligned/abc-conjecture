module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp
public import Arithmetic.CoreLib.Counting.Lemmas3
public import Arithmetic.CoreLib.Counting.AndSupportedBetweenAdd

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

section
variable {V K : Type} [CommRing K]

def trueCondFalse (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_eq_prod_condOne (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (condOneCond row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, condOneCond] <;> ring

def fn91 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma condZero_condOne_eq (row sd b c : Bool) (cut int : Bool → V) :
    fn91 row cut int (condZeroOne (condOneCond row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_eq_sum_cut [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (fn91 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => fn91 row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (condZeroOne (condOneCond row false !t) !row),
    fun sd => u (condZeroOne (condOneCond row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [condZero_condOne_eq]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma none_eq_gt_some {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma eq_gt_oneVars_elim {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (f3 : O → Prop)
    (h : card {o // f3 o} = card M) : ∃ oneVarsVariable : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ f3 o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (oneVarsVariable o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : f3 o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : f3 o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra h6
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : f3 o
    · simp [c]
    · simp [c, hf z h6 o c]

lemma prod_sum_eq_sum {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have eq_gt_aux_sumMul : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (eq_gt_aux_sumMul c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => eq_gt_aux_sumMul c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → Term l) → GroupRing}

def Imp8 (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → Term l) → GroupRing) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → Term l) → GroupRing, (∀ sd, AndSupportedBetweenAdd D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (condOneCond row sd p.1) p.2) θ)

lemma Imp8.mono {s' : ℕ} (h : Imp8 D j s row M ψ) (hs : s ≤ s') : Imp8 D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma Imp8.eq44 (h : Imp8 D j s row M ψ) :
    AndSupportedBetweenAdd D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → Term l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (condOneCond row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact ExistsOptionEq.aux45 _)
  exact ((AndSupportedBetweenAdd.aux5 side).aux16.mono (by simp)).congr fun a => h2 _

lemma Imp8.imp_add_mul_pow (h : AndSupportedBetweenAdd D j s fun a : Fin 4 × Fin 4 → Term l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    Imp8 D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    trueCondFalse row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (indic (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => ExistsOptionEq.aux45 _).mono (by omega)
    · exact (AndSupportedBetweenAdd.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_indic_eq_mul_eq2]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, trueCondFalse, condOneCond]

abbrev optionFinBool := Option (Fin 4 ⊕ Bool × Fin 5)
def fn219 {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : optionFinBool → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def sumFinImpFinImp (B : Fin 4 → (optionFinBool → Term l) → GroupRing) (x : Fin 4 → Fin 4 → Term l) : GroupRing :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → Term l, ∏ v, B v (fn219 θ (x v) fun c => u (condZeroOne v c))

def sumFinImpTermProd (B : Fin 4 → (optionFinBool → Term l) → GroupRing) (row sd : Bool) (x : Bool × Fin 4 → Term l)
    (z : Option (Bool × Fin 5) → Term l) : GroupRing :=
  ∑ i : Fin 5 → Term l, ∏ b, B (condOneCond row sd b)
    (fn219 (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (optionFinBool → Term l) → GroupRing}

omit [Val] in
lemma sumFin_eq_sum_prod (row : Bool) (x : Fin 4 → Fin 4 → Term l) :
    sumFinImpFinImp B x = ∑ z, ∏ sd, sumFinImpTermProd B row sd (fun p => x (condOneCond row sd p.1) p.2) z := by
  simp only [sumFinImpFinImp, sum_eq_sum_cut row, prod_eq_prod_condOne row, condZero_condOne_eq]
  exact (none_eq_gt_some _).trans (sum_congr rfl fun z _ => sum_prod_eq_prod fun sd (i : Fin 5 → Term l) =>
    ∏ b, B (condOneCond row sd b) (fn219 (z none) (x (condOneCond row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma term_eq_gt_sumFin (hB : ∀ v, AndSupportedBetweenAdd D j s (B v)) (oneVarsVariable : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    AndSupportedBetweenAdd D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → Term l =>
      sumFinImpTermProd B row sd (fun p => a (.inl p)) fun o => (oneVarsVariable o).elim 0 fun m => a (.inr m) := by
  have field39 := fun b => (hB (condOneCond row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => fn219 ((oneVarsVariable none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (oneVarsVariable (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact ExistsOptionEq.opt _ _
      · exact ExistsOptionEq.aux45 _
      · by_cases e : c = row <;> simp only [fn219, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [ExistsOptionEq.aux45 _, ExistsOptionEq.opt _ _])
  exact ((AndSupportedBetweenAdd.aux5 field39).aux16.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma some_eq_zero {Pred33 : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ Pred33 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : sumFinImpTermProd B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ Pred33 q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [fn219] using this

lemma Imp8.zero3 (hB : ∀ v, AndSupportedBetweenAdd D j s (B v)) (Pred33 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ Pred33 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, Pred33 p.2} = card M) :
    Imp8 D j (5 * 2 ^ l + 2 * s) row M (sumFinImpFinImp B) := by
  obtain ⟨oneVarsVariable, hrd⟩ := eq_gt_oneVars_elim (V := Term l) (K := GroupRing) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, Pred33 p.2) (by convert hM)
  refine ⟨_, term_eq_gt_sumFin hB oneVarsVariable row, fun x => ?_⟩
  rw [sumFin_eq_sum_prod row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact some_eq_zero h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end CoreLib.Counting.NSAux
