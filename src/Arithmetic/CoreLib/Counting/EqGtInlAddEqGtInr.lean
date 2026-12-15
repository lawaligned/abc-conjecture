module

public import Arithmetic.CoreLib.Counting.BoolFinMul

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : AbbrevTriEq} {X A bool2 : Type} [Fintype A] [Fintype bool2] {f : X → GroupRing} {f' : X → A → GroupRing}
  {n : X → A → Bool → ℕ}
lemma exists8 (h : ∀ x, Exists2 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : Exists2 D i p u m f f' n :=
  fun x => h x ()
lemma exists_unit_eq_gt (h : Exists2 D i p u m f f' n) (x : X) :
    Exists2 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma exists7 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : Exists2 D i p u m f f' n :=
  ((Exists2.const (f := fun _ : X => 0) (m := m) (fun _ => SupportedBetween.trivObj) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma exists_add_eq_gt (h : Exists2 D i p u m f f' n) (M : X → GroupRing) (he : ∀ x, SupportedBetween 0 i (M x)) (hn : ∀ x, nrm D (M x) ≤ 2 ^ m') :
    Exists2 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.mul_one_mul (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma exists6 (h : Exists2 D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    Exists2 D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma exists_bool_imp_eq {f' : X → (A → F) → GroupRing} {g : X → (A → F) → Bool × bool2 → F}
    (h : Exists2 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    Exists2 D i p u m f (fun x (a : A ⊕ Bool × bool2 → F) =>
      indic ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [sum_eq_sum_elim3]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (indic (_ = g x _))]
  exact sum_indic_eq_mul_eq2 (g x a) fun b => indic ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma mul_prod_div_mul (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → GroupRing) (f : J → V → GroupRing) :
    ∑ u : J → V, G (fun j => u j) * (indic (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (indic_eq_zero fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, indic_eq_indic (iff_true_intro (by grind)), indic_true_eq_one, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma eq_sum_eq_one (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma eq_gt_inl_add_eq_gt_inr (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [eq_sum_eq_one, Fintype.sum_sum_type]
lemma eq_sum_eq_gt2 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [eq_sum_eq_one, Fintype.sum_prod_type]
lemma sum_eq_sum_eq_gt (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [eq_sum_eq_one]; exact sum_comm
lemma zero10 : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma le61 (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (f3 : J → K)
def fn25 (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => indic (κ = f3 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma eqGt_eq_prod_eqGt_eq_gt_one {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, f3 (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (f3 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    eqGt12 (fn25 e f3 y) = ∏ κ, eqGt12 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, fn25 e f3 y (i, .inl (.inr k)) = fn25 e f3 y (j, .inl (.inr k))) ↔
      (∀ κ, (indic (κ = f3 i) : F) = indic (κ = f3 j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (extend_zero_eq_extend e (Sum.elim (fun κ => indic (κ = f3 i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => indic (κ = f3 j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine eqGt_eq_prod_eqGt _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, indic_true_eq_one] at this
    exact indic_eq_one_iff.1 this.symm
  · simp [tg, hk]
lemma unary_eq_gt4 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, Unary (y · p)) (p) :
    Unary fun z => fn25 e f3 (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [fn25, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine Unary.unary_eq_gt (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [Unary.const (ι := ι) (indic (a = f3 j)), h _]
  · exact h _
end

lemma eqGt_map_eq_prod {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : eqGt12 (fn25 e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, eqGt12 fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, eqGt12 fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [eqGt_eq_prod_eqGt_eq_gt_one e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end CoreLib.Counting.NSBoolImpGrid
