module

public import Arithmetic.CoreLib.Counting.EqGtOneDefPointOf
public import Arithmetic.CoreLib.Counting.ExistsBoolMulAddPow
public import Arithmetic.CoreLib.Counting.Lemmas9

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AbbrevTriEq}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (finBool (Bool ⊕ R) w ⊕ Bool × L → F) → GroupRing} {c : J → Option (Bool × Fin τ) → F}

structure MaskElimNe (D i : ℕ) (p : AbbrevTriEq) (γ : ℝ) (A : Bool → (finBool (Bool ⊕ R) w ⊕ Bool × L → F) → GroupRing) : Prop where
  mask : ElimNeZero A
  fn260 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → fn94 a ≤ 1
  fn103 : ∀ y : Bool × Bool × L → F, Struct6 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, indic (InlEqIndic a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeight (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * fn94 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def abs3 {T : Type} (y : (J × fn290 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma inlEq_iff_eq {a : Bool ⊕ R → F} (h : fn94 a ≤ 1) : ∃ t, ∀ t', InlEqIndic a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : fn94 a = 2 := by simp [fn94, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases eq_zero_or_eq_one (a (.inl false)) with h0 | h0 <;> rcases eq_zero_or_eq_one (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [InlEqIndic, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [InlEqIndic, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [InlEqIndic, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma MaskElimNe.exp (h : MaskElimNe D i p γ A) : Exists2 D i p 1 0
    (fun y : Bool × Bool × L → F => indic (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : finBool (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (Exists2.one_one h.fn103).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_eq_eq (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → GroupRing) (I : Tri → GroupRing),
      ∑ t, I t * ∑ a, indic (InlEqIndic a t) * S a = ∑ a, (∑ t, I t * indic (InlEqIndic a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (indic ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := inlEq_iff_eq (h.fn260 _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (indic (_ = t)), sum_indic_eq_mul_eq2]
  simp only [(ht t).2 rfl _, indic_eq_one_iff]

lemma exists_eq_gt_eq_gt_eq_gt {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → GroupRing} {f' : X → B → GroupRing} {n : X → B → Bool → ℕ}
    (h : Exists2 D i p u m f f' n) (r : X' → X) :
    Exists2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma exists8 (h : MaskElimNe D i p γ A) (C : Fin2 π) (r : J × Bool) : Exists2 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      indic (∀ b k, X (cond b (C.eq14 r) r) (false, k) = X (cond (!b) (C.eq14 r) r) (true, k)))
    (fun X μ => C.pointOf A X r μ) fun _ μ b => if C.eq14 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.eq14 r = r
  · refine ((Exists2.const (m := 0) (f := fun X : J × Bool → Bool × L → F => indic (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (ExistsSignTypeEq.indic _).f670928) fun _ => nrm_indic_le_one _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [Fin2.pointOf, n, ← mul_sum, indic_and_eq_indic_mul_indic]
  · refine (exists_eq_gt_eq_gt_eq_gt h.exp fun X q => X (cond q.1 (C.eq14 r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [Fin2.pointOf, n, ite_false, Ne, not_false_eq_true, true_and]

lemma struct_cond_false_eq (C : Fin2 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.Struct41) b k, X (cond b (C.eq14 r) r) (false, k) = X (cond (!b) (C.eq14 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.eq14 p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.rep_one_eq_or p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.eq596] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.eq596] using h (C.eq14 r)]

lemma abs_eqGt_eq_bool (hk : card J ≤ 2 ^ k) (C : Fin2 π) (m : J × Bool → finBool (Bool ⊕ R) w → F) (b) :
    abs3 (C.eqGtOneDefPointOf e₁ e₂ e₃ c m) b = #{p : J × Bool | C.OneLtOne p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [Fin2.eqGtOneDefPointOf, inr_inl_true_eq e₁ e₂ e₃ hk, inr_inl_false_eq_indic_oneLt e₁ e₂ e₃ hk, indic_eq_one_iff, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.ne14 t])

lemma abs_eqGt_eq_gt (hk : card J ≤ 2 ^ k) (C : Fin2 π) (μ : C.Struct41 → finBool (Bool ⊕ R) w → F) (b) :
    abs3 (C.eqGtOneDefPointOf e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.Struct41, if C.eq14 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [abs_eqGt_eq_bool e₁ e₂ e₃ hk, card_filter, sum_pair C.eq_and_eq_imp_not_oneLt_one]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_eq_rep, C.rep_one_eq]
  by_cases n : C.eq14 r = r
  · simp [n, r.2]
  · have := (C.oneLt_iff_not_oneLt (mt (C.eq_iff_one_eq_one _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [Fin2.eq14, this]

theorem exists_mul_card_mul_card_bool_imp (hk : card J ≤ 2 ^ k) (h : MaskElimNe D i p γ A) (hc : Struct22 c π) :
    Exists2 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => indic (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => eq44 e₁ e₂ e₃ A c x y * eqGt12 y) fun _ y => abs3 y := by
  obtain ⟨C⟩ := nonempty_fin π
  refine (((Exists2.aux5 fun r : C.Struct41 => exists8 h C r).mul_one_mul (m' := card J * card L) (fun _ _ => 1) def4
    (fun _ _ => ExistsSignTypeEq.one_one.f670928) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_indic_eq_indic, struct_cond_false_eq, indic_false_eq_true C]
  · simp only [eqGt_eq_gt_rep e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (abs_eqGt_eq_gt e₁ e₂ e₃ hk C _)]

theorem bool_eq_gt_one (hk : card J ≤ 2 ^ k) (h : ElimNeZero A) (hc : Struct22 c π) {x y}
    (n : eq44 e₁ e₂ e₃ A c x y * eqGt12 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * abs3 y b := by
  obtain ⟨C⟩ := nonempty_fin π
  obtain ⟨m, hm, rfl⟩ := eq_and_eq_eqGt e₁ e₂ e₃ hk h hc C n
  rw [abs_eqGt_eq_bool e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.eq14 _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, Fin2.eqGtOneDefPointOf, inr_inl_true_eq e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := aux517 (left_ne_zero_of_mul_eq_one hr)
  rw [indic_eq_one ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.OneLtOne r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.eq14 r, ⟨(C.oneLt_iff_not_oneLt ne).2 t, by rw [← hm]; exact hr⟩, C.eq596 r⟩

theorem inr_inl_false_eq (hk : card J ≤ 2 ^ k) (h : ElimNeZero A) (hc : Struct22 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    eq44 e₁ e₂ e₃ A c x y * eqGt12 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := nonempty_fin π
  refine ⟨fun j s => indic (C.OneLtOne s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := eq_and_eq_eqGt e₁ e₂ e₃ hk h hc C n
  exact inr_inl_false_eq_indic_oneLt e₁ e₂ e₃ hk C ..

end
end CoreLib.Counting.HeightTransfer
