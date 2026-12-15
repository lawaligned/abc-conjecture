module

public import Arithmetic.CoreLib.Networks.ClosureAbsExistsEqImpTheorem

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.LabelledNetwork
variable {A B : Type}

def Loc (e e' : LabelledNetwork A) : Prop :=
  ∃ K ∈ closureAbsExistsEqImpTheorem e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.fn149 x ≤ e'.fn149 x'

def EqZeroOrExistsEq (e : LabelledNetwork A) (e' : LabelledNetwork B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem pred_iff {e e' : LabelledNetwork A} : e.Pred28 e' ↔ e.EqZeroOrExistsEq e' ∧ e.Loc e' :=
  and_congr_right fun _ => of_exists_fintypePlace e.T e'.T fun x x' => e.fn149 x ≤ e'.fn149 x'

theorem Loc.aux23 {e e' : LabelledNetwork A} (h : e.Loc e') (h' : e.EqZeroOrExistsEq e') : e.Eq16 e' :=
  Relation.ReflTransGen.single (pred_iff.2 ⟨h', h⟩)

theorem Loc.loc9 {e e' : LabelledNetwork A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ closureAbsExistsEqImpTheorem e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.fn149 x ≤ e'.fn149 (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * fn126 (x' = ψ x), eq_gt_mul_mem hf (eq_gt_mem_closureAbs4 e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, sum_eq_mul_eq]
  · obtain ⟨x2, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := ne_zero_iff2.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero x2 h)

theorem Loc.loc5 {e e' : LabelledNetwork A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, fn126 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ closureAbsExistsEqImpTheorem e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.fn149 x ≤ e'.fn149 (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), sum_eq_mul_eq]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := ne_zero_iff2.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.aux37 (e : LabelledNetwork A) : e.Loc e :=
  Loc.loc9 id (fun l _ _ h => h l rfl) (fun _ => 1) (eq_gt_mem_closureAbs3 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem EqZeroOrExistsEq.aux37 (e : LabelledNetwork A) : e.EqZeroOrExistsEq e := fun l => Or.inr ⟨l, rfl⟩

theorem Pred28.aux37 (e : LabelledNetwork A) : e.Pred28 e := pred_iff.2 ⟨EqZeroOrExistsEq.aux37 e, Loc.aux37 e⟩

def mulSum (e : LabelledNetwork A) [Fintype A] (q : B → A → ℚ) : LabelledNetwork B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.mulSum [Fintype A] {e e' : LabelledNetwork A} (h : e.Loc e') (q : B → A → ℚ) : (e.mulSum q).Loc (e'.mulSum q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.pullback {e e' : LabelledNetwork A} (h : e.Loc e') (f : B → A) : (e.pullback f).Loc (e'.pullback f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem eq_add4 (e : LabelledNetwork A) (c : ℝ) (x) : (e.up c).fn149 x = e.fn149 x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : LabelledNetwork A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (eq_add4 e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (eq_add4 e' c' x').symm)⟩

theorem Loc.aux27 {e e' : LabelledNetwork A} (h : e.Loc e') : e.aux27.Loc e'.aux27 :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, eq_gt_mem_closureAbs2 hK zeroSubOne id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem rescaleBy_eq_mul2 (e : LabelledNetwork A) (t : ℝ) (x : ∀ l, e.X l) : (e.rescaleBy t).fn149 x = t * e.fn149 x := by
  rw [show e.fn149 x = ∑ l, e.wt l (x l) + e.field7 from rfl, mul_add, mul_sum]
  rfl

theorem Loc.rescaleBy {e e' : LabelledNetwork A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.rescaleBy t).Loc (e'.rescaleBy t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, eq_gt_mem_closureAbs2 hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (rescaleBy_eq_mul2 e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (rescaleBy_eq_mul2 e' t x').symm)⟩

theorem mul_eq_gt_inl_add_eq_gt (e : LabelledNetwork A) (f : LabelledNetwork B) (x) :
    (e.mul f).fn149 x = e.fn149 (fun l => x (.inl l)) + f.fn149 fun l => x (.inr l) := by
  refine (congrArg (· + (e.field7 + f.field7)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem sum_eq_eq {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : LabelledNetwork A} {f f' : LabelledNetwork B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    eq_gt_mul_mem (eq_gt_mem_closureAbs2 hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (eq_gt_mem_closureAbs2 hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((sum_eq_eq (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [mul_eq_gt_inl_add_eq_gt, mul_eq_gt_inl_add_eq_gt]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem piProd_eq_sum_eq_gt {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, LabelledNetwork (A p)) (x) :
    (piProd e).fn149 x = ∑ p, (e p).fn149 fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).field7) (Fintype.sum_sigma fun l => (piProd e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem EqZeroOrExistsEq.mul {A' B' : Type} {e : LabelledNetwork A} {e' : LabelledNetwork A'} {f : LabelledNetwork B} {f' : LabelledNetwork B'} (h : e.EqZeroOrExistsEq e') (h' : f.EqZeroOrExistsEq f') :
    (e.mul f).EqZeroOrExistsEq (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem zeroSub_zero_eq_zero : zeroSubOne 0 = 0 := by
  ext i
  fin_cases i <;> simp [zeroSubOne]

theorem zeroSub_eq (p : Plane) : zeroSubOne (zeroSubOne p) = p := by
  ext i
  fin_cases i <;> simp [zeroSubOne]

theorem aux_eq8 (e : LabelledNetwork A) : e.aux27.aux27 = e := by
  simp only [aux27, zeroSub_eq]

theorem Eq16.lift {e e' : LabelledNetwork A} (h : e.Eq16 e') (Φ : LabelledNetwork A → LabelledNetwork B)
    (hΦ : ∀ e e', e.EqZeroOrExistsEq e' → e.Loc e' → (Φ e).EqZeroOrExistsEq (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).Eq16 (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => pred_iff.2 (hΦ _ _ (pred_iff.1 h).1 (pred_iff.1 h).2)) _ _ h

end CoreLib.Networks.LabelledNetwork
