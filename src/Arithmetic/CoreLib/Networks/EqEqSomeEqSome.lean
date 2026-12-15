module

public import Arithmetic.CoreLib.Networks.Loc

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.LabelledNetwork
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def eqEq (a : ι → LabelledNetwork A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (fn170 a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → LabelledNetwork A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem eqEq_some_eq_some (l) : eqEq a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem eqEq_some_eq_none (h : j ≠ i) (l) : eqEq a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem eq_eqEq_iff_none {z : ∀ o, (fn170 a).X o} : z = eqEq a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => eqEq_some_eq_none y h l, eqEq_some_eq_some y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (eqEq_some_eq_some y l).symm
      · exact (h₁ j l h).trans (eqEq_some_eq_none y h l).symm

theorem injective_eqEq : Function.Injective (eqEq a i) := fun y y' h => funext fun l =>
  Option.some.inj ((eqEq_some_eq_some y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (eqEq_some_eq_some y' l)))

theorem eqEq_eq2 : (fn170 a).fn149 (eqEq a i y) = (a i).fn149 y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (fn170 a).wt (some p) (eqEq a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [eqEq_some_eq_none y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [eqEq_some_eq_some y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (fn170 a).wt o (eqEq a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem eq_sum_eq_eqEq_one_mul_one (a : ι → LabelledNetwork A) (ω : ι × A) (z) :
    (fn170 a).T ω z = ∑ y, fn126 (z = eqEq a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (zero_eq_mul3 _).trans ((congrArg _ ((zero_eq_mul3 _).trans
    (congrArg _ (sum_congr rfl fun _ _ => zero_eq_mul3 _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [eq_eqEq_iff_none, and_eq_mul, mul_assoc]
  rfl

theorem eqEq_eq7 (a : ι → LabelledNetwork A) (i : ι) (ω : A) (y) : (fn170 a).T (i, ω) (eqEq a i y) = (a i).T ω y := by
  simp only [eq_sum_eq_eqEq_one_mul_one, injective_eqEq.eq_iff, sum_eq_mul_eq2]

theorem eq_eqEq {a : ι → LabelledNetwork A} {ω : ι × A} {z} (h : (fn170 a).T ω z ≠ 0) : ∃ y, z = eqEq a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (eq_sum_eq_eqEq_one_mul_one a ω z ▸ h)
  exact ⟨y, ne_zero_iff2.1 (left_ne_zero_of_mul hy)⟩

theorem eq_zero80 {a : ι → LabelledNetwork A} {ω : ι × A} {z : ∀ o, (fn170 a).X o} (h : z none ≠ ω.1) : (fn170 a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := eq_eqEq h'; h (hy ▸ rfl)

theorem sum_mul_eq_sum [Fintype A] (a : ι → LabelledNetwork A) (f : ι × A → ℚ) (z : ∀ o, (fn170 a).X o) :
    ∑ α, f α * (fn170 a).T α z = ∑ ω, f (z none, ω) * (fn170 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [eq_zero80 hi.symm, mul_zero]

theorem eqEq_mem2 (a : ι → LabelledNetwork A) (i : ι) :
    (fun z y => fn126 (z = eqEq a i y)) ∈ closureAbsExistsEqImpTheorem (fn170 a).X (a i).X (fn170 a).d (a i).d := by
  refine eq_gt_mem_closureAbs4 (fn170 a).d (fun o z y => z o = eqEq a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : eqEq a i y o = eqEq a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [eqEq_some_eq_some, eqEq_some_eq_some, h' l rfl]
      · rw [eqEq_some_eq_none y hj, eqEq_some_eq_none y' hj]
  simp only [e, h o rfl]

theorem pullback_loc (a : ι → LabelledNetwork A) (i : ι) : ((fn170 a).pullback (Prod.mk i)).Loc (a i) :=
  ⟨_, eqEq_mem2 a i, fun ω z => eq_sum_eq_eqEq_one_mul_one a (i, ω) z, fun _ _ y _ h => (ne_zero_iff2.1 h).symm ▸ (eqEq_eq2 y).le⟩

theorem loc_pullback (a : ι → LabelledNetwork A) (i : ι) : (a i).Loc ((fn170 a).pullback (Prod.mk i)) := by
  refine Loc.loc5 (fun _ => eqEq a i) (a i).T (fun ω z => eq_sum_eq_eqEq_one_mul_one a (i, ω) z) (eq_gt_mem_closureAbs (eqEq_mem2 a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [injective_eqEq.eq_iff, sum_eq_mul_eq]
  · obtain rfl : y' = y := injective_eqEq (ne_zero_iff2.1 h)
    exact (eqEq_eq2 y').ge

theorem Loc.loc13 {a : ι → LabelledNetwork A} {e : LabelledNetwork (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fn126 (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.fn149 (n i y) ≤ (a i).fn149 y)
    {J : Type} [Finite J] (z : J → Plane) (R : J → (∀ l, e.X l) → (∀ o, (fn170 a).X o) → Prop)
    (hR : ∀ j, EqImpEqImpEq e.d (fn170 a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (eqEq a i y)) ↔ x = n i y) :
    e.Loc (fn170 a) := by
  refine Loc.loc5 (fun ω => eqEq a ω.1) (fun ω => (a ω.1).T ω.2) (eq_sum_eq_eqEq_one_mul_one a) (eq_gt_mem_closureAbs4 z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (ne_zero_iff2.1 hx)
  exact (hw _ y).trans (eqEq_eq2 y).ge

theorem pullback_map_loc_eq (a : ι → LabelledNetwork A) (g : P → ι) : ((fn170 a).pullback (Prod.map g id)).Loc (fn170 fun p => a (g p)) := by
  refine Loc.loc13 (fun p => eqEq a (g p)) (fun ω => eq_sum_eq_eqEq_one_mul_one a _) (fun _ y => (eqEq_eq2 y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (eq_eqEq_iff_none y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, x2⟩
    refine x2 (eqEq_some_eq_none (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := eqEq_some_eq_some (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((eqEq_some_eq_some y l).trans (eqEq_some_eq_some (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (eqEq_some_eq_none (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (eqEq_some_eq_some (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (eqEq_some_eq_none y hj l)

open Classical in
private def zero4 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def EqZeroImp (a : ι → LabelledNetwork A) (i : ι) (z : Plane) (x : ∀ o, (fn170 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def Struct46 (a : ι → LabelledNetwork A) (i : ι) (z : Plane) (x : ∀ o, (fn170 a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def EqImpSome (a : ι → LabelledNetwork A) (i : ι) (z : Plane) (x : ∀ o, (fn170 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def eqZeroMulZero (a a' : ι → LabelledNetwork A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : Plane)
    (x : ∀ o, (fn170 a).X o) (x' : ∀ o, (fn170 a').X o) : ℚ :=
  fn126 (EqZeroImp a' i z x') * zero4 B (fun p => Struct46 a i z x p.1 ∧ Struct46 a' i z x' p.2) +
    fn126 (¬EqZeroImp a' i z x') * fn126 (EqImpSome a i z x)

section factor
variable {a a' : ι → LabelledNetwork A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : Plane}

private theorem eqZero_eq_eqZero_and {x₁ x₂ : ∀ o, (fn170 a).X o} (h : ∀ o, (fn170 a).d o = z → x₁ o = x₂ o) :
    EqZeroImp a i z x₁ = EqZeroImp a i z x₂ ∧ Struct46 a i z x₁ = Struct46 a i z x₂ ∧ EqImpSome a i z x₁ = EqImpSome a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem eqImp_eqZero : EqImpEqImpEq (fn170 a).d (fn170 a').d z (eqZeroMulZero a a' i B z) := fun _ _ _ _ h h' => by
  rw [eqZeroMulZero, eqZeroMulZero, (eqZero_eq_eqZero_and h').1, (eqZero_eq_eqZero_and h').2.1, (eqZero_eq_eqZero_and h).2.1,
    (eqZero_eq_eqZero_and h).2.2]

private theorem eqZero_eqEq_eq_eqImp {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    eqZeroMulZero a a' i B z x (eqEq a' j y') = fn126 (EqImpSome a i z x) := by
  have h : ¬EqZeroImp a' i z (eqEq a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (eqEq_some_eq_none y' hj l)
  rw [eqZeroMulZero, eq_zero85 h, eq_one11 h, zero_mul, zero_add, one_mul]

private theorem eqZero_eqEq_eq_zero (x) (y' : ∀ l, (a' i).X l) : eqZeroMulZero a a' i B z x (eqEq a' i y') =
    zero4 B fun p => Struct46 a i z x p.1 ∧ Struct46 a' i z (eqEq a' i y') p.2 := by
  have h : EqZeroImp a' i z (eqEq a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (eqEq_some_eq_some y' l).symm.trans e⟩
  rw [eqZeroMulZero, eq_one11 h, eq_zero85 (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem eqZero_eqEq_eq (hB : EqImpEqImpEq (a i).d (a' i).d z B) (y) (y') :
    eqZeroMulZero a a' i B z (eqEq a i y) (eqEq a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, Struct46 a i z (eqEq a i y) p.1 ∧ Struct46 a' i z (eqEq a' i y') p.2 :=
    ⟨(y, y'), fun l _ => eqEq_some_eq_some y l, fun l _ => eqEq_some_eq_some y' l⟩
  refine (eqZero_eqEq_eq_zero _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (eqEq_some_eq_some y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (eqEq_some_eq_some y' l))

private theorem some_eq_some {x} {y'} (h : eqZeroMulZero a a' i B z x (eqEq a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((eqZero_eqEq_eq_zero x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem eqZero4 {a a' : ι → LabelledNetwork A} (h : ∀ i, (a i).EqZeroOrExistsEq (a' i)) : (fn170 a).EqZeroOrExistsEq (fn170 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem loc11 {a a' : ι → LabelledNetwork A} (ho : ∀ i, (a i).EqZeroOrExistsEq (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (fn170 a).Loc (fn170 a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset Plane := fun i => insert 0 (univ.image (a' i).d)
  have eqGt5 (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB h6 using fun i => eqImp_and_eq_prod (hK i) (Z i) ((eqGt5 i 0).2 (Or.inl rfl)) (fun l => (eqGt5 i _).2 (ho i l))
    fun l => (eqGt5 i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (fn170 a).X o) → (∀ o, (fn170 a').X o) → ℚ := fun x x' =>
    fn126 ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, eqZeroMulZero a a' i (B i z) z x x'
  have hL : L ∈ closureAbsExistsEqImpTheorem (fn170 a).X (fn170 a').X (fn170 a).d (fn170 a').d :=
    eq_gt_mul_mem (EqImpEqImpEq.mem61 (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (eq_gt_prod_mem _ fun i _ => eq_gt_prod_mem _ fun z _ => eqImp_eqZero.mem61)
  have h8 (i y y') : L (eqEq a i y) (eqEq a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (eq_one11 rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (eqZero_eqEq_eq_eqImp hj ((eqGt5 j z).1 hz) _ _).trans (eq_one11 fun l _ => eqEq_some_eq_none y hj l)
    · rw [one_mul, h6]
      exact prod_congr rfl fun z _ => eqZero_eqEq_eq (hB i z) y y'
  have hsupp (i x y') (h : L x (eqEq a' i y') ≠ 0) : ∃ y, x = eqEq a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((eqGt5 j _).2 (ho j l))
    choose y hy using fun l => some_eq_some (hf i l) rfl
    refine ⟨y, (eq_eqEq_iff_none y).2 ⟨ne_zero_iff2.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact ne_zero_iff2.1 ((eqZero_eqEq_eq_eqImp hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.loc5 (fun ω => eqEq a' ω.1) (fun ω => (a' ω.1).T ω.2) (eq_sum_eq_eqEq_one_mul_one a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = eqEq a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [h8, ← hT]
      exact eqEq_eq7 a ω.1 ω.2 y
    · rw [not_not.1 (mt eq_eqEq hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [eqEq_eq2, eqEq_eq2]
    exact hw _ _ y y' h (h8 _ y y' ▸ h')

theorem aux465 {a a' : ι → LabelledNetwork A} (h : ∀ i, (a i).Eq16 (a' i)) : (fn170 a).Eq16 (fn170 a') :=
  Relation.ReflTransGen.lift fn170 (fun _ _ h => pred_iff.2 ⟨eqZero4 fun i => (pred_iff.1 (h i)).1,
    loc11 (fun i => (pred_iff.1 (h i)).1) fun i => (pred_iff.1 (h i)).2⟩) _ _
    (reflTransGen_eq_gt (r := fun _ => Pred28) (fun _ => Pred28.aux37) h)

end CoreLib.Networks.LabelledNetwork
