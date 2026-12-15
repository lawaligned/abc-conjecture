module

public import Arithmetic.CoreLib.Networks.EqOptionExistsMemAbbrev
public import Arithmetic.CoreLib.Networks.Paired
import Arithmetic.CoreLib.Networks.EqGtInl
import Arithmetic.CoreLib.Networks.Lemmas7

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def LabelledNetwork.eq18 (e : LabelledNetwork A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (fn225 : ∀ p, A → M p)
    (q : Q → Plane) : LabelledNetwork A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  arg35 := Sum.rec e.arg35 inferInstance
  T ω z := if ∀ p, z (.inr p) = fn225 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  field7 := e.field7

def LabelledNetwork.ExistsFintypeImpFintypeImp (e' e : LabelledNetwork A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (fn225 : ∀ p, A → M p) (q : Q → Plane),
    e'.Eq16 (e.eq18 M fn225 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = fn225 p ω

def LabelledNetwork.ExistsFintypeImpPlaneNorm (R : ℝ) (e' e : LabelledNetwork A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → Plane), (∀ p, ‖q p‖ ≤ R) ∧ e'.Eq16 (e.eq18 (fun _ => Unit) (fun _ _ => ()) q)

namespace LabelledNetwork
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem eq_inr_eq_mul (e : LabelledNetwork A) (fn225 : ∀ p, A → M p) (q : Q → Plane) (ω z) :
    (e.eq18 M fn225 q).T ω z = fn126 (∀ p, z (.inr p) = fn225 p ω) * e.T ω fun l => z (.inl l) := zero_eq_mul3 _

private theorem eq403 (e : LabelledNetwork A) (fn225 : ∀ p, A → M p) (q : Q → Plane) (z) :
    (e.eq18 M fn225 q).fn149 z = e.fn149 fun l => z (.inl l) := by
  refine congrArg (· + e.field7) ((Fintype.sum_sum_type fun l => (e.eq18 M fn225 q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def eq60 (e : LabelledNetwork A) (fn225 : ∀ p, A → M p) (q : Q → Plane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.eq18 M fn225 q).X l := Sum.rec y fun p => fn225 p ω

private theorem eq395 (e : LabelledNetwork A) (fn225 : ∀ p, A → M p) (q : Q → Plane) (ω y) :
    (e.eq18 M fn225 q).fn149 (eq60 e fn225 q ω y) = e.fn149 y := eq403 ..

private theorem EqSumEq2.eq18 {P : A → Type} [∀ ω, Fintype (P ω)] {e : LabelledNetwork A} {n c} (h : e.EqSumEq2 (P := P) n c)
    (fn225 : ∀ p, A → M p) (q : Q → Plane) :
    (e.eq18 M fn225 q).EqSumEq2 (fun ω y => eq60 e fn225 q ω (n ω y)) c := fun ω x => by
  refine (eq_inr_eq_mul ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (and_eq_mul _ _).symm.trans (congrArg fn126 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem aux456 (e : LabelledNetwork A) (fn225 : ∀ p, A → M p) (q : Q → Plane) : e.Eq16 (e.eq18 M fn225 q) :=
  ((EqSumEq2.self e).loc2 ((EqSumEq2.self e).eq18 fn225 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (eq395 ..).ge).aux23 fun l => .inr ⟨.inl l, rfl⟩

private theorem mul_elimEq_mul_elim {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : LabelledNetwork A) (f : LabelledNetwork B)
    (fn225 : ∀ p, A → M p) (q : Q → Plane) (elimEqGtElimEq : ∀ p, B → M' p) (q' : Q' → Plane) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → fn225 p ω.1 = fn225 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → elimEqGtElimEq p ω.2 = elimEqGtElimEq p ω'.2) :
    ((e.eq18 M fn225 q).mul (f.eq18 M' elimEqGtElimEq q')).Eq16 ((e.mul f).eq18 N lb (Sum.elim q q')) := by
  refine ((((EqSumEq2.self e).eq18 fn225 q).mul ((EqSumEq2.self f).eq18 elimEqGtElimEq q')).loc2
    (((EqSumEq2.self e).mul (EqSumEq2.self f)).eq18 lb _) ?_ fun ω y => le_of_eq ?_).aux23 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [mul_eq_add4, eq395, eq395, eq395, mul_eq_add4]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem eq_gt_eq_gt_one (a : ι → LabelledNetwork A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (fn225 : ∀ i p, A → M i p) (q : ∀ i, Q i → Plane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ fn225 i p ω.2 = fn225 i p ω'.2) :
    (fn170 fun i => (a i).eq18 (M i) (fn225 i) (q i)).Eq16 ((fn170 a).eq18 N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).eq18 (M i) (fn225 i) (q i)
  have eq23 (i l j ω) (y : ∀ l, (a j).X l) :
      eqEq a' j (eq60 (a j) (fn225 j) (q j) ω y) (some ⟨i, .inl l⟩) = eqEq a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (eqEq_some_eq_some (a := a') _ _).trans (eqEq_some_eq_some y l).symm
    · exact (eqEq_some_eq_none (a := a') _ hj _).trans (eqEq_some_eq_none y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      eqEq a' i (eq60 (a i) (fn225 i) (q i) ω y) (some ⟨i, .inr p⟩) = some (fn225 i p ω) := eqEq_some_eq_some (a := a') _ _
  refine ((EqSumEq2.fn170 fun i => (EqSumEq2.self (a i)).eq18 (fn225 i) (q i)).loc2
    ((EqSumEq2.fn170 fun i => EqSumEq2.self (a i)).eq18 lb _) ?_ fun ω y => le_of_eq ?_).aux23 ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (eq23 i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (eq23 i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (eqEq_some_eq_none (a := a') _ (Ne.symm hj) _).trans (eqEq_some_eq_none (a := a') _ hj'.symm _).symm
  · exact (eqEq_eq2 (a := a') _).trans ((eq395 ..).trans ((eq395 ..).trans (eqEq_eq2 y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem eq_of_exists3 (e : LabelledNetwork A) {N : Type} [Nonempty N] (fn225 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = fn225 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = fn225 ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = fn225 ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end LabelledNetwork

section
set_option linter.unusedSectionVars false
theorem LabelledNetwork.Eq16.existsFintype5 {e e' : LabelledNetwork A} (h : e'.Eq16 e) : e'.ExistsFintypeImpFintypeImp e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (LabelledNetwork.aux456 ..),
    fun p => p.elim⟩
theorem LabelledNetwork.Eq16.existsFintype6 {e e' : LabelledNetwork A} (h : e'.Eq16 e) (R : ℝ) : e'.ExistsFintypeImpPlaneNorm R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (LabelledNetwork.aux456 ..)⟩
theorem LabelledNetwork.ExistsFintypeImpFintypeImp.up {e e' : LabelledNetwork A} (h : e'.ExistsFintypeImpFintypeImp e) (c : ℝ) : (e'.up c).ExistsFintypeImpFintypeImp (e.up c) :=
  let ⟨Q, _, M, _, fn225, q, h, hq⟩ := h
  ⟨Q, _, M, _, fn225, q, h.up le_rfl, hq⟩
theorem LabelledNetwork.ExistsFintypeImpPlaneNorm.up {R : ℝ} {e e' : LabelledNetwork A} (h : e'.ExistsFintypeImpPlaneNorm R e) (c : ℝ) : (e'.up c).ExistsFintypeImpPlaneNorm R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem LabelledNetwork.ExistsFintypeImpFintypeImp.mul {e e' : LabelledNetwork A} {f f' : LabelledNetwork B} (h : e'.ExistsFintypeImpFintypeImp e) (h' : f'.ExistsFintypeImpFintypeImp f) :
    (e'.mul f').ExistsFintypeImpFintypeImp (e.mul f) := by
  obtain ⟨Q, _, M, _, fn225, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, elimEqGtElimEq, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (fn225 p ω.1)) fun p ω => some (elimEqGtElimEq p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (LabelledNetwork.mul_elimEq_mul_elim e f fn225 q elimEqGtElimEq q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (LabelledNetwork.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (LabelledNetwork.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem LabelledNetwork.ExistsFintypeImpPlaneNorm.mul {R : ℝ} {e e' : LabelledNetwork A} {f f' : LabelledNetwork B} (h : e'.ExistsFintypeImpPlaneNorm R e) (h' : f'.ExistsFintypeImpPlaneNorm R f) :
    (e'.mul f').ExistsFintypeImpPlaneNorm R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (LabelledNetwork.mul_elimEq_mul_elim e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem LabelledNetwork.existsFintype3 {a a' : ι → LabelledNetwork A} (h : ∀ i, (a' i).ExistsFintypeImpFintypeImp (a i)) : (fn170 a').ExistsFintypeImpFintypeImp (fn170 a) := by
  choose Q _ M _ fn225 q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (fn225 p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (aux465 h).trans
    (eq_gt_eq_gt_one a fn225 q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (fn225 i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have h6 : ω'.1 = i := not_not.1 fun h6 => by cases e'.trans (ite_eq_right h6)
    exact ⟨h6, Option.some.inj (e'.trans (ite_eq_left h6))⟩
  · obtain ⟨r', hr'⟩ := eq_of_exists3 (fn170 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := eq_eqEq hx
      by_cases hj : j = i
      · subst hj
        rw [eqEq_eq7] at hx
        exact (congrArg _ (eqEq_some_eq_some y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (eqEq_some_eq_none y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ)
include hG

private theorem eqEq_eq_gt_eq_gt_le_eqEq {M Q : Type} [Fintype M] [Fintype Q] (fn225 : A → M) (q : Q → Plane) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = fn225 ω) {δ : ℝ}
    (hδ : mul6 (u.d '' S ∪ Set.range q) ≤ mul6 (u.d '' S) + δ) :
    (eqEqEq s t (u.eq18 (fun _ => M) (fun _ => fn225) q) k).ex F G ≤
      (eqEqEq s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨x2⟩⟩
  · rw [Network.eq_zero77 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (Network.zero_le14 ..) (Real.exp_pos _).le
  let a := eqEqEq s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => fn225 x2) r
  have hc : a.NeZeroImpMemEq S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have fn94 : ∀ v ∈ S', c v (z v) = fn225 α := fun v fn94 => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 fn94).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (fn94 v h).trans (fn94 w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, fn94⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 fn94).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (eqEqEq s t (u.eq18 (fun _ => M) (fun _ => fn225) q) k).Eq16 (a.eq60 (.inr l₀) (c (.inr l₀)) q) := by
    refine Network.Eq16.aux299 (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((zero_eq_mul3 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (LabelledNetwork.eq_inr_eq_mul ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => fn126 (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((eqEq_eq_add_eq ..).trans (Eq.symm ((Network.eq395 ..).trans ((eqEq_eq_add_eq ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (LabelledNetwork.eq403 u (fun _ => fn225) q fun l => z (.inr l)).symm
  refine (h₁.le257 F hG).trans ((Network.le_mul_exp_halfPerimeter F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [halfPerimeter_eq_mul_range2, halfPerimeter_eq_mul_range2, Set.Sum.elim_range, hS']
  have h₂ := Network.zero_le14 F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem eqEq_le_eqEq4 {u' : LabelledNetwork A} (h : u'.ExistsFintypeImpFintypeImp u) : (eqEqEq s t u' k).ex F G ≤ (eqEqEq s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, fn225, q, h, hq⟩ := h
  refine ((eqEq25 (LabelledNetwork.Eq16.aux37 t) h k).le257 F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨x2⟩⟩
  · rw [Network.eq_zero77 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact Network.zero_le14 ..
  suffices H : ∀ D : Finset Q, (eqEqEq s t (u.eq18 M (D.piecewise fn225 fun p _ => fn225 p x2) q) k).ex F G ≤
      (eqEqEq s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (eqEq_pred_eqEq (LabelledNetwork.Loc.aux37 t) (((LabelledNetwork.EqSumEq2.self u).eq18 _ q).loc2 (LabelledNetwork.EqSumEq2.self u) ?_
      fun _ _ => (LabelledNetwork.eq395 ..).le) k).aux23.le257 F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise fn225 fun p _ => fn225 p x2
    have h6 : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := eqEq_eq_gt_eq_gt_le_eqEq (F := F) (s := s) hG t (u.eq18 M lb q) k (fn225 p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => fn225 p x2) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((LabelledNetwork.eq_inr_eq_mul ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.eq18 M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← mul_convexHull_eq_mul h6]
        exact mul_le_mul10 (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 h6))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((eqEq_pred_eqEq (LabelledNetwork.Loc.aux37 t) (((LabelledNetwork.EqSumEq2.self u).eq18 _ q).loc2
      (((LabelledNetwork.EqSumEq2.self u).eq18 lb q).eq18 _ _) ?_ fun _ _ => le_of_eq ?_) k).aux23.le257 F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise fn225 (fun p _ => fn225 p x2) p' ω =
          (insert p D).piecewise fn225 (fun p _ => fn225 p x2) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [LabelledNetwork.eq395, LabelledNetwork.eq395, LabelledNetwork.eq395]

private theorem eqEq_le_eqEq_mul {R : ℝ} (hR : 0 ≤ R) {a a' : ι → LabelledNetwork A} (h : ∀ i, (a' i).ExistsFintypeImpPlaneNorm R (a i))
    (k : B → ι × A → ℚ) : (eqEqEq s t (LabelledNetwork.fn170 a') k).ex F G ≤
      (eqEqEq s t (LabelledNetwork.fn170 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((eqEq25 (LabelledNetwork.Eq16.aux37 t) ((LabelledNetwork.aux465 h).trans (LabelledNetwork.eq_gt_eq_gt_one a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).le257 F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Network.eq_zero77 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (Network.zero_le14 ..) (Real.exp_pos _).le
  refine eqEq_eq_gt_eq_gt_le_eqEq hG t (LabelledNetwork.fn170 a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt LabelledNetwork.eq_zero80 hx)
  · refine (mul_le_mul_add (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem eqGt_le_eqGt8 {s G : ℝ} (hG : 0 < G) {b b' : κ → LabelledNetwork A} {a a' : ι → LabelledNetwork A} (hb : ∀ k, (b' k).ExistsFintypeImpFintypeImp (b k))
    (ha : ∀ i, (a' i).ExistsFintypeImpFintypeImp (a i)) (m : Matrix κ ι ℚ) : (eqGt20 s b' a' m).ex F G ≤ (eqGt20 s b a m).ex F G := by
  rw [eqGt20, eqGt20, Network.eq_exp_div_mul, Network.eq_exp_div_mul]
  refine mul_le_mul_of_nonneg_left ((eqEq_le_eqEq4 hG _ _ _ (LabelledNetwork.existsFintype3 ha)).trans ?_) (Real.exp_pos _).le
  rw [eqEq_eq_eqEq_sub, eqEq_eq_eqEq_sub F G s (LabelledNetwork.fn170 b)]
  exact eqEq_le_eqEq4 hG _ _ _ (LabelledNetwork.existsFintype3 hb)

theorem eqGt_le_eqGt_mul {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → LabelledNetwork A} {a a' : ι → LabelledNetwork A}
    (hb : ∀ k, (b' k).ExistsFintypeImpPlaneNorm R (b k)) (ha : ∀ i, (a' i).ExistsFintypeImpPlaneNorm R (a i)) (m : Matrix κ ι ℚ) :
    (eqGt20 s b' a' m).ex F G ≤ (eqGt20 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [eqGt20, eqGt20, Network.eq_exp_div_mul, Network.eq_exp_div_mul, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (Network.ex ..)]
  refine mul_le_mul_of_nonneg_left ((eqEq_le_eqEq_mul hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [eqEq_eq_eqEq_sub, eqEq_eq_eqEq_sub F G s (LabelledNetwork.fn170 b)]
  exact eqEq_le_eqEq_mul hG _ hR hb _

variable {I : Finset BitIdx} {j : ℕ} {x : VarPath BitIdx} {E E' : Finset ℝ}

private def recEqGtTheoremVarPath (x : VarPath BitIdx) (E : Finset ℝ) (ω : CMFieldProperties I j) : ∀ l, (eqOptionEqRecCMFieldProperties I j x E).X l :=
  Option.rec ω fun e => ω.fn225 (x e)

private theorem eqOption_eqSum_unit_eq (x : VarPath BitIdx) (E : Finset ℝ) :
    (eqOptionEqRecCMFieldProperties I j x E).EqSumEq2 (fun ω (_ : Unit) => recEqGtTheoremVarPath x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (zero_eq_mul3 1).trans (congrArg (fn126 · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem eqOption_eq_sub_logRatio (z) : (eqOptionEqRecCMFieldProperties I j x E).fn149 z = -logRatioDivMul x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem eqOption (h : E ⊆ E') : (eqOptionEqRecCMFieldProperties I j x E).Eq16 (eqOptionEqRecCMFieldProperties I j x E') := by
  refine ((eqOption_eqSum_unit_eq x E).loc2 (eqOption_eqSum_unit_eq x E') ?_ fun _ _ => ((eqOption_eq_sub_logRatio _).trans (eqOption_eq_sub_logRatio _).symm).le).aux23 ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem eq_top3 (hx : x.IsTame) (hE : MemZeroLt x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem eqOption_existsFintype_and_existsFintype (hx : x.IsTame) (hE : MemZeroLt x E) (h6 : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * logRatio j ≤ R) :
    ∃ e, (eqOptionEqRecCMFieldProperties I j x E').ExistsFintypeImpPlaneNorm R e ∧ e.ExistsFintypeImpFintypeImp (eqOptionEqRecCMFieldProperties I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let fn225 (t : Q) (ω : CMFieldProperties I j) : Struct36 I j := ω.fn225 (x t.1)
  let q (t : E') : Plane := !₂[t * logRatio j, 0]
  refine ⟨(eqOptionEqRecCMFieldProperties I j x E).eq18 (fun _ => Struct36 I j) fn225 fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, fn225, _, LabelledNetwork.Eq16.aux37 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * logRatio j := mul_nonneg (h6 t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((eqOption_eqSum_unit_eq x E').loc2 (((eqOption_eqSum_unit_eq x E).eq18 _ _).eq18 _ q) ?_ fun _ _ => le_of_eq ?_).aux23 ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.fn225 (x t) = ω'.fn225 (x t)
        rw [eq_top3 hx hE (h6 t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [LabelledNetwork.eq395, LabelledNetwork.eq395, eqOption_eq_sub_logRatio, eqOption_eq_sub_logRatio]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, x3⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := h6 t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => x3 u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (CMFieldProperties.fn225 (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * logRatio j, 0] : Plane) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := ne_zero_iff2.1 (left_ne_zero_of_mul ((zero_eq_mul3 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (CMFieldProperties.fn225 (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.fn225 hxe.symm)

end CoreLib.Networks
