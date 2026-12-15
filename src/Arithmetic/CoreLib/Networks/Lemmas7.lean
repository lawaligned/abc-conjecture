module

public import Arithmetic.CoreLib.Networks.EqEqPullbackEqEqEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.LabelledNetwork
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def EqSumEq2 (e : LabelledNetwork A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, fn126 (x = n ω p) * c ω p

theorem EqSumEq2.self (e : LabelledNetwork A) : e.EqSumEq2 (fun _ y => y) e.T := fun ω x => (sum_eq_mul_eq2 x (e.T ω)).symm

def fn251 (e : LabelledNetwork A) (f : LabelledNetwork B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem mul_eq_add4 (e : LabelledNetwork A) (f : LabelledNetwork B) (x y) : (e.mul f).fn149 (fn251 e f x y) = e.fn149 x + f.fn149 y := mul_eq_gt_inl_add_eq_gt ..

theorem EqSumEq2.mul {e : LabelledNetwork A} {f : LabelledNetwork B} {n c n' c'} (h : e.EqSumEq2 (P := P) n c) (h' : f.EqSumEq2 (P := P') n' c') :
    (e.mul f).EqSumEq2 (P := fun ω => P ω.1 × P' ω.2) (fun ω p => fn251 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (and_eq_mul _ _).symm.trans (congrArg fn126 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem EqSumEq2.fn170 [Fintype ι] {a : ι → LabelledNetwork A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).EqSumEq2 (P := P i) (n i) (c i)) :
    (fn170 a).EqSumEq2 (P := fun ω => P ω.1 ω.2) (fun ω p => eqEq a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [eq_sum_eq_eqEq_one_mul_one, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (fn126 (x = eqEq a ω.1 _)), sum_eq_mul_eq]

theorem EqSumEq2.loc2 {e e' : LabelledNetwork A} {m n c} (h : e.EqSumEq2 (P := P) m c) (h' : e'.EqSumEq2 n c)
    (h6 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.fn149 (m ω p) ≤ e'.fn149 (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (h6 l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.loc5 n c h' (eq_gt_mem_closureAbs4 e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (ne_zero_iff2.1 hx)
    exact hw ω p

end CoreLib.Networks.LabelledNetwork
