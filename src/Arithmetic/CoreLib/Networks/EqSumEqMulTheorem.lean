module

public import Arithmetic.CoreLib.Networks.EqGtLeSumPaired

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqSumEq

variable {P : Type} [Fintype P]

def EqSumEqMulTheorem (a : Network) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, fn126 (x = n p) * c p

theorem EqSumEqMulTheorem.aux23 {a b : Network} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : EqSumEqMulTheorem a n c)
    (hb : EqSumEqMulTheorem b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.fn149 (n p) ≤ b.fn149 (n' p)) : a.Eq16 b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (Network.pred23 (eq_gt_mem_closureAbs4 a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).aux23
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (fn126 (∀ v, R v x _)), sum_eq_mul_eq, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := ne_zero_iff2.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (ne_zero_iff2.1 hK)
    exact hw p

theorem EqSumEqMulTheorem.eq60 {a : Network} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : EqSumEqMulTheorem a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → Plane) :
    EqSumEqMulTheorem (a.eq60 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (zero_eq_mul3 _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((and_eq_mul _ _).symm.trans (congrArg fn126 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem eq_eqEq_one {a : ι → LabelledNetwork A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = fn126 (x = ψ i ω))
    (α : ι × A) (z) : (LabelledNetwork.fn170 a).T α z = fn126 (z = LabelledNetwork.eqEq a α.1 (ψ α.1 α.2)) := by
  simp only [LabelledNetwork.eq_sum_eq_eqEq_one_mul_one, h, mul_comm (fn126 (z = _)), sum_eq_mul_eq]

theorem eqSum_eqGt_eq_gt_rec_eqEq_one (s : ℝ) {b : κ → LabelledNetwork A} {a : ι → LabelledNetwork A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = fn126 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = fn126 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    EqSumEqMulTheorem (eqGt20 s b a m)
      (fun p : κ × ι × A => Sum.rec (LabelledNetwork.eqEq b p.1 (φ p.1 p.2.2)) (LabelledNetwork.eqEq a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : fn126 (z = Sum.rec (LabelledNetwork.eqEq b k (φ k ω)) (LabelledNetwork.eqEq a i (ψ i ω))) =
      (LabelledNetwork.fn170 b).T (k, ω) (fun l => z (.inl l)) * (LabelledNetwork.fn170 a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((and_eq_mul _ _).trans (congrArg₂ (· * ·) (eq_eqEq_one hb _ _) (eq_eqEq_one ha _ _)).symm)
    refine congrArg fn126 (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [eqGt20, Network.up, eqEqEq, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end CoreLib.Networks.NSEqSumEq
