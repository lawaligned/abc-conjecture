module

public import Arithmetic.CoreLib.Networks.Lemmas11

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS
open Flat (halfPerimeter)

theorem twistBy_eq_zero_eq {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → Plane) (z : Fin 2 → M) :
    (Network.twistBy M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem twistBy_eq_zero {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → Plane) (z) : (Network.twistBy M y).fn149 z = 0 := by
  simp [Network.fn149, Network.twistBy]

theorem mul_eq_gt_inl_add_eq_gt (a b : Network) (z) : (a.mul b).fn149 z = a.fn149 (fun v => z (.inl v)) + b.fn149 fun v => z (.inr v) := by
  have : (a.mul b).fn149 z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.field7 + b.field7) :=
    congrArg (· + (a.field7 + b.field7)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [Network.fn149]
  ring

theorem twistBy_eq_exp_mul_log_card (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : Plane) :
    (Network.twistBy M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (Network.twistBy M ![p, q]).T ≠ 0 := fun h => by
    have := (twistBy_eq_zero_eq _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [Network.ex, ite_eq_right h0, Network.twistBy_eq_halfPerimeter_mul, halfPerimeter_eq_dist]

namespace Struct50
variable {H : ImpImp} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def aux10 (J : Type) [Fintype J] (X : Struct50 H K) : Struct50 H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section aux10
variable {J J' : Type} [Fintype J] [Fintype J'] (X : Struct50 H K)

omit [Fintype K] in
theorem aux_existsImp_aux (e : J → J') (he : Function.Injective e) : (aux10 J X).ExistsImpEq (aux10 J' X) := by
  classical
  exact .existsImp (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem aux_option_existsImp_aux : (aux10 (Option J) X).ExistsImpEq (X ⊞ aux10 J X) := by
  classical
  refine .existsImp (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem aux_existsImp_aux_option : (X ⊞ aux10 J X).ExistsImpEq (aux10 (Option J) X) := by
  classical
  refine .existsImp (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem aux_eq_exp_mul [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (aux10 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : Network := (Network.twistBy J ![0, !₂[0, h]]).mul (X.eqRecEqZ h s)
  let r : (∀ v, ((aux10 J X).eqRecEqZ h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (NS3.recDefEqGt (x .o).2 (x .z).2 (x .t) fun l => x (.fn99 l))
  have key : ((aux10 J X).eqRecEqZ h s).Eq16 b ∧ b.Eq16 ((aux10 J X).eqRecEqZ h s) := by
    refine and7 r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.fn99 l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.fn99 l))]
    · refine Eq.trans ?_ (congrArg (· * _) (twistBy_eq_zero_eq _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨NS3.recDefEqGt (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.fn99 l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := NS3.eq_recDef x
      rw [eqRec_recDef_eq_add, mul_eq_gt_inl_add_eq_gt]
      exact ((congrArg₂ (· + ·) (twistBy_eq_zero _ _) (eqRec_recDef_eq_add X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.le257 F hG) (key.2.le257 F hG)).trans ?_
  rw [Network.mul_eq_mul7, twistBy_eq_exp_mul_log_card, dist_zero_plane_zero_eq hh]
end aux10

theorem eqEq_le_mul_exp [Nonempty K] (P : Struct50 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.eqEq7 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : Network := (P.eqRecEqZ h h).mul (Network.twistBy K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.eqEq7 K).eqRecEqZ h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (NS3.recDefEqGt (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.fn99 l)) ![(x .z).2, x .t]
  have key : ((P.eqEq7 K).eqRecEqZ h s).Eq16 b := by
    refine aux248 r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.fn99 l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (twistBy_eq_zero_eq _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := NS3.eq_recDef x
      rw [eqRec_recDef_eq_add, mul_eq_gt_inl_add_eq_gt]
      exact ((congrArg₂ (· + ·) (eqRec_recDef_eq_add P h h a c.1.1 c.1.2 x) (twistBy_eq_zero _ _)).trans (add_zero _)).ge
  refine (key.le257 F hG).trans_eq ?_
  rw [Network.mul_eq_mul7, twistBy_eq_exp_mul_log_card, dist_zero_plane_zero hs]

open Classical in
@[reducible] def eq58 (H : ImpImp) (K : Type) [Fintype K] : Struct50 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_mul_log_card [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (eq58 H K).ex F h s G := by
  classical
  have key : (Network.twistBy K ![0, !₂[0, s]]).Eq16 ((eq58 H K).eqRecEqZ h s) := by
    refine aux248 (fun x : Fin 2 → K => NS3.recDefEqGt (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (twistBy_eq_zero_eq _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (twistBy_eq_zero _ _).trans_le (eqRec_recDef_blank_eq (eq58 H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.le257 F hG)
  rw [twistBy_eq_exp_mul_log_card, dist_zero_plane_zero_eq hs]

open Classical in
@[reducible] def pointOf (H : ImpImp) (k₀ : K) (g : ℝ) : Struct50 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem pointOf_eq_exp_div (k₀ : K) (g : ℝ) (hG : 0 < G) : (pointOf H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : Network := (Network.twistBy (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, Network.up, Network.twistBy]
  have hx : ((pointOf H k₀ g).eqRecEqZ h s).T (NS3.recDefEqGt () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.Eq16 ((pointOf H k₀ g).eqRecEqZ h s) ∧ ((pointOf H k₀ g).eqRecEqZ h s).Eq16 b := by
    refine and7 (fun _ => NS3.recDefEqGt () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := NS3.eq_recDef x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [eqRec_recDef_blank_eq]
      simp [b, Network.fn149, Network.up, Network.twistBy]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.le257 F hG) (key.1.le257 F hG)).trans ?_
  rw [Network.ex, ite_eq_right h0, Network.eq_add5, Network.twistBy_eq_halfPerimeter_mul]
  simp

theorem le128 (P : Struct50 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (aux248 (a := P.eqRecEqZ h s) (b := P.eqRecEqZ h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).le257 F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.fn99 l) rfl]

end Struct50
end CoreLib.Networks.NS
