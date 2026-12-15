module

public import Arithmetic.CoreLib.Networks.TheoremDecidableEqMem

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS.Struct50
variable {H : ImpImp} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def eqEq7 (K : Type) [Fintype K] (P : Struct50 H K') : Struct50 H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def aux36 (Y : Struct50 H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : Struct50 H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem eqEq_existsImp_eqEq (P P' : Struct50 H K') : ((P ⊞ P').eqEq7 K).ExistsImpEq (P.eqEq7 K ⊞ P'.eqEq7 K) := by
  refine .existsImp id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : Struct50 H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def fn103 : Struct50 H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.eqEq7 K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.aux36 J).eqEq7 K).T i b
  w := Sum.elim Y.w (Y.aux36 J).w

theorem existsImp_eqEq_aux : (fn103 Y J).ExistsImpEq (Y.eqEq7 K ⊞ Y.aux36 J) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.aux36 J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem one_aux_eqEq (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.aux36 J).eqEq7 K) (fn103 Y J) := by
  intro Z
  let α : (fn103 Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (fn103 Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (ExistsImpEq.le257 F ?_ hG) (zero_eq_gt_add F (fn103 Y J ⊞ Z) α β 1 ?_ hG)
  · refine .existsImp id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem frobIter (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.aux36 J).eqEq7 K) (Y.eqEq7 K ⊞ Y.aux36 J) :=
  (one_aux_eqEq Y J hG).aux189 (existsImp_eqEq_aux Y J) zero_le_one hG

end CoreLib.Networks.NS.Struct50
