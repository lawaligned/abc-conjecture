import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm NS393.NSAddLePow
open Fintype (card)

namespace MvPolynomialImpFintype

section Laws
variable {ι : Type} (hB : MvPolynomialLeImp)
include hB

theorem bounded2_4 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem bounded2_zero_mvPolynomial (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem bounded2_one_mvPolynomial (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem bounded2_mvPolynomial {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem bounded2_one_mvPolynomial2 (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using bounded2_mvPolynomial hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem bounded2_sub {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem bounded2_add_one_add2 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded2_add_mul {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded2_mul_pow {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem bounded2_mul_add_lead {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, Bounded2 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded2 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact bounded2_4 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : MvPolynomialLeImp)
include hB

theorem bounded2_add_eqGt_fin (κ : Struct7 σ s s' r) (hL : κ.Eq14 W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded2 (W + 2) (κ.fn90 (eqGtInlEqGt (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded2 1 (Fin.append ((eqGtInlEqGt (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (Def5 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact bounded2_one_mvPolynomial hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact bounded2_one_mvPolynomial2 hB 1
      · exact bounded2_zero_mvPolynomial hB 1
  have he : ∀ l, Bounded2 W ((κ.e l : ℤ) : MvPolynomial (Def5 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    bounded2_mvPolynomial hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [Struct7.fn90]
  split_ifs
  · rw [sub_eq_add_neg]
    exact bounded2_add_one_add2 hB (bounded2_add_mul hB (he _) (hcol _))
        (bounded2_sub hB (bounded2_add_mul hB (he _) (hcol _)))
  · exact bounded2_4 hB (hcol l) (by omega)

theorem bounded2_add_mul_add_leadDef_eqGt_fin (κ : Struct7 σ s s' r) (hL : κ.Eq14 W) :
    (∀ i, Bounded2 ((s + r) * (W + 2 + (s + r))) (κ.leadDefEq (eqGtInlEqGt (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded2 ((s + r) * (W + 2 + (s + r)))
        (def2 (κ.fn90 (eqGtInlEqGt (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => bounded2_mul_add_lead hB _ (bounded2_add_eqGt_fin hB κ hL) _ i,
    fun i _ => bounded2_mul_add_lead hB _ (bounded2_add_eqGt_fin hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem bounded2_mul_one_add (κ : Struct7 σ s s' r) :
    Bounded2 (s' * (1 + s')) (κ.eqEq16 (eqGtInlEqGt (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (Def5 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (eqGtInlEqGt (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        bounded2_one_mvPolynomial hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem bounded2_add_one_mul (κ : Struct7 σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded2 ((s' + 1) * (1 + (s' + 1))) (lead
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (Def5 (σ ⊕ Fin r) s s' r') ℤ)
        ((eqGtInlEqGt (σ ⊕ Fin r) s s' r').A l') ((eqGtInlEqGt (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine bounded2_mul_add_lead hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact bounded2_one_mvPolynomial hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact bounded2_one_mvPolynomial hB _

theorem aux12 [Fintype σ] (κ : Struct7 σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.Eq14 W) :
    let z := eqGtInlEqGt (σ ⊕ Fin r) s s' r'
    let b := addMulAdd4 (s + r) W D l'
    (∀ i, Bounded2 b (κ.leadDefEq z i)) ∧ Bounded2 b (κ.eqEq16 z) ∧
      (∀ i, Bounded2 b (κ.fn22 z i).1 ∧ Bounded2 b (κ.fn22 z i).2.1) ∧
      Bounded2 b (κ.mul2 z D W l').1 ∧ Bounded2 b (κ.mul2 z D W l').2.1 := by
  intro z b
  set N := s + r with x2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h6 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have h8 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have h9 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) h9
  obtain ⟨h10, h11⟩ := bounded2_add_mul_add_leadDef_eqGt_fin (r' := r') hB κ hL
  have b1 : Bounded2 b (1 : MvPolynomial (Def5 (σ ⊕ Fin r) s s' r') ℤ) := bounded2_one_mvPolynomial2 hB b
  have hx : ∀ l, Bounded2 b (z.x l) := fun l => bounded2_4 hB (bounded2_one_mvPolynomial hB _) h1
  refine ⟨fun i => bounded2_4 hB (h10 i) hP, bounded2_4 hB (bounded2_mul_one_add hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨b1, b1⟩
    · exact ⟨hx l, b1⟩
    · exact ⟨b1, hx l⟩
    · exact ⟨bounded2_zero_mvPolynomial hB b, b1⟩
    · refine ⟨?_, bounded2_4 hB (h10 _) hP⟩
      dsimp only [Struct7.fn22]
      split_ifs
      · exact bounded2_4 hB (h11 _ _) hP
      · exact bounded2_zero_mvPolynomial hB b
    · refine ⟨bounded2_4 hB (bounded2_add_mul hB (g := W) ?_ (bounded2_add_one_mul hB κ a l)) h6,
        bounded2_4 hB (bounded2_mul_one_add hB κ) hbase⟩
      split_ifs
      · exact bounded2_mvPolynomial hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact bounded2_one_mvPolynomial2 hB W
    · refine ⟨?_, bounded2_4 hB (h10 _) hP⟩
      dsimp only [Struct7.fn22]
      split_ifs
      · exact bounded2_zero_mvPolynomial hB b
      · exact bounded2_4 hB (h11 _ _) hP
    · exact ⟨b1, b1⟩
    · refine ⟨bounded2_4 hB (h10 _) hP,
          bounded2_4 hB (bounded2_add_mul hB (g := N) ?_ (h10 _)) h8⟩
      split_ifs
      · have h := bounded2_mvPolynomial hB (ι := Def5 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact bounded2_one_mvPolynomial2 hB N
  · have h14 := ((hB (Def5 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => bounded2_one_mvPolynomial hB _).2
    rw [Finset.card_univ, hN] at h14
    exact bounded2_4 hB (bounded2_add_mul hB (bounded2_mul_pow hB h14 D)
        (bounded2_mul_pow hB (h10 _) l')) h9
  · exact bounded2_4 hB (bounded2_mul_pow hB (h10 _) l') hden

end MvPolynomialImpFintype

theorem mvPolynomial3 : MvPolynomialImpFintype := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact MvPolynomialImpFintype.aux12 hB κ D l' (by omega) hN hL

end ExplicitBounds2.NS393.FinFintypeSub
