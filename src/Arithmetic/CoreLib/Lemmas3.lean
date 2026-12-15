module

public import Arithmetic.CoreLib.ExistsAtTopExists
import Arithmetic.CoreLib.Liouville.FintypeImpLeAnd

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

def absAndPred : Set Flat := {G | G.StructMemEqDef ∧ G.Pred35}

theorem and_of_exists2 (F : Flat) (hF : F ∈ absAndPred) (L : List (Struct33 Plane)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → Plane) (e : NS3 → Λ) (π : Plane → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = zeroSubAdd l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : Struct33 Plane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.sumLogCard ≤ N →
        (∀ G ∈ absAndPred, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          ZeroLtImpExistsMem MemSetImp.memEqUniv (push e (fn91 (Fin w))) (tensorProd (powerOf ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (defSumLogStruct b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : Struct33 Plane := defSumLogStruct (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have h8 : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h6, hB, h⟩ := Liouville.fintype_imp_le_and F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) h8 hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, h6, hB, fun x N v hx h0 hy hN hn fn94 =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => fn94 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem sub_mul_le (F : Flat) (hF : F ∈ absAndPred) (L : List (Struct33 Plane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : Struct33 Plane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.sumLogCard ≤ N →
      (∀ G ∈ absAndPred, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.ExistsAtTopExists x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h6, hB, H1⟩ := and_of_exists2 F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn fn94 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', x2⟩ := H1 x N v hx h0 hy hN hn fn94
  have h8 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h6
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.eqDist]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (ImpZeroImp.ExistsAtTopExists.push (π ∘ x.y) (y := pos) a1).powerOf (hx.push _) h6 hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have h9 : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.sumLogCard := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => h9 u, Struct33.sumLogCard]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.existsFinset_sumLog.zero_le29 hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le h8)
  linarith

theorem ExistsFlatStruct.nonempty_setFlat (h : ExistsFlatMemEqDef) : Nonempty SetFlatClosed := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.struct_of_exists_flat
  have hK : IsClosed absAndPred := (isClosed_flat_abs_struct _).inter isClosed_flat_abs_pred
  obtain ⟨F, hF, x2⟩ := eq_of_exists_mem hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨absAndPred, hK, fun _ hG => hG.2, F, hF, x2, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := sub_mul_le F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS fn94 ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := Struct33.ExistsFinsetNe.le29 (T := x.T) (y := x.y) hn
  have := hC (defSumLogStruct (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.eq52.ne_zero14 h0) hy hN
    (by simpa [Struct33.sumLogCard] using hA) (fun G hG hl => (fn94 G hG hl).trans_eq (G.congr hE x.y))
    ((ha.existsAt_max_zero_add hx hS (half_pos hκ)).fn40 A)
  nlinarith

end CoreLib
