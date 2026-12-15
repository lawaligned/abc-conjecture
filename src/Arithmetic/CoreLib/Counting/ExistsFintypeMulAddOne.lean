module

public import Arithmetic.CoreLib.Counting.EqGtIndicEncodeEqSumLe
public import Arithmetic.CoreLib.Counting.MulAddEqGtIndicLtAdd
public import Arithmetic.CoreLib.Counting.SumLeLeCardMul

@[expose] public section

namespace CoreLib.Counting.NSImpImp3
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma eq_gt_encode (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, Unary (y · c i)) (hd : ∀ i, Unary (ad · i)) :
    ∃ Θ : (BoolCube T → ι → F) → GroupRing, field30 (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, encode (y (x g) c) ≤ m) →
        Θ x = fn73 H D vr fun g c => encode (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : BoolCube T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, sumLeDef vr n j < 2 ^ w := fun n hn j =>
    (sumLe_le_card_mul vr hn j).trans_lt (by simpa using hm)
  let off := sumLeDef vr fun (_ : BoolCube T) _ => D
  have x2 := eq_gt_indic_encode_eq_sum_le (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).eq_gt_eq_gt2 Sum.inl) fun _ _ => Unary.aux45 _
  have eq57 := eq_gt_indic_of_field_boolCube (T := T) (card_mul_eq_gt fun j : Fin (r + 1) =>
    mul_add_eq_gt_indic_lt_add (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => Unary.aux45 _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := eq_pow_sub (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => Unary.aux45 _)
    (fun i => (hd i).eq_gt_eq_gt2 Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, fn186.mono (eq_gt_elim_of_field_card (field_add_eq_gt x2 (field_add_eq_gt eq57 hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => encode (y (x g) c)
  let b₀ : BoolCube T → B → F := fun _ p => invFunEncodeLemma_prj w (sumLeDef vr n p.1) p.2
  have hb : ∀ g j, encode (fun i => b₀ g (j, i)) = sumLeDef vr n j := fun g j => encode_invFun_eq_prj (small n hy j)
  have h6 : ∀ b : BoolCube T → B → F, (∀ j g, encode (fun i => b g (j, i)) = sumLeDef vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (eq_invFun (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (indic_eq_indic (h6 b))).trans ((sum_indic_eq_mul_eq2 _ _).trans ?_)
  simp only [hb, forall_const]
  change indic (zero2 H D vr n) * _ = ((fn73 H D vr n : ℤ) : GroupRing)
  rw [fn73]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [indic_eq_one hw, one_mul, e _ (sumLeDef vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [indic_eq_zero hw]

structure ImpImp3 (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  defStructOneEq : ∀ c, DefStructImp 1 fun x => (sg c x : GroupRing)
  defStructOneUnit : ∀ c k, DefStructImp 1 fun x : R ⊕ Unit → F => indic (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  le22 : ∀ c x, encode (nb c x) ≤ m

lemma eq_prod_eq_gt (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : ImpImp3 C R (r + 1) v m) (arg : C → R → BoolCube T × ι) (ad : Fin T → ι) :
    ∃ Θ : (BoolCube T → ι → F) → GroupRing, field30 (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          fn73 H D K.var fun g c => encode (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : GroupRing) := by
  have x2 := field_eq_gt_prod (card_mul_eq_gt_prod fun c => eq_gt_eq_gt11 (K.defStructOneEq c).lift (arg c))
  have aux10 := eq_gt_indic_eq (card_mul_eq_gt fun p : C × Fin v => eq_gt_eq_gt11 (κ := BoolCube T × (ι ⊕ C × Fin v))
    (K.defStructOneUnit p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := eq_gt_encode (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => Unary.aux45 _) fun _ => Unary.aux45 _
  refine ⟨_, fn186.mono (field_add_eq_gt x2 (eq_gt_elim_of_field_card (field_add_eq_gt aux10 hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : BoolCube T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have h6 : ∀ b : BoolCube T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (indic_eq_indic (h6 b))).trans ((sum_indic_eq_mul_eq2 _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.le22 c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def ImpImp3.pullback {C' : Type} (K : ImpImp3 C R r v m) (f : C' → C) : ImpImp3 C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.defStructOneEq _, fun _ => K.defStructOneUnit _,
    fun _ => K.le22 _⟩

omit [Val] in
theorem existsFintype_mul_add_one {V : Val} {s α : ℕ} {I : Type} {Φ : I → (BoolCube T → ι → F) → GroupRing} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : ImpImp3 (@finImpSignType V) (@fn294 V) (r + 1) v m) (hK : ∀ f x, @finImpSignType.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((encode (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @ExistsFintypeBoolCube V _ _ _ s α Φ) : ∃ Ψ : I → (BoolCube T → ι → F) → ℤ,
      @ExistsFintypeBoolCube Val.fn283 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : GroupRing)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * aux25 H (r + 1) (fn200 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.fn283
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨field60, x2, e⟩ := eq_prod_eq_gt hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.pullback rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (BoolCube T → ι → F) → (BoolCube T → A → F) → BoolCube T → C → @fn294 V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    fn73 H D (fun c => K.var (rel c)) fun g c => encode (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      fn186.mono (eq_gt_elim_of_field_card x2) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have statement_eq : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [statement_eq, ImpImp3.pullback]
  · rw [← hΦ, hΘ, mul_sum, aux25, sumEq_sum_mem_eq, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (pow_zero_mul_aux hH _ _ _).symm

end
end CoreLib.Counting.NSImpImp3
