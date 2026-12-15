module

public import Arithmetic.CoreLib.Counting.ActOnDefExistsAnd

@[expose] public section

namespace CoreLib.Counting.ParMemStruct
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.fn283

variable {l a h6 : ℕ} {𝓜 : ImpFintypeBase l} (e : ∀ k, 𝓜.fn294 k ↪ Fin (a + 1)) (cd : 𝓜.fn298 → Fin h6 → F)
variable {R X Λ C T boolCubeFinAdd U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype boolCubeFinAdd] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → Term l) → GroupRing}

lemma struct_unit_eq_gt3 (hst : ∀ v i, ExistsFintypeImpDecImp m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    Struct69 s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).selMat (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma struct_unit_eq_gt_map (hst : ∀ v i, ExistsFintypeImpDecImp m (2 ^ m) (st v i)) (h8 : ∀ v c, ExistsFintypeImpDecImp m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → Term l) → GroupRing) → Option Λ) (g : ((Λ → Term l) → GroupRing) → Option (Option (Option T)) → F) :
    Struct69 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((h8 v c).selMat (hst v) sl g).le hs fun _ => rfl

lemma struct_unit_eq_gt_indic_actOn (hst : ∀ v i, ExistsFintypeImpDecImp m (2 ^ m) (st v i)) (h8 : ∀ v c, ExistsFintypeImpDecImp m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    Struct69 s fun κ (_ : Unit) => indic (ActOnDefExistsAnd (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact struct_unit_eq_gt_map hst h8 hs v c (fun _ => none) fun u _ => indic (u ≠ 1)
  · exact struct_unit_eq_gt3 hst hs v i fun u => indic (u ≠ none)
  · exact struct_unit_eq_gt_map hst h8 hs v c (fun _ => none) fun _ _ => indic ((none : Option T) ≠ none)
  · exact struct_unit_eq_gt3 hst hs v i fun u => indic (u.join ≠ none)

lemma struct_unit_eq_gt_elim_elimEq (hst : ∀ v i, ExistsFintypeImpDecImp m (2 ^ m) (st v i)) (h8 : ∀ v c, ExistsFintypeImpDecImp m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (f3 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : finDefEqEq h6 l (a + 1) J ⊕ U) :
    Struct69 s fun κ (_ : Unit) => Sum.elim (elimEqGtZeroElim e cd (st v · κ) (op v · κ) cl j) (f3 (elimEqGtNoneEq (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact struct_unit_eq_gt_map hst h8 hs v c (fun _ => none) fun u _ => defDefImpImp e cd u k
  · exact struct_unit_eq_gt_map hst h8 hs v c (fun _ => none) fun u _ => defImpTerm e cd u k
  · exact struct_unit_eq_gt_map hst h8 hs v c (lemmaImpTerm e cd · k.1) fun u o => cl (if o = some none then none else lemmaImpTerm e cd u k.1) k.2
  · exact struct_unit_eq_gt_map hst h8 hs v c (fun _ => none) fun _ _ => f3 none k
  · exact struct_unit_eq_gt3 hst hs v i fun _ => 0
  · exact struct_unit_eq_gt3 hst hs v i fun _ => 0
  · exact struct_unit_eq_gt3 hst hs v i fun _ => cl (some i) k.2
  · exact struct_unit_eq_gt3 hst hs v i fun u => f3 u.join k

lemma pow_mul2 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card boolCubeFinAdd * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h9 : card S + card U ≤ q) :
    card ((Σ j, Factor boolCubeFinAdd J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (boolCubeFinAdd × ((finAddOneFinPow J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ finPowOne J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have x2 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card boolCubeFinAdd * card (finAddOneFinPow J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using pow_le_pow12 (by omega)).trans
      (by simp))
  have c2 : card (finPowOne J M) ≤ card (finAddOneFinPow J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (pow_le_pow12 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have h10 : card boolCubeFinAdd * card (finPowOne J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mul_le_mul_pow3 c1 (le_pow_one le_rfl))
  have falseTrueDef : card (Σ j, Factor boolCubeFinAdd J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have addMul2 := le_refl (N * q ^ (10 * 100))
  have h11 : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have h14 : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card boolCubeFinAdd),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card boolCubeFinAdd), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card boolCubeFinAdd * card (finAddOneFinPow J M) = A, card boolCubeFinAdd * card (finPowOne J M) = B,
    card (Σ j, Factor boolCubeFinAdd J M j) = D at *
  nb

lemma struct_mul_pow_boolCube (hst : ∀ v i, ExistsFintypeImpDecImp m (2 ^ m) (st v i)) (h8 : ∀ v c, ExistsFintypeImpDecImp m (2 ^ m) (op v c)) (tendstoAtTop : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {f3 : Option T → U → F}
    (hd : f3 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card boolCubeFinAdd * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h9 : card (finDefEqEq h6 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h10 : 10 ^ 5 ≤ q)
    (h11 : 2 * N ≤ 2 ^ σ) (h14 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Struct69 (N * q ^ 1020) fun κ (y : boolCubeFinAdd × (Pred67 J M γ h6 l (a + 1) ⊕ finPowOne J M × U)) =>
      y.2.elim (oneElimZero e cd γ (st · · κ) (op · · κ) cl y.1) fun z => f3 (oneBindEq γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have h15 : 2 ^ J = 2 ^ m * 2 := by rw [tendstoAtTop, pow_succ]
  have h16 : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have x2 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have eqGt5 : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (pow_le_pow11 (by omega))
  have x3 := struct_mul_pow_bool (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => ActOnDefExistsAnd (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (elimEqGtZeroElim e cd (st v · κ) (op v · κ) cl j) (f3 (elimEqGtNoneEq (st v · κ) j)))
    (struct_unit_eq_gt_indic_actOn hst h8 eqGt5) (struct_unit_eq_gt_elim_elimEq e cd hst h8 eqGt5 cl f3) (Factor boolCubeFinAdd J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card_factor_boolCube_mul hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h11 h14
  refine (x3.comp (Struct69.fn190 fun y => Struct69.struct_mul_pow_card (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (pow_mul2 hγ h3 h5 h9) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [oneElimZero, existsAndFactorOne, Sum.elim_inl]
    cases existsAndAndOne γ (ActOnDefExistsAnd (st · · κ) (op · · κ)) (Factor boolCubeFinAdd J M) _
    · rfl
    · simp only [Option.elim_some]
      cases existsAndEq (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [oneBindEq, existsAndFactorOne, Sum.elim_inr, ofNat_pow_mul_add hγ _ true]
    cases existsAndAndOne γ (ActOnDefExistsAnd (st · · κ) (op · · κ)) (Factor boolCubeFinAdd J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases existsAndEq (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end CoreLib.Counting.ParMemStruct
