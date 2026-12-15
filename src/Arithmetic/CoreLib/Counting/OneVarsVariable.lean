module

public import Arithmetic.CoreLib.Counting.MulAddMulCardAddCardEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSEqGtElim2
open NSAux

section vars
variable (Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt : Type)
abbrev Struct26 := Q × R ⊕ Q × (Bool ⊕ finAbbrevEq) ⊕ B × (Bool ⊕ finAbbrevEq) ⊕ B × (R ⊕ X) ⊕ Q × α1 × boolCubeAddOneDefEqGt ⊕ B × α2 × boolCubeAddOneDefEqGt
abbrev VarT := Q × X ⊕ Struct26 Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt
variable {Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt}
def fn280 (q : Q) : R ⊕ X → VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def inrInlDefInrInlBool (q : Q) (t : Bool ⊕ finAbbrevEq) : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt := .inr (.inr (.inl (q, t)))
def inrInlDefVarTEq (b : B) (t : Bool ⊕ finAbbrevEq) : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt := .inr (.inr (.inr (.inl (b, t))))
def inrInlDefInrInlVarT (b : B) (i : R ⊕ X) : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt := .inr (.inr (.inr (.inr (.inl (b, i)))))
def inrInlDefInrDefVarT (q : Q) (i : α1 × boolCubeAddOneDefEqGt) : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def inrDefOneVars (b : B) (i : α2 × boolCubeAddOneDefEqGt) : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def oneVarsVariable {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BoolCube T → ι → F) (j : BoolCube T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt N : Type} {T : ℕ}

def elimEqGt5 (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma elimEq_eq_injective [Val] (e : R ↪ N) : (elimEqGt5 (X := X) e).Injective := fun p p' h => by
  have h1 := (extend_zero_eq_extend e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma eq_gt_elimEq_eq_gt [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    Unary fun z : ι → F => elimEqGt5 e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact eq_gt_extend_eq_unary e (fun r => v (.inl r)) n
  | inr i => exact Unary.aux45 _

def eqOne3 (e : R ↪ N) (z : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F) :
    (Q ⊕ B) × ((Bool ⊕ finAbbrevEq) ⊕ N ⊕ X) ⊕ (Q × α1 ⊕ B × α2) × boolCubeAddOneDefEqGt → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (inrInlDefInrInlBool q t)) (elimEqGt5 e fun i => z (fn280 q i)) p.2)
      fun b => Sum.elim (fun t => z (inrInlDefVarTEq b t)) (elimEqGt5 e fun i => z (inrInlDefInrInlVarT b i)) p.2)
    fun p => p.1.elim (fun q => z (inrInlDefInrDefVarT q.1 (q.2, p.2))) fun b => z (inrDefOneVars b.1 (b.2, p.2))
lemma eq_gt_eqOne [Val] (e : R ↪ N) (k) : Unary fun z : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F => eqOne3 e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact Unary.aux45 _
  · exact haveI : Nonempty (VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt) := ⟨inrInlDefInrInlBool q (.inl true)⟩; eq_gt_elimEq_eq_gt e (fn280 q) n
  · exact Unary.aux45 _
  · exact haveI : Nonempty (VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt) := ⟨inrInlDefVarTEq b (.inl true)⟩; eq_gt_elimEq_eq_gt e (inrInlDefInrInlVarT b) n
  · exact Unary.aux45 _
  · exact Unary.aux45 _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype finAbbrevEq] [Fintype α1] [Fintype α2] [Fintype boolCubeAddOneDefEqGt]

def eq57 {α1 : Type} [Fintype α1] (E : (boolCubeAddOneDefEqGt → F) → GroupRing) (w : α1 × boolCubeAddOneDefEqGt → F) : GroupRing := ∏ j, E fun i => w (j, i)

lemma both_eqGt_prodEq_eq (e : R ↪ N) (E : (boolCubeAddOneDefEqGt → F) → GroupRing) (z : BoolCube T → VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F) :
    both eqGtEqBoolCube (prodEqGtStructureImpSrc E) (fun g => eqOne3 e (z g)) =
      indic (EqGtElimInlTrue (oneVarsVariable inrInlDefInrInlBool z) (oneVarsVariable inrInlDefVarTEq z) (fun j => elimEqGt5 e (oneVarsVariable fn280 z j)) fun j => elimEqGt5 e (oneVarsVariable inrInlDefInrInlVarT z j)) *
        ((∏ j, eq57 E (oneVarsVariable inrInlDefInrDefVarT z j)) * ∏ j, eq57 E (oneVarsVariable inrDefOneVars z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (BoolCube T) Q B).symm
    rw [eqGtEqBoolCube, eq218, impExists_oneLt_iff_impExists (I := fun _ : Unit => BoolCube T × Q ⊕ BoolCube T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, EqGtElimInlTrue]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prodEqGtStructureImpSrc, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def eq58 (cd : ℕ → finAbbrevEq → F) (fn225 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ α1 × boolCubeAddOneDefEqGt → F) → GroupRing)
    (R₁ : ((R ⊕ X) ⊕ α2 × boolCubeAddOneDefEqGt → F) → GroupRing) (z : BoolCube T → VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F) : GroupRing :=
  indic (∀ j, ∑ q, abs3 fn225 (fun r => oneVarsVariable fn280 z q (.inl r)) j ≤ σ) *
    eq44 cd R₀ R₁ (fun q => ¬ And3 σ₁ fn225 fun r => oneVarsVariable fn280 z q (.inl r)) (oneVarsVariable fn280 z) (oneVarsVariable inrInlDefInrInlBool z) (oneVarsVariable inrInlDefVarTEq z) (oneVarsVariable inrInlDefInrInlVarT z)
      (oneVarsVariable inrInlDefInrDefVarT z) (oneVarsVariable inrDefOneVars z)

variable {cd : ℕ → finAbbrevEq → F} {fn225 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ α1 × boolCubeAddOneDefEqGt → F) → GroupRing}
  {R₁ : ((R ⊕ X) ⊕ α2 × boolCubeAddOneDefEqGt → F) → GroupRing}

lemma existsSign (h₀ : ∀ x, ExistsSignTypeEq (R₀ x)) (h₁ : ∀ x, ExistsSignTypeEq (R₁ x)) (z : BoolCube T → VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F) :
    ExistsSignTypeEq (eq58 cd fn225 σ σ₁ R₀ R₁ z) :=
  (ExistsSignTypeEq.indic _).mul ((ExistsSignTypeEq.indic _).mul ((ExistsSignTypeEq.aux5 fun _ => (ExistsSignTypeEq.indic _).mul ((ExistsSignTypeEq.indic _).aux220 (h₀ _))).mul
    (ExistsSignTypeEq.aux5 fun _ => (h₁ _).aux220 (ExistsSignTypeEq.indic _))))

lemma eq277 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → GroupRing) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [eq_gt_elim, eq_gt_one]

theorem indic_sum_abs_le (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (BoolCube T × B))
    (hcd : ∀ a < card (BoolCube T × B), ∀ b < card (BoolCube T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (boolCubeAddOneDefEqGt → F) → GroupRing} (hE : E 0 = 1) {V : (R → F) → (X → F) → GroupRing}
    (h₀ : ∀ κ, And3 σ₁ fn225 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * eq57 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * eq57 E w) (x : BoolCube T → Q × X → F) :
    ∑ u : BoolCube T → Struct26 Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F, eq58 cd fn225 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both eqGtEqBoolCube (prodEqGtStructureImpSrc E) (fun g => eqOne3 e (Sum.elim (x g) (u g))) =
      ∑ κ : BoolCube T × Q → R → F, indic (∀ j, ∑ q, abs3 fn225 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have field7 : ∀ (α1 : Type) [Fintype α1], eq57 E (0 : α1 × boolCubeAddOneDefEqGt → F) = 1 := fun α1 _ => prod_eq_one fun _ _ => hE
  simp only [both_eqGt_prodEq_eq, eq277, eq_gt_one (X := BoolCube T) (S := B) (Λ := α2 × boolCubeAddOneDefEqGt)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : BoolCube T → _ → F, oneVarsVariable fn280 (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      BoolCube T → VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [eq58, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, abs3 fn225 (κ q) j ≤ σ
  swap
  · simp only [indic_eq_zero hκ, zero_mul]
  congr 1
  refine (sum_mul_indic_eqGt (eq_gt_not_and hl hσ hκ) hcd R₀ R₁ (field7 α1) (field7 α2) (elimEq_eq_injective e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem existsFintype_pow_mul_card {w x s₀ s₁ : ℕ} (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : finAbbrevEq ≃ Fin w)
    (h₀ : DefStructImp s₀ R₀) (h₁ : DefStructImp s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ExistsFintypeUnitEq (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (α1 × boolCubeAddOneDefEqGt) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (α2 × boolCubeAddOneDefEqGt)))))) (x * T ^ 2)
      (eq58 (T := T) (Q := Q) (B := B) (eqEq10 e) fn225 σ σ₁ R₀ R₁) := by
  have hw' : card finAbbrevEq = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have fn222 : ∀ (I : Type) [Fintype I], card (BoolCube T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : DefStructImp (x * 2 ^ T) fun y : BoolCube T × ((Q ⊕ B) × (Bool ⊕ finAbbrevEq)) → F =>
      indic (Pred44 (eqEq10 e) (fun (j : BoolCube T × Q) t => y (j.1, .inl j.2, t))
        fun (j : BoolCube T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.fn283
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact aux524 eq_gt_one2 fun y => indic_eq_one ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine aux523 (card_mul e ?_ ?_ (fun _ _ => Unary.aux45 _) fun _ _ => Unary.aux45 _) ?_
    · rw [fn222, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [fn222, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [fn222, fn222, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (ExistsFintypeBoolCube.eqEq8 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).eq_gt_eq_gt2 (κ := VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt) fun p => p.1.elim inrInlDefInrInlBool inrInlDefVarTEq p.2
  have c2 : fn163 (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (α1 × boolCubeAddOneDefEqGt) + 10 * s₀)))
      fun z : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F => ∏ q, indic (z (inrInlDefInrInlBool q (.inl true)) = 1 ↔
        ¬ And3 σ₁ fn225 fun r => z (fn280 q (.inl r))) *
        eqOneIndic R₀ (z (inrInlDefInrInlBool q (.inl true))) (fun i => z (fn280 q i)) fun i => z (inrInlDefInrDefVarT q i) := card_mul_eq_gt_prod fun q => by
    have : Nonempty (VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt) := ⟨inrInlDefInrInlBool q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (mul_card_add_one8 hl (by rw [pow_succ]; omega) (fun _ => Unary.aux45 _) (Unary.aux45 _)).mul
      (mul_card_add_mul h₀ (Unary.aux45 _) (fun _ => Unary.aux45 _) fun _ => Unary.aux45 _)
  have f3 : fn163 (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (α2 × boolCubeAddOneDefEqGt))))
      fun z : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F => ∏ b,
        eqOneElim R₁ (z (inrInlDefVarTEq b (.inl true))) (fun i => z (inrInlDefInrInlVarT b i)) fun i => z (inrDefOneVars b i) := card_mul_eq_gt_prod fun b => by
    have : Nonempty (VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt) := ⟨inrInlDefVarTEq b (.inl true)⟩
    exact mul_add_mul_card_add_card_eq h₁ (Unary.aux45 _) (fun _ => Unary.aux45 _) fun _ => Unary.aux45 _
  refine ((ExistsFintypeBoolCube.ofData (eq_gt_indic_sum_boolCube_abs_one (σ := σ) hl hR (κ := fun (z : VarT Q B R X finAbbrevEq α1 α2 boolCubeAddOneDefEqGt → F) q r => z (fn280 q (.inl r)))
    fun _ _ => Unary.aux45 _)).mul (c1.mul (ExistsFintypeBoolCube.loc2 (c2.mul f3)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [eq58, eq44, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (BoolCube T)))]
  rfl

end NSEqGtElim2

open NSAux NSEqGtElim2 in
theorem struct_zero_pow_mul [Val] {P : FrameDefFintype} {k σ₁ nR T field54 x : ℕ} {f3 sz : Bool → ℕ} {X boolCubeAddOneDefEqGt Q R : Type} [Fintype X] [Fintype boolCubeAddOneDefEqGt]
    [Fintype Q] [Fintype R] {E : (boolCubeAddOneDefEqGt → F) → GroupRing} {f : (X → F) → GroupRing} {fn225 : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → GroupRing} (hV : EqSomeImpLeOne P k f fn225 V) (hR : card R ≤ nR)
    (h : ∀ le24, ∃ f4 : ((R ⊕ X) ⊕ Fin (f3 le24) × boolCubeAddOneDefEqGt → F) → GroupRing, DefStructImp (sz le24) f4 ∧ (∀ x, ExistsSignTypeEq (f4 x)) ∧
      ∀ κ, le24 = true ∨ And3 σ₁ fn225 κ → ∀ x,
        V κ x = ∑ w, f4 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (field54 * 2 ^ T))
    (h3 : (card Q + field54 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    fn153 P.Struct60 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + f3 false * card boolCubeAddOneDefEqGt + nR + (k + 1) * T) +
            field54 * (sz true + f3 true * card boolCubeAddOneDefEqGt + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + f3 false * card boolCubeAddOneDefEqGt + 3 * T) + field54 * (nR + card X + f3 true * card boolCubeAddOneDefEqGt + 3 * T)⟩
      (prodEqGtStructureImpSrc (T := T) (J := Q) f) (both (eqGtEqBoolCube (J := Q ⊕ Fin field54) (finAbbrevEq := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodEqGtStructureImpSrc (J := Q × Fin (f3 false) ⊕ Fin field54 × Fin (f3 true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left field54 hR
  have fn222 : card (BoolCube T × Fin field54) = field54 * 2 ^ T := by simp [mul_comm]
  have hW : field54 ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨Struct26 Q (Fin field54) R X (Fin T ⊕ Fin T) (Fin (f3 false)) (Fin (f3 true)) boolCubeAddOneDefEqGt, inferInstance,
    eq58 (eqEq10 finSumFinEquiv) fn225 P.σ σ₁ R₀ R₁, eqOne3 e, ?_,
    (existsFintype_pow_mul_card hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (existsSign s₀ s₁ z).nrm_le2, (existsSign s₀ s₁ z).f670928⟩, eq_gt_eqOne e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left field54 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      f3 false * card boolCubeAddOneDefEqGt = u, f3 true * card boolCubeAddOneDefEqGt = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm field54, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BoolCube T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : BoolCube T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => ExistsSignTypeEq.one_one.f670928) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodEqGtStructureImpSrc, Fintype.prod_prod_type]
    · rw [indic_sum_abs_le hV.1 (fn222 ▸ h2) (injective_eqEq_eq _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [fn222, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end CoreLib.Counting
