module

public import Arithmetic.CoreLib.Counting.FinBoolFin
public import Arithmetic.CoreLib.Counting.AlgPowMulAddMul
public import Arithmetic.CoreLib.Counting.CardFinDivLt

@[expose] public section

namespace CoreLib.Counting.NSAux.NSEqZeroOr
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : FintypeZeroFinFintype} {D arg74 X Λ R : Type} [Fintype D] [Fintype arg74] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : fn298 D arg74 → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : fn298 D arg74 → X → (R → F) → ℕ} {V : (R → F) → (𝒜.fn286 → 𝒜.W) → GroupRing}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (abbrevDivNotEq D arg74 × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : abbrevDivNotEq D arg74)
def fn190 (j : Fin z) : bool2 := fun b => ω (bit ((g, o), j) b)
def defPredRowEq : boolImpDef :=
  (defPredImp (n · · ω) o g, fun row => o097893 (OneLtAnd row (field31 (defPredImp (n · · ω) o g)) fun j => eqEq10 (fn190 bit o ω g j)))
def mulLe : ℕ := o097893 fun j : Fin z => j < field31 (defPredImp (n · · ω) o g) ∧ (eqEq10 (fn190 bit o ω g j)).isRight

variable {n} {Γ : Struct51 (Fin z) z}
lemma algPow_card_abbrevDiv_mul (hn : ∀ k o, AlgPowAdd Γ c (n k o)) :
    AlgPowAdd Γ (card (abbrevDivNotEq D arg74) * (14 * c + 1400 + 2) + (14 * c + 1400)) (defPredRowEq n bit o) := by
  refine AlgPowAdd.piProd fun g => ?_
  have len : AlgPowAdd Γ _ fun ω => defPredImp (n · · ω) o g := (hn (oneInlFalse g) o).paired (hn (oneInlTrueOneInr g) o)
  exact (len.paired (AlgPowAdd.piProd fun row => len.algPow_mul_add_mul (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < field31 s ∧ t.2 < elimEqGtEqCond row (eqEq10 b)) (Struct50.fin.aux5 (Struct50.fn274 _)))).mono (by simp; omega)
end data

def indicPredMul (π : D → Equiv.Perm X) (cl : fn298 D arg74 → Bool → Fin 𝒜.z → Λ) (n : fn298 D arg74 → X → (R → F) → ℕ)
    (bit : (abbrevDivNotEq D arg74 × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → GroupRing)
    (ω : R → F) (a : X × fn297 D arg74 → Λ → 𝒜.W) : GroupRing :=
  indic (Pred41 π cl (n · · ω) a) * ∏ g, ∏ o, indicMulProd (𝓦 := 𝒜.addAbbrevFintypeZero) ψ (field31 (defPredImp (n · · ω) o g))
    (addMul2 cl g (defPredImp (n · · ω) o g)) (fun j => eqEq10 (fn190 bit o ω g j))
    (∀ j : Fin 𝒜.z, ImpValidAnd (j < field31 (defPredImp (n · · ω) o g)) (fn190 bit o ω g j)) fun v => a (oneDefLemmaInjective π g v o)

abbrev elimEqGtElimEq {U : Type} (fn225 : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim fn225 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma aux294 {fn225 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → GroupRing} (ok : 𝒜.IsValid)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, Struct6 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : EqSomeImpLeOne 𝒜.P 𝒜.k 𝒜.f fn225 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × fn297 D arg74) * 𝒜.Γ.fn65 c ≤ 𝒜.nb) (h3 : card ((abbrevDivNotEq D arg74 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : Imp4 𝒜 c N (And3 𝒜.σ₁ fn225) V fun ω (a : X × fn297 D arg74 → Λ → 𝒜.W) => indic (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (fn37 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (fn37 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', EqSomeImpLeOne 𝒜.P (𝒜.k + 1) 𝒜.f (elimEqGtElimEq (U := (abbrevDivNotEq D arg74 × X) × Fin 𝒜.z) fn225 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      Imp4 (𝒜.next 1) c N (And3 𝒜.σ₁ (elimEqGtElimEq fn225 (𝒜.P.i₀ + 𝒜.k))) V'
        (indicPredMul (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := Imp4.aux29 (U := (abbrevDivNotEq D arg74 × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => Pred41 π cl (n · · κ) a) _
    (fun κ a u => actElimInl (ψ · (fn129 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < field31 (defPredImp (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => mul8 (ψ · (fn129 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < field31 (defPredImp (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => struct_act_imp_actElim (ok.1 ▸ hψ _)) (fun κ a u => actElim_act_eq_sum) (fun κ a u b => mul_act_eq_zero) h1 h2 h3
    (h.congr fun κ a => by rw [prod_indic_eq_indic, indic_mul_indic_eq_indic_and]; exact (indic_eq_indic (one_zero_eq_one (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [indicPredMul, Fintype.prod_prod_type (α₁ := abbrevDivNotEq D arg74 × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (prod_fin_mul_eq _).symm)

variable {bit : (abbrevDivNotEq D arg74 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma algPow_mul_add_eq (A : rowBoolImp 𝒜.W) (o : X) (hμ : AlgPowAdd 𝒜.Γ c₁ (defPredRowEq n bit o)) (g : abbrevDivNotEq D arg74) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    AlgPowAdd 𝒜.Γ (19 * c₁ + 6000) fun ω => elimEqGt18 (𝓦 := 𝒜.addAbbrevFintypeZero) A (!opt (defPredRowEq n bit o ω)) (field31 (defPredImp (n · · ω) o g))
      (addMul2 cl g (defPredImp (n · · ω) o g)) (fun j => eqEq10 (fn190 bit o ω g j))
      (∀ j : Fin 𝒜.z, ImpValidAnd (j < field31 (defPredImp (n · · ω) o g)) (fn190 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.algPow_mul_add_mul (fun j => bit ((g, o), j)) (fun j s b => ¬ ImpValidAnd (j < field31 (s g).1) b) Struct50.fin).map
      fun m _ => indic (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have field161 := AlgPowAdd.piProd fun i : Fin 8 => hμ.algPow_mul_add_mul (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < field31 (s g).1 ∧ t.2 < elimEqGtEqCond (!opt s) (eqEq10 b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (Struct50.fin.aux5 (Struct50.fn274 _))
    refine ((((hμ.paired (AlgPowAdd.algPow_card_mul_add (bit ((g, o), j)))).paired field161).map fun s => eqZeroOr (𝓦 := 𝒜.addAbbrevFintypeZero) A (!opt s.1.1)
      (field31 (s.1.1 g).1) (addMul2 cl g (s.1.1 g).1) v j (eqEq10 s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [elimEqGt18, Option.elim, fn262, ← o097893_eq]; rfl

lemma fn114 {A : rowBoolImp 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → GroupRing} (hA : ∀ row s side, 𝒜.Pred7 _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condOneCond row side p.1) p.2) θ))
    (hμ : ∀ o, AlgPowAdd 𝒜.Γ c₁ (defPredRowEq n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : Imp4 𝒜 c N G V (indicPredMul π cl n bit ψ)) :
    Imp4 𝒜 (c + card (abbrevDivNotEq D arg74 × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (abbrevDivNotEq D arg74) * card X)) G V
      fun ω a => indic (PredEqGt π cl (n · · ω) (defPredRowEq n bit · ω) (fun o => opt (defPredRowEq n bit o ω)) a) := by
  refine (Imp4.imp_add_card_add (ElimTrueEq := fun ω a => indic (Pred41 π cl (n · · ω) a)) ((Struct50.fn274 Bool).aux5 Struct50.fin) ?_ (oneDefLemmaInjective π) (oneDef_injective π)
    (fun g o v u => ?_) (fun g o => algPow_mul_add_eq A o (hμ o) g)
    (fun g o ω => predAnd_eq_bool_fin (𝓦 := 𝒜.addAbbrevFintypeZero) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (indic_mul_indic_eq_indic_and ..).symm
  · have := 𝒜.hz.out; simp [Struct50]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => EqZeroOr (field31 (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := field_defPred_mul_le (n := (n · · ω)) o g; have := hn (oneInlFalse g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (oneInlFalse g) o ω ≤ B := le_trans (by rw [sum_eq_sum_divNot]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, field31 (defPredImp (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (oneInlFalse g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (field_defPred_mul_le (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma algPow_card_divNot_mul {μ : X → (R → F) → abbrevDivNotEq D arg74 → boolImpDef} {op : X → (R → F) → Bool} (hn : ∀ k o, AlgPowAdd 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, AlgPowAdd 𝒜.Γ c₁ (μ o)) (ho : ∀ o, AlgPowAdd 𝒜.Γ c₁ (op o)) (q p o) :
    AlgPowAdd 𝒜.Γ (card (divNotOne D arg74) * (c₁ + 2) + 3 * c₁ + 4) fun ω => field34 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((AlgPowAdd.piProd fun k : divNotOne D arg74 => hn k o).paired ((ho o).paired (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => eqZeroOneRcases cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).paired (ho o)).mono (by omega)).map fun s => mulEqGt cl s.1 s.2 g p

lemma imp_card_add_mul {μ : X → (R → F) → abbrevDivNotEq D arg74 → boolImpDef} {op : X → (R → F) → Bool} (ho : ∀ o, AlgPowAdd 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = defPredImp (n · · ω) o g)
    (h : Imp4 𝒜 c N G V fun ω a => indic (PredEqGt π cl (n · · ω) (μ · ω) (op · ω) a)) :
    Imp4 𝒜 (card (fn297 D arg74 × fn297 D arg74) + c + 2 * c₁ + 414) N G V fun ω (a : X → fn221 D arg74 Λ 𝒜.z → 𝒜.W) =>
      indic (∀ q o p (j : Fin 𝒜.z), j < (field34 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (elimEqGtCondEqGt π q (field34 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((field34 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (elimEqGtCondEqGt π q (field34 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((field34 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.fam (fun ω x => eqGtAbsTrueOne π (op x.1 ω) x) (fun y => ((eqGt13 π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [eqGtAbsTrueOne])
    fun y => (ho ((eqGt13 π y.2.2)⁻¹ y.1)).map fun s => eqGtAbsTrueOne π s ((eqGt13 π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => indic_eq_indic (fin_lt_field_one (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {fn225 : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma and_eq_gt_inl2 (h : And3 σ (elimEqGtElimEq fn225 i) ω) : And3 σ fn225 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma o097893_eq_gt_inr (h : And3 σ (elimEqGtElimEq fn225 i) ω) (b : Bool) : o097893 (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma le_mul_mul {σ : ℕ} {ω : R → F} (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, mulLe n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, mulLe n bit o ω g ≤ ∑ b, o097893 fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [mulLe, o097893_eq_sum_one, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (inl_false_eq_one h0.2) (by simp [fn190, *])
  have all : ∑ o, ∑ g, mulLe n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, o097893 fun u => ω (bit u (.inl b)) = 1 := by
      simp only [o097893_eq_sum_o097893_eq_gt (α := abbrevDivNotEq D arg74 × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * mulLe n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((o097893_le_o097893 fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma sum_field_defPred_bit {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((field34 π cl (n · · ω) (defPredRowEq n bit · ω) (fun o => opt (defPredRowEq n bit o ω)) q p o).eqEq14 : ℝ)) ^ 2 / eq6 q ≤
      (1 + δ) * (Ψ / 640 + card (abbrevDivNotEq D arg74) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((field34 π cl (n · · ω) (defPredRowEq n bit · ω) (fun o => opt (defPredRowEq n bit o ω)) q p o).eqEq14 : ℝ)) ^ 2 /
      eq6 q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (abbrevDivNotEq D arg74)) +
        (1 + δ⁻¹) * ∑ g, (mulLe n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := opt_div_le_one hδ (defPredRowEq n bit o ω) (mulLe n bit o ω) fun g =>
      le_and_o097893_oneLt (c := field31 (defPredImp (n · · ω) o g))
        (by have := field_defPred_mul_le (n := (n · · ω)) o g; have := hn (oneInlFalse g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : divNotOne D arg74, (n k o ω : ℝ) ^ 2 := by positivity
    rw [sum_field_eqEq_pow, sum_eq_sum_divNot]
    simp only [defPredRowEq, defPredImp] at h1 ⊢
    linarith
  have mul_abs_pred_true : ∑ o, ∑ g, (mulLe n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast le_mul_mul h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end CoreLib.Counting.NSAux.NSEqZeroOr
