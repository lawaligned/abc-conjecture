import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero
import Arithmetic.ExplicitBounds.NSFactPrimeLt.Lemmas2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)
open CoreLib.JetTheory.TransferProp (numAtoms)

variable [Pred13]

namespace NSAnd7

private theorem numAtoms_eq_numAtoms_add_numAtoms {α : Type} (a b : Term α) : numAtoms (a ⊓ b) = numAtoms a + numAtoms b := rfl
private theorem numAtoms_atom_eq_one {α : Type} (a : α) : numAtoms (Term.atom a) = 1 := rfl
private theorem allAtoms_iff_allAtoms_and_allAtoms {α : Type} (q : α → Prop) (a b : Term α) : (a ⊓ b).AllAtoms q ↔ a.AllAtoms q ∧
    b.AllAtoms q := Iff.rfl

private theorem numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms {α : Type} (x₀ : Term α) : ∀ l : List (Term α), numAtoms (Term.foldrSupDef x₀ l) = numAtoms x₀ +
    (l.map numAtoms).sum
  | [] => by simp [Term.foldrSupDef]
  | a :: l => by
    have ih := numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms x₀ l
    simp only [Term.foldrSupDef] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, numAtoms, ih]
    omega

theorem foldrSup_allAtoms_allAtoms_allAtoms {α : Type} {q : α → Prop} (x₀ : Term α) (h₀ : x₀.AllAtoms q) :
    ∀ l : List (Term α), (∀ w ∈ l, w.AllAtoms q) → (Term.foldrSupDef x₀ l).AllAtoms q
  | [], _ => by simpa [Term.foldrSupDef] using h₀
  | a :: l, h => by
    have ih := foldrSup_allAtoms_allAtoms_allAtoms x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [Term.foldrSupDef] at ih ⊢
    simp only [List.foldr_cons, Term.AllAtoms]
    exact ⟨h a (by simp), ih⟩

private theorem numAtoms_le_one_add {ι V : Type} (o : V) (r : Rule ι V) (c : ℕ) (h : ∀ f ∈ r.pl, numAtoms f.P ≤ c) :
    numAtoms (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (Factor ι V), (∀ f ∈ L, numAtoms f.P ≤ c) →
      ((L.map fun f => f.P ⊓ Term.atom (Constraint.t o {f.ϖ} (f.g + r.θ))).map numAtoms).sum ≤ L.length *
          (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, numAtoms_eq_numAtoms_add_numAtoms, numAtoms_atom_eq_one]
      nlinarith
  unfold Rule.K
  rw [numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms, numAtoms_atom_eq_one]
  exact Nat.add_le_add_left (key r.pl h) 1

private theorem allAtoms {ι V : Type} (o : V) (r : Rule ι V) (q : Constraint ι V → Prop) (hc : q
    (Constraint.c r.ω r.γ))
    (h10 : ∀ f ∈ r.pl, f.P.AllAtoms q ∧ q (Constraint.t o {f.ϖ} (f.g + r.θ))) : (r.K o).AllAtoms q := by
  unfold Rule.K
  refine foldrSup_allAtoms_allAtoms_allAtoms (q := q) (Term.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (allAtoms_iff_allAtoms_and_allAtoms q _ _).2 ⟨(h10 f hf).1, (h10 f hf).2⟩

section le_and_div_le
variable {k s : ℕ}

private theorem zero_lt_oneDiv2 (hk : 1 ≤ k) : 0 < NSAux11.oneDivMul2 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold NSAux11.oneDivMul2; positivity

private theorem oneDiv_le_one (hk : 1 ≤ k) : NSAux11.oneDivMul2 k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold NSAux11.oneDivMul2
  rw [div_le_one (by positivity)]
  nlinarith

private theorem zero_le_eqZero4 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ NSAux11.eqZeroOneDivMul k s j := by
  have he := zero_lt_oneDiv2 hk
  unfold NSAux11.eqZeroOneDivMul NSAux11.powAddDefEqZeroEq
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

private theorem eqZero_le_one2 (hk : 1 ≤ k) (j : ℕ) : NSAux11.eqZeroOneDivMul k s j ≤ 1 := by
  have he0 := zero_lt_oneDiv2 hk
  have he1 := oneDiv_le_one hk
  have h6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold NSAux11.eqZeroOneDivMul NSAux11.powAddDefEqZeroEq
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ NSAux11.oneDivMul2 k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : NSAux11.oneDivMul2 k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (NSAux11.oneDivMul2 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem zero_le_eqZero3 (hk : 1 ≤ k) : 0 ≤ NSAux11.eqZeroOneMul k s := by
  unfold NSAux11.eqZeroOneMul
  exact div_nonneg (mul_nonneg (zero_le_eqZero4 hk 1) (zero_lt_oneDiv2 hk).le) (by positivity)

theorem eqZero_le_one (hk : 1 ≤ k) : NSAux11.eqZeroOneMul k s ≤ 1 := by
  have h6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold NSAux11.eqZeroOneMul
  rw [div_le_one (by positivity)]
  have := mul_le_mul (eqZero_le_one2 (s := s) hk 1) (oneDiv_le_one hk) (zero_lt_oneDiv2 hk).le zero_le_one
  nlinarith

private theorem zero_le_oneAdd2 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ NSAux11.oneAddMulSubMul k s j :=
  mul_nonneg (by positivity) (zero_le_eqZero3 hk)

private theorem oneAdd_le_one_add (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : NSAux11.oneAddMulSubMul k s j ≤ 1 + 2 * k := by
  unfold NSAux11.oneAddMulSubMul
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := zero_le_eqZero3 (s := s) hk
  have h3 := eqZero_le_one (s := s) hk
  nlinarith [mul_nonneg
      (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - NSAux11.eqZeroOneMul k s)]

private theorem def_le (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : NSAux11.def5 k s j G ≤ k :=
    by
  unfold NSAux11.def5 NSAux11.mulEqZeroSub
  have hc := eqZero_le_one2 (s := s) hk j
  have hc' := zero_le_eqZero4 (s := s) hk (j - 1)
  have hθ := zero_le_eqZero3 (s := s) hk
  have h10 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h11 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith
      [mul_nonneg h10
          (by linarith : (0 : ℝ) ≤ 2 * NSAux11.eqZeroOneDivMul k s
              (j - 1) + 4 * NSAux11.eqZeroOneMul k s),
    mul_le_mul_of_nonneg_left hc h10]

private theorem zero_le_eqZero2 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ NSAux11.eqZeroMulAdd k s j
    γ' := by
  unfold NSAux11.eqZeroMulAdd
  have := mul_nonneg (zero_le_eqZero4 (s := s) hk j) hγ
  have := zero_le_oneAdd2 (s := s) hk j
  have := zero_le_eqZero3 (s := s) hk
  linarith

private theorem eqZero_le_pow_add (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤
    (k : ℝ) ^ 2) :
    NSAux11.eqZeroMulAdd k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold NSAux11.eqZeroMulAdd
  have := mul_le_mul (eqZero_le_one2 (s := s) hk j) hγ' hγ zero_le_one
  have := oneAdd_le_one_add hk hs j
  have := eqZero_le_one (s := s) hk
  linarith

private theorem add_le_add_mul_add (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) *
    (W + G + 3) := by
  nlinarith

end le_and_div_le


section eqGt7
variable {ι V : Type}
private theorem constraint_isValid_iff_nonempty (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (Constraint.t z T θ : Constraint ι V).IsValid R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
private theorem constraint_isValid_iff_le (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (Constraint.c ω γ : Constraint ι V).IsValid R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R :=
        Iff.rfl
private theorem constraint_within (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (Constraint.c ω γ : Constraint ι V).Within A := trivial
end eqGt7

section eqStructEq
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private def absNeInr (ι : Type) (s B : ℕ) : Set (NSAux11.PointBounds ι s B) := {v | ∀ i, v ≠ .inr (.inl
    i)}

private def And3 (ι κ φ : Type) (s B k : ℕ) (a : Constraint (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι
    s B)) : Prop :=
  a.IsValid (Pred13.sz k) ∧ a.Within (absNeInr ι s B)

private theorem inl_pointBounds_mem_absNe (B : ℕ) : (Sum.inl () : NSAux11.PointBounds ι s B) ∈ absNeInr ι s B :=
    by simp [absNeInr]
private theorem inr_pointBounds_mem_absNe (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : NSAux11.PointBounds ι s B) ∈ absNeInr ι s B := by simp [absNeInr]

theorem inr_struct_mem_filterEq2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    ()))) : NSAux11.Struct16 ι κ φ s) ∈ NSAux11.filterEqGtAbsInr κ i := by
  simp [NSAux11.filterEqGtAbsInr]
theorem inr_struct_mem_filterEq : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : NSAux11.Struct16 ι κ φ s) ∈
    NSAux11.filterEqGt2 κ := by
  simp [NSAux11.filterEqGt2]

private theorem div_le_maxOne_and (hR : 3 ≤ Pred13.sz k) (x : ImpFinImpFinMul ι φ s k) (l : ι) :
    2 / (Pred13.sz k : ℝ) ≤ (maxOneGe x l : ℝ) ∧ (maxOneGe x l : ℝ) ≤ 1 - 1 / (Pred13.sz k : ℝ) :=
        by
  have fn94 : (x.1 l : ℕ) < Pred13.sz k := (x.1 l).isLt
  have h10 : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ Pred13.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ Pred13.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxOneGe x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (Pred13.sz k : ℝ) := by
    rw [maxOneGe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have h8 : (0 : ℝ) < Pred13.sz k := by exact_mod_cast (show 0 < Pred13.sz k by omega)
  have h11 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast h10
  have h14 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ Pred13.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right h11 h8.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one h8]
  exact h14

private theorem exists_eq_maxOne_or (x : ImpFinImpFinMul ι φ s k) (l : NSAux11.Struct16 ι κ φ s) : (∃ l',
    fn96 x l = maxOneGe x l') ∨ fn96 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

private theorem div_le_and_le (hR : 3 ≤ Pred13.sz k) (x : ImpFinImpFinMul ι φ s k)
    (l : NSAux11.Struct16 ι κ φ s) :
    2 / (Pred13.sz k : ℝ) ≤ (fn96 x l : ℝ) ∧ (fn96 x l : ℝ) ≤ 1 := by
  have h8 : (0 : ℝ) < Pred13.sz k := by exact_mod_cast (show 0 < Pred13.sz k by omega)
  have h9 : (3 : ℝ) ≤ Pred13.sz k := by exact_mod_cast hR
  rcases exists_eq_maxOne_or x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := div_le_maxOne_and hR x l'
    have hp : 0 ≤ 1 / (Pred13.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one h8]; linarith, le_rfl⟩

private theorem le_one16 (hR : 3 ≤ Pred13.sz k) (x : ImpFinImpFinMul ι φ s k)
    (l : NSAux11.Struct16 ι κ φ s) : fn96 x l ≤ 1 := by
  have := (div_le_and_le hR x l).2
  exact_mod_cast this

private theorem zero_le_oneDiv_and_oneDiv_le_pow (hk : 1 ≤ k) (x : ImpFinImpFinMul ι φ s k)
    (i : Fin s) : 0 ≤ oneDivVariable x i ∧ oneDivVariable x i ≤ (k : ℝ) ^ 2 := by
  have h8 : (0 : ℝ) < Pred13.sz k :=
      by exact_mod_cast (show 0 < Pred13.sz k by have := Pred13.le24 k; omega)
  have fn94 : (x.2.1 i : ℕ) ≤ k * k * Pred13.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have h10 : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * Pred13.sz k := by
    rw [sq]; exact_mod_cast fn94
  unfold oneDivVariable
  exact ⟨by positivity, by rw [div_le_iff₀ h8]; exact h10⟩


private theorem numAtoms_foldrSup_term_constraint (i : Fin s) :
    numAtoms (foldrSupAtomInrEqGt κ n i : Term (Constraint (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s
            (NSAux11.cardFin ι n s k)))) = 1 +
            (cardFin ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → Term (Constraint (NSAux11.Struct16 ι κ φ s)
      (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)))),
      (∀ b, numAtoms (f b) = 1) → ((L.map f).map numAtoms).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold foldrSupAtomInrEqGt
  rw [numAtoms_foldrSup_eq_numAtoms_add_map_numAtoms, numAtoms_atom_eq_one, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]

private theorem eq_foldrSup_atomInl_and (x : ImpFinImpFinMul ι φ s k) (i : Fin s) (P : Term (Constraint (NSAux11.Struct16 ι κ
    φ s) (NSAux11.PointBounds ι s
    (NSAux11.cardFin ι n s k))))
    {f : Factor (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k))} (hf : f ∈
        (eqInrInl κ n x i P).pl) :
    f.P = P ⊓ foldrSupAtomInrEqGt κ n i ⊓ NSAux11.atomInlFilterEq κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = NSAux11.def5 k s j (x.2.2.1
          i f') := by
  simp only [eqInrInl, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

private theorem eqInr_length_le (hφ : Fintype.card φ ≤ k) (x : ImpFinImpFinMul ι φ s k) (i : Fin s)
    (P : Term (Constraint (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)))) :
        (eqInrInl κ n x i P).pl.length ≤ k := by
  simp only [eqInrInl, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

private theorem numAtoms_eqInr_inl_le (hφ : Fintype.card φ ≤ k) (x : ImpFinImpFinMul ι φ s k) (i : Fin s)
    (P : Term (Constraint (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)))) :
    numAtoms ((eqInrInl κ n x i P).K (.inl ())) ≤ 1 + k * (numAtoms P + (1 +
            (cardFin ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := numAtoms_le_one_add (Sum.inl ()) (eqInrInl κ n x i P) (numAtoms P + (1 +
      (cardFin ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(eq_foldrSup_atomInl_and x i P hf).1, numAtoms_eq_numAtoms_add_numAtoms, numAtoms_eq_numAtoms_add_numAtoms, numAtoms_foldrSup_term_constraint]; exact le_rfl)
  have hl := eqInr_length_le (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem absZero_add_one_eq_lt_absZero_eqInr (x : ImpFinImpFinMul ι φ s k) (j : ℕ) : absZeroEqGtAtomInl κ n x (j + 1) =
    if h : j < s then absZeroEqGtAtomInl κ n x j ⊓ eqInrAbsZeroInl κ n x ⟨j, h⟩ else absZeroEqGtAtomInl κ n x j := rfl

private theorem numAtoms_absZero_add_one (hφ : Fintype.card φ ≤ k) (x : ImpFinImpFinMul ι φ s k) :
    ∀ j : ℕ,
    numAtoms (absZeroEqGtAtomInl κ n x j) + (1 + (cardFin ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (cardFin ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := numAtoms_absZero_add_one hφ x j
    rw [absZero_add_one_eq_lt_absZero_eqInr]
    split_ifs with h
    · rw [numAtoms_eq_numAtoms_add_numAtoms]
      have hK : numAtoms (eqInrAbsZeroInl κ n x ⟨j, h⟩) ≤
          1 + k * (numAtoms (absZeroEqGtAtomInl κ n x j) + (1 + (cardFin ι n s k + 1) ^ Fintype.card ι) + 2) :=
        numAtoms_eqInr_inl_le hφ x ⟨j, h⟩ (absZeroEqGtAtomInl κ n x j)
      calc numAtoms (absZeroEqGtAtomInl κ n x j) + numAtoms (eqInrAbsZeroInl κ n x ⟨j, h⟩) + (1 +
             (cardFin ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (numAtoms (absZeroEqGtAtomInl κ n x j) + (1 +
              (cardFin ι n s k + 1) ^ Fintype.card ι) + 3) := add_le_add_mul_add _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (cardFin ι n s k + 1) ^ Fintype.card ι) + 4)) :=
            Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (cardFin ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem numAtoms_absZero_eq_one (x : ImpFinImpFinMul ι φ s k) : ∀ j : ℕ, numAtoms
    (absZeroEqGtAtomInl κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then numAtoms (eqInrAbsZeroInl κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, absZero_add_one_eq_lt_absZero_eqInr]
    split_ifs with h
    · rw [numAtoms_eq_numAtoms_add_numAtoms, numAtoms_absZero_eq_one x j]; omega
    · rw [numAtoms_absZero_eq_one x j]; omega

private theorem mul_pow_add_pow_add_pow (hL : LePosZero ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : ImpFinImpFinMul ι φ s k) : ((List.finRange s).map fun i => numAtoms
        (eqInrAbsZeroInl κ n x i)).sum ≤ Pred13.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, numAtoms (eqInrAbsZeroInl κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then numAtoms (eqInrAbsZeroInl κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then numAtoms (eqInrAbsZeroInl κ n x ⟨i,
        h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := numAtoms_absZero_eq_one (κ := κ) (n := n) x s
  have h3 := numAtoms_absZero_add_one (κ := κ) (n := n) hφ x s
  have hB := hL.fn129
  omega

section Sec26
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Pred13.sz k) (h9 : 3 ≤ Pred13.sz k)
include hk hR

private theorem atomInl_term_constraint_struct : (NSAux11.atomInlFilterEq κ n : Term (Constraint (NSAux11.Struct16 ι κ φ
    s) (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)))).AllAtoms
    (And3 ι κ φ s (NSAux11.cardFin ι n s k) k) :=
  ⟨(constraint_isValid_iff_nonempty _ _ _ _).2 ⟨⟨_, inr_struct_mem_filterEq⟩, zero_le_eqZero3 hk,
      by nlinarith [eqZero_le_one (s := s) hk]⟩, inl_pointBounds_mem_absNe _⟩

private theorem foldrSup_term_constraint_struct (i : Fin s) :
    (foldrSupAtomInrEqGt κ n i : Term (Constraint (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s (NSAux11.cardFin ι
        n s k)))).AllAtoms (And3 ι κ φ s
        (NSAux11.cardFin ι n s k) k) := by
  have h0 := zero_le_eqZero3 (s := s) hk
  have h1 := eqZero_le_one (s := s) hk
  unfold foldrSupAtomInrEqGt
  refine foldrSup_allAtoms_allAtoms_allAtoms (q := And3 ι κ φ s (NSAux11.cardFin ι n s k) k) _ ?_ _ ?_
  · exact ⟨(constraint_isValid_iff_nonempty _ _ _ _).2 ⟨⟨_, inr_struct_mem_filterEq2 i⟩, by linarith, by nlinarith⟩, inr_pointBounds_mem_absNe _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(constraint_isValid_iff_nonempty _ _ _ _).2 ⟨⟨_, inr_struct_mem_filterEq2 i⟩, by linarith, by nlinarith⟩, inr_pointBounds_mem_absNe _ i _⟩

include hs h9 in
private theorem eqInr_inl_allAtoms_and (x : ImpFinImpFinMul ι φ s k) (i : Fin s) (P : Term (Constraint
    (NSAux11.Struct16 ι κ φ s)
    (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k))))
    (hP : P.AllAtoms (And3 ι κ φ s (NSAux11.cardFin ι n s k) k)) :
    ((eqInrInl κ n x i P).K (.inl ())).AllAtoms (And3 ι κ φ s (NSAux11.cardFin ι n s k) k) := by
  have h0 := zero_le_eqZero3 (s := s) hk
  have h1 := eqZero_le_one (s := s) hk
  have hg := zero_le_oneDiv_and_oneDiv_le_pow hk x i
  apply allAtoms
  · refine ⟨(constraint_isValid_iff_le _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩,
      constraint_within _ _ _⟩
    · show memFilterEqZero κ x i l ≤ 1
      unfold memFilterEqZero
      split_ifs
      exacts [le_one16 h9 x l, zero_le_one]
    · show 1 / 2 ≤ memFilterEqZero κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold memFilterEqZero
      rw [if_pos (inr_struct_mem_filterEq2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact zero_le_eqZero2 hk _ hg.1
    · exact (eqZero_le_pow_add hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := eq_foldrSup_atomInl_and x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, foldrSup_term_constraint_struct hk hR i⟩, atomInl_term_constraint_struct hk hR⟩
    · have hG := def_le (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(constraint_isValid_iff_nonempty _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inl_pointBounds_mem_absNe _⟩
      · show 0 ≤ f.g + NSAux11.eqZeroOneMul k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + NSAux11.eqZeroOneMul k s ≤ _
        rw [hgf]
        nlinarith

include hs h9 in
private theorem absZero_allAtoms_and_cardFin (x : ImpFinImpFinMul ι φ s k) : ∀ j : ℕ, (absZeroEqGtAtomInl κ n x j).AllAtoms
    (And3 ι κ φ s (NSAux11.cardFin ι n s k) k)
  | 0 => atomInl_term_constraint_struct hk hR
  | j + 1 => by
    rw [absZero_add_one_eq_lt_absZero_eqInr]
    split_ifs with h
    · exact (allAtoms_iff_allAtoms_and_allAtoms _ _ _).2 ⟨absZero_allAtoms_and_cardFin x j, eqInr_inl_allAtoms_and hk hs hR h9 x ⟨j, h⟩ _
        (absZero_allAtoms_and_cardFin x j)⟩
    · exact absZero_allAtoms_and_cardFin x j
end Sec26

end eqStructEq

end NSAnd7

theorem fintypeCard3 : FintypeCardLe5 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ Pred13.sz k := by
    have := Pred13.le24 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ Pred13.sz k := by nlinarith
  have h9 : 3 ≤ Pred13.sz k := by nlinarith
  have h10 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Pred13.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ Pred13.sz k
      by omega), (show 0 < Pred13.sz k
      by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (NSAux11.Struct16 ι κ φ s) ≤ Pred13.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < NSAux11.absInrInl ι κ φ n s l ∧ NSAux11.absInrInl ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((Pred13.sz k : ℕ) : ℝ) ≤ (fn96 x l : ℝ) ∧ (fn96 x l : ℝ) ≤ 2 - 1 /
        ((Pred13.sz k : ℕ) : ℝ)
    have h := NSAnd7.div_le_and_le h9 x l
    have h8 : (1 : ℝ) ≤ Pred13.sz k := by exact_mod_cast (show 1 ≤ Pred13.sz k by omega)
    have : 1 / ((Pred13.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h8
    exact ⟨h.1, by linarith [h.2]⟩
  · exact NSAnd7.inl_pointBounds_mem_absNe _
  · show (((List.finRange s).map fun i => eqInrInl κ n x i (absZeroEqGtAtomInl κ n x i)).map
      fun r => numAtoms (r.K (Sum.inl ()))).sum ≤ Pred13.sz k
    rw [List.map_map]
    exact NSAnd7.mul_pow_add_pow_add_pow hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, NSAnd7.eqInr_inl_allAtoms_and hk hs h10 h9 x i _
      (NSAnd7.absZero_allAtoms_and_cardFin hk hs h10 h9 x i),
        ?_⟩
    · show Constraint.IsValid (Pred13.sz k) (Constraint.t (Sum.inr (Sum.inl i) : NSAux11.PointBounds ι s
        (NSAux11.cardFin ι n s k)) (NSAux11.filterEqGtAbsInr κ i)
        (NSAux11.eqZeroOneMul k s))
      exact (NSAnd7.constraint_isValid_iff_nonempty _ _ _ _).2 ⟨⟨_, NSAnd7.inr_struct_mem_filterEq2 i⟩, NSAnd7.zero_le_eqZero3 hk,
        by nlinarith [NSAnd7.eqZero_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := NSAnd7.eq_foldrSup_atomInl_and x i _ hf
      refine ⟨?_, ?_⟩
      · show NSAux11.absInrInl ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end ExplicitBounds2.NSFactPrimeLt
