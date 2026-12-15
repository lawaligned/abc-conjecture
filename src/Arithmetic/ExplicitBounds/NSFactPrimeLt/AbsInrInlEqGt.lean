import Arithmetic.ExplicitBounds.NSFactPrimeLt.AbsInlEqGtAbs
import Arithmetic.ExplicitBounds.NSFactPrimeLt.InrStructMemFilterEq
import Arithmetic.Assembly.Transfer
import Arithmetic.ExplicitBounds.NSAux.AbsInrLe
import Arithmetic.ExplicitBounds.NSAux.FintypeDecidable

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple NSAux11
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Assembly
open CoreLib.JetTheory (Term)
open CoreLib.ModP (Fbar)

theorem map_eq_gt_mul {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ)
    (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem sum_mem_range_add_le_add_pow {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section Sec49
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem fbar_dep_intPt_fbar {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : Alg (Fbar p) dep} (hx : 0 ≤ x)
    (h6 : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l])
    (hF : F ∈ vanishAt dep (Fbar p) (intPt p (Fbar p) y) (indWt T) x) :
    ev (Fbar p) dep (intPt p (Fbar p) y') F = 0 := by
  have h := dep_eq_zero.1 (fintypeDecidable36 p dep y y' T T x h6 subset_rfl hF) 0
      (by simpa [wdeg] using hx)
  rwa [zero_eq8, Module.End.one_apply] at h

theorem atom_le_one_div {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : Term (Constraint ι V) → Term (Constraint ι V) → ℝ}
    (field133 : NonnegZeroLe p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ}
    (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (h6 : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  field133.upper z w [] T T' a c hT sub fun _ _ h =>
    fbar_dep_intPt_fbar (mul_nonneg (by linarith) hN) h6 (h w List.mem_cons_self)
end Sec49

def absInrInlEqGt {ι : Type} {s B : ℕ} (e : ℝ) : PointBounds ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem mul_le_absInr_inr {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ absInrInlEqGt e (.inr (.inl i) : PointBounds ι s B) ∧
        absInrInlEqGt e (.inr (.inl i) : PointBounds ι s B) ≤
        (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [Pred13] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : PointBounds ι s (NSAux11.cardFin ι n s k) → Struct16 ι κ φ s → ℤ}
  {len : Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k))) →
      Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k))) → ℝ}

theorem len_atom_inr_inl (span : FactPrimeLtImp) (hL : LePosZero ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Pred13.sz k < p) (hN : 0 < N) (hy : ModEqZMODPow p n y'
        (absEqZero (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (field133 : NonnegZeroLe p (absInrInl ι κ φ n s) N e (Pred13.sz k) y' len) (i : Fin s) {a : ℝ}
    (ha : a + 5 * e ≤ eqZeroOneMul k s) :
    len (.atom (.t (.inr (.inl i)) (filterEqGtAbsInr κ i) a)) (foldrSupAtomInrEqGt κ n i) ≤
        1 / (Pred13.sz k : ℕ) := by
  have hθ := hL.pos
  have x2 := NSAnd7.eqZero_le_one (s := s) hk
  have dep : ∀ l, absInrInl ι κ φ n s l ≤ n := fun l => by unfold absInrInl; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (foldrSupAtomInrEqGt κ n i :
      Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k)))) =
      atomMapEq (.inr (.inr (i, fun _ => 0))) ws (filterEqGtAbsInr κ i) (2 * eqZeroOneMul k s) ∧ ∀ g,
          .inr (.inr (i, castLESucc_le_succSection g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (cardFin ι n s k + 1))).toList.map fun g =>
        .inr (.inr (i, castLESucc_le_succSection g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold foldrSupAtomInrEqGt atomMapEq
    rw [List.map_map]
    rfl
  rw [hws]
  refine field133.upper _ _ ws _ _ a _ ⟨_, NSAnd7.inr_struct_mem_filterEq2 i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * eqZeroOneMul k s ≤ 2 * eqZeroOneMul k s - a - 2 * e := by nlinarith
  generalize 2 * eqZeroOneMul k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((divEqZeroDef k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / eqZeroOneMul k s ≤ divEqZeroDef k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ divEqZeroDef k s * eqZeroOneMul k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = divEqZeroDef k s * ((1 + 3 * e) * eqZeroOneMul k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have h8 : ∀ l, (absInlEqGtAbs (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [absInlEqGtAbs, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [absInlEqGtAbs]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [absInlEqGtAbs]
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      Pred13.fn167 (Fintype.card ι) n (divEqZeroDef k s)) →
      q ∈ vanishAt (absInrInl ι κ φ n s) (Fbar p) (intPt p (Fbar p) fun l =>
          eval ω (absInlEqGtAbs (Fintype.equivFin ι) ρ u i l))
        (indWt (filterEqGtAbsInr κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (cardFin ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (NSAux11.cardFin ι n s k + 1) := castLESucc_le_succSection g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h9 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have h10 : ∀ l, eval ω (absInlEqGtAbs (Fintype.equivFin ι) ρ u i l) =
        absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [absEq_eq_inr_eq, h9]
      exact eval_eq_gt_symm (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine fintypeDecidable36 p (absInrInl ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (filterEqGtAbsInr κ i)
        (filterEqGtAbsInr κ i) (x * N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (absInlEqGtAbs (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p : ℤ) ^ absInrInl ι κ φ n s l]
    rw [h10]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (divEqZeroDef k s) p (lt_trans hL.fn167 hp) (Fbar p)
      (Struct16 ι κ φ s)
      (absInrInl ι κ φ n s)
    (absInlEqGtAbs (Fintype.equivFin ι) ρ u i) k (filterEqGtAbsInr κ i) ((1 + 3 * e) * N) (x * N) 0 q dep h8
        (mul_pos hx0 hN) hM
    (mem_wtLE_dep_iff.2 fun a ha => (mem_wtLT_dep_iff.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine fbar_dep_intPt_fbar le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (absInlEqGtAbs (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ absInrInl ι κ φ n s l]
  rw [eval_eq_gt_symm]
  exact ((modEq_absEq_eq_inr (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))

theorem len_atom_inr_inl_filterEq_absInr_inr (span : FactPrimeLtImp) (hL : LePosZero ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Pred13.sz k < p) (hN : 0 < N) (hy : ModEqZMODPow p n y'
        (absEqZero (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (field32 : (2 * s + 8) * e ≤ eqZeroOneMul k s) (oneDefFintype :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / eqZeroOneMul k s) ≤ Pred13.sz k)
    (field133 : NonnegZeroLe p (absInrInl ι κ φ n s) N e (Pred13.sz k) y' len) {x : ImpFinImpFinMul ι φ s k}
    {dp : PointBounds ι s (NSAux11.cardFin ι n s k) → Struct16 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (h8 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (f3 : FinEqTrueImpZero x dq)
    (hR : MemRulesMap (eqStructEq ι κ φ n s k x) (absInrInlEqGt e) len dp (2 * e) (1 / (Pred13.sz k : ℕ)))
    (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (filterEqGtAbsInr κ i)
        (absInrInlEqGt e (.inr (.inl i) : PointBounds ι s (NSAux11.cardFin ι n s k)))))
        (eqInrAbsZeroInl κ n x i) < 1 := by
  have hθ := hL.pos
  have h9 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h10 : (0 : ℝ) < Pred13.sz k := by
    exact_mod_cast (show 0 < Pred13.sz k by have := Pred13.le24 k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (Pred13.sz k : ℕ) := ⟨_, rfl⟩
  have zeroLt6 : 0 < η := hη ▸ one_div_pos.2 h10
  let S : Fin s → Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (filterEqGtAbsInr κ i)
        (absInrInlEqGt e (.inr (.inl i) : PointBounds ι s (NSAux11.cardFin ι n s k))))
  have top : ∀ i : Fin s, absInrInlEqGt e (.inr (.inl i) :
      PointBounds ι s (NSAux11.cardFin ι n s k)) + 5 * e ≤
      eqZeroOneMul k s :=
      fun i => by
    linarith [(mul_le_absInr_inr (ι := ι) (B := NSAux11.cardFin ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (eqInrAbsZeroInl κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (eqInrAbsZeroInl κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (field133.nonneg _ _) zeroLt6.le
    · exact le_rfl
  have h11 : ∀ i : Fin s, len (S i) (atomInlFilterEq κ n) ≤ η := fun i => hη ▸
    atom_le_one_div field133 hN.le ⟨_, NSAnd7.inr_struct_mem_filterEq⟩ (filterEq_finset_struct_subset i) (by linarith [top i])
      fun l hl => modEq_zMOD_pow_absInr hn hy (absEq_eq_inl_eq z ρ u i l hl)
  have h14 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine atom_le_one_div field133 hN.le ⟨_, NSAnd7.inr_struct_mem_filterEq2 j⟩ (filterEq_finset_struct_subset_filterEq h.le) ?_
      fun l hl => modEq_zMOD_pow_absInr hn hy (absEq_eq_inr_inl z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have h15 : ∀ i : Fin s, len (S i) (foldrSupAtomInrEqGt κ n i) ≤ η := fun i => hη ▸
    len_atom_inr_inl span hL hk hn hρ hu hp hN hy he field133 i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (absZeroEqGtAtomInl κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact h11 i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [absZeroEqGtAtomInl, dif_pos hjs, Finset.sum_range_succ]
      refine (field133.inf_le _ _ _).trans ?_
      have h₁ := field133.triangle (S i) (S ⟨j, hjs⟩) (eqInrAbsZeroInl κ n x ⟨j, hjs⟩)
      have h₂ := h14 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (eqInrAbsZeroInl κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have h16 : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i,
      r j + (32 * k ^ 4 + 1 + 1 / eqZeroOneMul k s) * η := by
    intro i
    rw [hrj i]
    have h17 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (absZeroEqGtAtomInl κ n x i ⊓ foldrSupAtomInrEqGt κ n i ⊓ atomInlFilterEq κ n) ≤
        ∑ j ∈ Finset.range i,
        r j + 3 * η := by
      linarith [field133.inf_le (S i) (absZeroEqGtAtomInl κ n x i ⊓ foldrSupAtomInrEqGt κ n i) (atomInlFilterEq κ n),
          field133.inf_le (S i) (absZeroEqGtAtomInl κ n x i) (foldrSupAtomInrEqGt κ n i),
        h11 i, h15 i, hpre i i le_rfl]
    have h18 := field133.nonneg (S i) (eqInrAbsZeroInl κ n x i)
    have hsum : ((eqInrInl κ n x i (absZeroEqGtAtomInl κ n x i)).pl.map fun f =>
        dp (eqInrInl κ n x i (absZeroEqGtAtomInl κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * def5 k s (i + 1) (x.2.2.1 i f) := by
      simp only [eqInrInl, List.map_map, Function.comp_def, h8]
      exact univ_finset_filter_map _ _
    have h19 := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (map_eq_gt_mul _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((f3.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (h8 i f₀).symm)
            (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact atom_le_one_div field133 hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (inr_inl_struct_mem i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at h19
    change (_ - eqZeroMulAdd k s (i + 1) (oneDivVariable x i) - 2 * e) * len (S i)
        (eqInrAbsZeroInl κ n x i) ≤ _ at h19
    have h20 := f3.2.1 i
    have h22 := f3.2.2 i
    have hc1 : eqZeroOneDivMul k s 1 * oneDivMul2 k = 20 * (k : ℝ) ^ 2 * eqZeroOneMul k s := by
      unfold eqZeroOneMul; field_simp
    have hc : 20 * eqZeroOneMul k s ≤ eqZeroOneDivMul k s (i + 1) * oneDivMul2 k :=
      calc 20 * eqZeroOneMul k s ≤ 20 * (k : ℝ) ^ 2 * eqZeroOneMul k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (eqZero_one_le_eqZero hk (by omega)) (zero_le_oneDiv k)
    have h24 : eqZeroOneDivMul k s (i + 1) * (k : ℝ) ^ 2 / 3 =
        eqZeroOneDivMul k s (i + 1) * oneDivMul2 k / 2 * (8 * k ^ 4) := by
      unfold oneDivMul2; field_simp; ring
    rw [h24] at h22
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * def5 k s (i + 1) (x.2.2.1 i f) = S₀
      at h19 h20 h22
    generalize len (S i) (eqInrAbsZeroInl κ n x i) = X at h19 h18
    generalize ∑ j ∈ Finset.range i, r j = Struct50 at h19 h17
    generalize eqZeroOneDivMul k s (i + 1) * oneDivMul2 k = c at hc h20 h22
    have h₁ : c / 2 * X ≤ (S₀ - eqZeroMulAdd k s (i + 1) (oneDivVariable x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) h18
    have h₂ : S₀ * (Struct50 + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (Struct50 + 3 * η + η) :=
      mul_le_mul_of_nonneg_right h22 (by linarith)
    have h₃ : η ≤ c / 2 * (1 / eqZeroOneMul k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left zeroLt6.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (Struct50 + 3 * η + η) + 1 / eqZeroOneMul k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / eqZeroOneMul k s) * η := by positivity
  have geodPt := sum_mem_range_add_le_add_pow hr0 (by positivity) hB.le (fun j hj => h16 ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / eqZeroOneMul k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one h10]
    exact oneDefFintype
  have := hrj i
  change len (S i) (eqInrAbsZeroInl κ n x i) < 1
  linarith

end ExplicitBounds2.NSFactPrimeLt
