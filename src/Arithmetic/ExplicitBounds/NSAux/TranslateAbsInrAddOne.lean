import Arithmetic.ExplicitBounds.NSAux.AbsAtomDepMap
import Arithmetic.ExplicitBounds.NSAux.FintypeImp
import Arithmetic.CoreLib.JetTheory.OneVariableImp

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open scoped NNReal BigOperators
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def zero6 (l : L) (h : 0 < dep l) : VarT dep := ⟨(l, 0), h⟩

omit [Fact p.Prime] in
private theorem genPt_coeff_zero_eq (l : L) (h : 0 < dep l) :
    (genPt p dep K l).coeff 0 = X (zero6 l h) := by
  simp [genPt, WittVector.coeff_mk, h, zero6]

theorem translate_dep_intPt_zero (y : L → ℤ) (l : L) (h : 0 < dep l) :
    translate dep K (intPt p K y) (X (zero6 l h)) = (y l : Alg K dep) + X (zero6 l h) := by
  rw [_root_.CoreLib.JetTheory.Jet.translate, WittPt.map_intPt_eq_intPt, eq_one_coeff_one]
  change ((intPt p (Alg K dep) y + genPt p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, intPt_coeff_zero_eq, genPt_coeff_zero_eq l h]

private theorem sub_eval_alg_dep {ι : Type} (hω : ∀ l, 0 ≤ ω l)
    (ψ : MvPolynomial ι ℤ →+* Alg K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : Alg K dep) ∈ wtGE p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : Alg K dep) ∈ wtGE p dep K ω 1 := by
  have mul {Q : Alg K dep} (R : Alg K dep) (hQ : Q ∈ wtGE p dep K ω 1) : Q * R ∈ wtGE p dep K ω 1 := by
    simpa using mul_mem_wtGE_dep hQ (mem_wtGE_dep_iff.2 fun a _ => zero_le36 hω a : R ∈ wtGE p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : Alg K dep) =
        (ψ F - ((eval g F : ℤ) : Alg K dep)) * ψ (X l) +
          (ψ (X l) - (g l : Alg K dep)) * ((eval g F : ℤ) : Alg K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))

theorem zero_pow_alg_dep {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1)
    (j : ℕ) : ((X (zero6 l h) ^ p ^ m) ^ j : Alg K dep) ∈ wtEq p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * varWt p (zero6 l h)) = ω l := by
    change ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact pow_mem_wtEq_dep_mul (e ▸ NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := K) (ω := ω) (zero6 l h) (p ^ m)) j

theorem mul_pow_mul_mem [Finite L] (hω : ∀ l, 0 ≤ ω l)
    {y : WittPt p L K} {Q : Alg K dep} (h : translate dep K y Q ∈ wtGE p dep K ω 1) {a : ℕ} {θ : ℝ}
    (hθ : θ < a) (R R' : Alg K dep) : R * Q ^ a * R' ∈ vanishAt dep K y ω θ := by
  classical
  have := Fintype.ofFinite L
  rw [mul_comm R, mul_assoc]
  refine mul_mem_vanishAt_dep hω ?_ _
  rw [vanishAt, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact NSEq30.mem_wtGT_dep (pow_mem_wtGE_dep h a) (by rwa [mul_one])

variable {ι κ φ : Type} {m s : ℕ}

theorem translate_absInr_add_one {T : Finset (Struct16 ι κ φ s)}
    (hT : ∀ l, Sum.inl l ∈ T) (y : Struct16 ι κ φ s → ℤ) (F : MvPolynomial ι ℤ) :
    translate (absInrInl ι κ φ (m + 1) s) _ (intPt p _ y) (renameInlOneEq p (m + 1)
             (inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)) ∈
        wtGE p _ _ (indWt T) 1 := by
  refine sub_eval_alg_dep (NSEq30.zero_le_indWt T)
    ((((translate (absInrInl ι κ φ (m + 1) s) _ (intPt p _ y)).comp ((renameInlOneEq p (m + 1)).comp
      (inclOf p (fun _ : ι => m + 1) (ModP.Fbar p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0 : 0 < absInrInl ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : renameInlOneEq (κ := κ) (φ := φ) (s := s) p (m + 1)
      ((genPt p (fun _ : ι => m + 1) (ModP.Fbar p) l).coeff 0) = X (zero6 _ h0) := by
    rw [genPt_coeff_zero_eq l (Nat.succ_pos m)]
    exact rename_X _ _
  have h6 : ((y (.inl l) : ℤ) : Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)) ^ p ^ m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)) p m) _
  change translate (absInrInl ι κ φ (m + 1) s) _ (intPt p _ y) (renameInlOneEq p (m + 1)
    (inclOf p (fun _ : ι => m + 1) (ModP.Fbar p)
      (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, inclOf, aeval_X, map_pow, map_pow, e2, translate_dep_intPt_zero, Nat.add_sub_cancel,
    add_pow_char_pow, h6, add_sub_cancel_left]
  have := NSEq30.mem_wtGE_dep2
    (zero_pow_alg_dep (p := p) (K := ModP.Fbar p) (ω := indWt T) h0 rfl 1)
  simpa [indWt, hT l] using this

theorem fintypeDecidable48 : FintypeDecidableImpFintypeCardLe2 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A x2 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have h6 : ∀ v l, absEqZero (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ absInrInl ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold absInrInl; split <;> omega))
  have h8 := (fintypeImp22 ι κ φ (m + 1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y : Struct16 ι κ φ s → ℤ => translate_absInr_add_one (p := p) (m := m)
    (T := filterEqGtAbsInr (ι := ι) (φ := φ) κ i) (fun l => by simp [filterEqGtAbsInr]) y (u i f)
  generalize renameInlOneEq (κ := κ) (φ := φ) (s := s) p (m + 1)
    (inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at h8 iU ⊢
  have h0 : 0 < absInrInl ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h9 := fun y => translate_dep_intPt_zero (p := p) (K := ModP.Fbar p) y _ h0
  have h10 := fun ω j => zero_pow_alg_dep (p := p) (K := ModP.Fbar p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at h10
  generalize (X (zero6 _ h0) : Alg (ModP.Fbar p) (absInrInl ι κ φ (m + 1) s)) = π at h9 h10
  have h11 : π ∈ wtLE p _ _ 1 k := by
    have := NSEq30.mem_wtLE_dep5 (h10 1 1)
    rw [pow_one] at this
    exact aux401 (by simpa using hk) this
  refine mem_absAtom_dep_iff.1 ?_
  rw [absAtom_dep_eq_absAtom, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h14 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h15 : π ^ j * (U - π) ^ (E - j) * A ∈ TruncJets p (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p) N :=
    NSEq30.mem_wtLT_dep (mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep h11 j) (pow_mem_wtLE_dep (sub_mem h8 h11) _)) hA) (by
      rw [Nat.cast_sub h14]
      linarith)
  by_cases hj' : (gg + eqZeroOneMul k s) * N < j
  · refine Submodule.mem_sup_right (mem_absAtom_dep_iff.2 ⟨h15, hmono p _ _ _ _ _ _
      (fun l _ => h6 (.inl ()) l) subset_rfl ?_⟩)
    have e : intPt p (ModP.Fbar p)
        (absEqZero (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, vanishAt_dep_zero_wittPt, mul_assoc]
    refine NSEq30.mul_mem_wtGT_dep2 (NSEq30.zero_le_indWt _)
      (NSEq30.mem_wtGT_dep (NSEq30.mem_wtGE_dep2 (h10 _ j)) ?_) _
    simpa [indWt] using hj'
  · have idx (y : Struct16 ι κ φ s → ℤ)
        (e : y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π ^ j * (U - π) ^ (E - j) * A ∈ vanishAt (absInrInl ι κ φ (m + 1) s) (ModP.Fbar p)
          (intPt p (ModP.Fbar p) y) (indWt (filterEqGtAbsInr κ i)) (2 * eqZeroOneMul k s * N) := by
      have h1 : π ∈ wtGE p _ _ (indWt (filterEqGtAbsInr κ i)) 1 := by
        simpa [indWt, filterEqGtAbsInr] using NSEq30.mem_wtGE_dep2 (h10 (indWt (filterEqGtAbsInr κ i)) 1)
      refine mul_pow_mul_mem (NSEq30.zero_le_indWt _) ?_ ?_ _ _
      · rw [map_sub, h9, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub h14]
        linarith
    have fn167 (g) : π ^ j * (U - π) ^ (E - j) * A ∈ absAtomDepMap p (absInrInl ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (filterEqGtAbsInr κ i) (2 * eqZeroOneMul k s))) :=
      mem_absAtom_dep_iff.2 ⟨h15, hmono p _ _ _ _ _ _ (fun l _ => h6 (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [absEqZero]))⟩
    refine Submodule.mem_sup_left (mem_absAtom_dep_foldrSup (fn167 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact fn167 g

end ExplicitBounds2.NSAux11
