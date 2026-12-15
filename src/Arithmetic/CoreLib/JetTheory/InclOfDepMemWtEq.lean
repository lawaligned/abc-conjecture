module
public import Arithmetic.CoreLib.JetTheory.SpanAbsExistsMonDep
import Arithmetic.CoreLib.JetTheory.WdegOneBotBotEq
import Arithmetic.CoreLib.JetTheory.PderivEqZeroOfExistsAlg

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep arg9 : ι → ℕ} {K : Type} [Field K]

variable (p K dep arg9) in
def frobIterEqGt : Alg K arg9 →ₐ[K] Alg K dep := ev K arg9 (WittPt.frobIter (fun l => dep l - arg9 l) (genPt p dep K))

variable (p K dep) in
def inclOf : MvPolynomial ι K →ₐ[K] Alg K dep := aeval fun l => (genPt p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem mem_spanAbs_add_wdeg_one {c : ℝ} {Q R : Alg K dep} (h : R ∈ spanAbsExistsMonDep p c Q) (I : Mon dep) : D p K I R ∈ spanAbsExistsMonDep p (c + wdeg p 1 I) Q :=
  AuxPoly.mem_spanAbs_add_wdeg h I

theorem spanAbs_le_spanAbs_add {c c' : ℝ} {Q R : Alg K dep} (h : R ∈ spanAbsExistsMonDep p c Q) : spanAbsExistsMonDep p c' R ≤ spanAbsExistsMonDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact AuxPoly.spanAbs_le_spanAbs3 (by linarith) Q (mem_spanAbs_add_wdeg_one h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem frobIter_dep_eq_pow [CharP K p] (h : ∀ l, arg9 l ≤ dep l) (v : VarT arg9) :
    frobIterEqGt p dep arg9 K (X v) = X (AuxPoly.fn120 h v) ^ p ^ (dep v.1.1 - arg9 v.1.1) := by
  rw [frobIterEqGt, eq_one_coeff_one, WittPt.frobIter, WittVector.iterate_frobenius_coeff, ← AuxPoly.genPt_one_coeff_one_eq (p := p) (AuxPoly.fn120 h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem inclOf_dep_eq_botBot (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    inclOf p dep K (X l) = X (AuxPoly.bot_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [inclOf, aeval_X, ← AuxPoly.genPt_one_coeff_one_eq (p := p) (AuxPoly.bot_bot h0 l)]
  rfl

theorem frobIter_dep_mem_spanAbs [CharP K p] (h : ∀ l, arg9 l ≤ dep l) {c : ℝ} {Q R : Alg K arg9} (hR : R ∈ spanAbsExistsMonDep p c Q) :
    frobIterEqGt p dep arg9 K R ∈ spanAbsExistsMonDep p c (frobIterEqGt p dep arg9 K Q) :=
  AuxPoly.mem_spanAbs (frobIter_dep_eq_pow h) hR

theorem frobIter_dep_inclOf_eq [CharP K p] (h : ∀ l, arg9 l ≤ dep l) (h0 : ∀ l, 1 ≤ arg9 l) (f : MvPolynomial ι K) :
    frobIterEqGt p dep arg9 K (inclOf p arg9 K f) = inclOf p dep K f := by
  have : (frobIterEqGt p dep arg9 K).comp (inclOf p arg9 K) = inclOf p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - arg9 l + (arg9 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, inclOf_dep_eq_botBot h0, map_pow, frobIter_dep_eq_pow h, inclOf_dep_eq_botBot fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem inclOf_dep_mem_wtEq (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    inclOf p dep K f ∈ wtEq p dep K 1 δ := by
  refine mem_wtEq_dep_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := AuxPoly.aux115 (inclOf_dep_eq_botBot h0) hb
  rw [AuxPoly.wdeg_one_botBot_eq h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem ne_zero_and_mem_wtEq_one_and [CharP K p] [Infinite K] {y : VarT dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : Alg K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ wtEq p dep K 1 γ) (hs : Q ∈ supported K {u : VarT dep | u ≠ y}) :
    ∃ (Q' : Alg K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ wtEq p _ K 1 γ' ∧ γ' ≤ γ ∧
      frobIterEqGt p dep _ K Q' ∈ spanAbsExistsMonDep p 1 Q := by
  obtain ⟨R, γ', hR, x2, hγ', x3, hRs, h6⟩ := AuxPoly.pderiv_eq_zero_of_exists_alg hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := AuxPoly.eq321 (frobIter_dep_eq_pow hle) x2
    (fun b hb w hw => by
      have h8 := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at h8
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact AuxPoly.mem_supported_abs_ne.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact AuxPoly.dvd3 (h6 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ x3⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

omit [DecidableEq ι] in
private theorem ne_zero_and_isHomogeneous_and_eq_and (h1 : ∀ l, dep l = 1) {Q : Alg K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ wtEq p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ inclOf p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := AuxPoly.eq_and_mem_support (inclOf_dep_eq_botBot (p := p) h0) (R := Q) fun b _ =>
    AuxPoly.eq155 (fun l l' hl => congrArg (fun w : VarT dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have h6 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have h8 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← AuxPoly.wdeg_one_botBot_eq (p := p) h0]
    exact mem_wtEq_dep_iff.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 h6
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, h6, fun b hb => ?_, h8 a ha, hh⟩
  exact_mod_cast (h8 b (mem_support_iff.2 hb)).trans (h8 a ha).symm

private theorem ne_zero_and_mem [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : Alg K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ wtEq p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : Alg K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ wtEq p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ frobIterEqGt p dep _ K Q' ∈ spanAbsExistsMonDep p 2 Q := by
  let y : VarT dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, x2, hle₁, h6, hs₁⟩ := ne_zero_and_mem_wtEq_dep_one hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := ne_zero_and_mem_wtEq_one_and hy hy0 hQ₁ x2 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := AuxPoly.zero_le23 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact spanAbs_le_spanAbs_add h6 hD'

theorem ne_zero_and_isHomogeneous (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Alg K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ wtEq p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ inclOf p dep K h ∈ spanAbsExistsMonDep p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, x2, rfl⟩ := ne_zero_and_isHomogeneous_and_eq_and h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (x2.trans_le hN), AuxPoly.mem_spanAbs2 (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, x2, rfl⟩ := ne_zero_and_isHomogeneous_and_eq_and h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (x2.trans_le hN)), AuxPoly.mem_spanAbs2 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have h6 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := ne_zero_and_mem h6 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h8, hS'⟩ := AuxPoly.update_dep_sub_one h0 h6 hS
    obtain ⟨h, δ, hh, hδ, x3, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h8 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right x3, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← frobIter_dep_inclOf_eq hle h8 h, h2]
    exact spanAbs_le_spanAbs_add hD (frobIter_dep_mem_spanAbs hle hb)

theorem mem_span_abs_exists {c γ δ : ℝ} {Q R : Alg K dep} (hQ : Q ∈ wtEq p dep K 1 γ) (hR : R ∈ wtEq p dep K 1 δ)
    (h : R ∈ spanAbsExistsMonDep p c Q) :
    R ∈ Submodule.span K {x | ∃ I : Mon dep, wdeg p 1 I ≤ c ∧ ∃ A ∈ wtLE p dep K 1 δ, x = D p K I Q * A} := by
  have hc := AuxPoly.comp_dep_mul_mem (δ := δ) hQ h 1
  rwa [mul_one, AuxPoly.comp_dep_eq hR] at hc

end CoreLib.JetTheory.Jet
