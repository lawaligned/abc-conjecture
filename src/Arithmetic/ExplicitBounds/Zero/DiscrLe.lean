import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.Zero.MonotoneEqGtPow

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet NumberField Module Arithmetic2.V.EffectiveForm
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open Fintype (card)

private theorem MonotoneAndAddPow.add_pow_le2 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem MonotoneAndAddPow.mul_le3 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.add_pow_le2 x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem wtLE_one_le_wtLE {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    wtLE p (fun _ : ν => n) K 1 (k : ℝ) ≤ wtLE p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem relSpan_le_relSpan {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : WittPt p κ (Alg K fun _ : ι => n)) (h : k ≤ k') :
    relSpan p K n k r ≤ relSpan p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (wtLE_one_le_wtLE h))

private theorem existsSubmodule {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : NSDominates.FieldCharImpAlgOfSize.ExistsSubmoduleLe p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    NSDominates.FieldCharImpAlgOfSize.ExistsSubmoduleLe p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, x2, x3, hH⟩ := h
  refine ⟨𝒳, h1.trans (wtLE_one_le_wtLE hk), h2, fun Q hQ => ?_, H, x2, x3,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (relSpan_le_relSpan _ hk) _) (wtLE_one_le_wtLE hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, wtLE_one_le_wtLE hk hB,
    SetLike.le_def.1 (mul_le_mul' (relSpan_le_relSpan _ hk) (wtLE_one_le_wtLE hk)) hB'⟩

private theorem discrLe {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : NSDominates.FieldCharImpAlgOfSize.DiscrLeMul den num k ρ J c z τ M) (hk : k ≤ k') (tendstoAtTop : 0 ≤ J) :
    NSDominates.FieldCharImpAlgOfSize.DiscrLeMul den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  fieldCompInl := h.fieldCompInl
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) tendstoAtTop)⟩

private theorem one_le_oneAdd (F : Type) [Field F] [NumberField F] : 1 ≤ oneAddLog4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [Arithmetic2.NSFactPrimeField.oneAddLog4]
  linarith

theorem predImp12 : PredImpZeroLt := by
  intro a G G' h6 predImpZeroLt bound fn242 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := h6.1
  have hmono := hG.1
  have x2 := (bound γ α den g hden).1
  have x3 := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, x4⟩ := predImpZeroLt n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', h8, hk'⟩ := x4 k κ A
  set logBoolDiv : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ logBoolDiv := by
    omega
  obtain ⟨ρ, hρ, x5⟩ := fn242 γ α β σ den num e u n (max k k') d A A κ E logBoolDiv Q r hσ hn hsize
    (bounded2_4 hden (by omega)) (fun l => bounded2_4 (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.mul_le3 g; omega
  have h9 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.mul_le3 g
    have h2 := hG.mul_le3 (G g)
    omega
  have h10 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.add_pow_le2 _)
    have h11 : k ≤ G (G g) := by omega
    have h14 : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul h14 h11) h9
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul h11 (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.mul_le3 (G (G g)); omega)
  have h15 : E + k' ≤ G (G (G (G (G g)))) := by
    refine h8.trans (hmono ?_)
    have := hG.mul_le3 (G (G (G g)))
    omega
  have h16 : logBoolDiv ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.mul_le3 (G (G (G g)))
    have h5 := hG.mul_le3 (G (G (G (G g))))
    have x6 := hG.mul_le3 (G (G (G (G (G g)))))
    omega
  have h17 : G logBoolDiv ≤ G' g := by
    refine (hmono h16).trans ?_
    refine le_trans ?_ (h6.2 g)
    have x7 := hG.mul_le3 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.mul_le3 (G (G (G (G (G (G g))))))
    have x8 := hG.mul_le3 (G (G (G (G (G (G (G (G g))))))))
    have h18 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [h18]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G logBoolDiv := by positivity
  have h19 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) h17) h19.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm x9
  have tendstoAtTop : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_oneAdd F).trans hP.discr)) h19.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have h20 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine x5 F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (discrLe hP (le_max_left _ _) tendstoAtTop.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp x10 s x11
    exact existsSubmodule (hk' p (ModP.Fbar p) α β σ (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) den)
      (fun l => NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (x2 _ _)
          (fun l => x3 l _ _) x11
      hτ (x9 p (lt_of_le_of_lt (le_max_left _ _) hp) x10 s)) (le_max_right _ _)

end ExplicitBounds2.NS393.Zero4
