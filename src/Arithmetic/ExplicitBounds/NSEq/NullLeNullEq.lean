import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.Core.FintypeCardLe

noncomputable section

namespace ExplicitBounds2.NSEq

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def ImpMvPolynomialImp (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, Arithmetic2.logPlus (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, Arithmetic2.SmallPoly k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, Arithmetic2.SmallPoly k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        Arithmetic2.logPlus (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (Arithmetic2.logPlus (eval z (u j f)) / J)) →
    M ≠ 0 → Arithmetic2.logPlus M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ Arithmetic2.null p (ModP.Fbar p) n k
          (fun i => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ i)) τ γ
          (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z) F = 0

theorem null_le_null_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : WittPt p κ (Alg K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Alg K fun _ : ι => n) (j : ℕ) :
    Arithmetic2.null p K n k r τ γ U j ≤
      Arithmetic2.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, wtLE p (fun _ : ν => n) K 1 k ≤ wtLE p (fun _ : ν => n) K 1 k' :=
    fun h => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      wtLE p (fun _ : ι => n) K τ x ≤ wtLE p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_wtLE_dep_iff.2 fun a ha => ?_
    have e : wdeg p (fun l => τ l / c) a = wdeg p τ a / c := by
      simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_wtLE_dep_iff.1 h a ha) hc.le
  have base : Arithmetic2.relSpan p K n k r ≤ Arithmetic2.relSpan p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem impMv {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : Arithmetic2.IntCriterion ι κ φ n s (4 * k ^ 2) J₀ Q) :
    ImpMvPolynomialImp ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M tendstoAtTop hz hρ hu hM h6
  have hc : (0 : ℝ) < 4 * k := by positivity
  have h8 : 0 ≤ J := (Nat.cast_nonneg J₀).trans tendstoAtTop
  have h9 : k ≤ 4 * k ^ 2 := by nlinarith
  have h10 : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have x2 {F : MvPolynomial ι ℤ} (hF : Arithmetic2.SmallPoly k Q J F) : Arithmetic2.SmallPoly (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans h9, fun a => (hF.2 a).trans h10⟩
  obtain ⟨p, hp, h11, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (tendstoAtTop.trans h10)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨x2 (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨x2 (h₁ f).1, (h₁ f).2.1.trans h9, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (Arithmetic2.logPlus (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (Arithmetic2.logPlus (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (h6.trans (mul_le_mul (Nat.cast_le.2 h9) h10 h8 (Nat.cast_nonneg _)))
  exact ⟨p, hp, h11, h9.trans_lt hkp,
    fun F hF' => hF F (null_le_null_eq p _ n h9 hc _ τ γ _ s hF')⟩

end ExplicitBounds2.NSEq
