import Arithmetic.ExplicitBounds.Zero.HeightResidueShort

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet NumberField Module Arithmetic2.V.EffectiveForm MvPolynomialPolynomialMvPolynomial
open Fintype (card)

private lemma add_pow_le3 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma bounded2_4 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma natDegree6 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : NatDegreeLeAndBounded2Coeff g q) (hg : g ≤ g') : NatDegreeLeAndBounded2Coeff g' q :=
  ⟨h.1.trans hg, fun k => bounded2_4 (h.2 k) hg⟩

private lemma boundedAnd {γ ι ζ φ : Type} {𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ} {g g' : ℕ} (h :
    NSAddCardAdd.Bounded2AndNatDegree g 𝒜)
    (hg : g ≤ g') : NSAddCardAdd.Bounded2AndNatDegree g' 𝒜 :=
  ⟨bounded2_4 h.1 hg, natDegree6 h.2.1 hg, fun f i => natDegree6 (h.2.2.1 f i) hg,
    fun f => natDegree6 (h.2.2.2 f) hg⟩

private lemma field165 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := add_pow_le3 hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have oneLe2 : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have h6 : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have h8 : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have h9 : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have h10 : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have h11 : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono h11).trans (up _)

theorem mvPolynomial7 : MvPolynomialImpPred := by
  intro lift a G G' h6 hsum hbase hdesc x2 γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g Q δ C r _ hn
    hna actOnTheoremStruct himp x3 hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  obtain ⟨E, k', h8, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := h8.trans (h6.1.1 (by omega))
  obtain ⟨τ, x4, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (boundedAnd hsize (by omega)) (bounded2_4 x4 (by
      have := h6.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.FieldImpMemAeval I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, field8]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, MemAevalEq I c → ExistsFinImpAlgFbar ℬ p n k' e
      c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM actOnTheoremStruct hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (NSCommRingFin.FinOptionFin 𝒜.W.natDegree g ζ) +
      card φ ≤ g₂ := by
    simp only [NSCommRingFin.FinOptionFin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, x5⟩ := x2 γ σ (Option ν) (NSCommRingFin.FinOptionFin 𝒜.W.natDegree g ζ) φ ℬ I n
      k' e d g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (boundedAnd hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE actOnTheoremStruct hτ hℬ x5⟩
  have h9 : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  have hG : G g₂ ≤ G' g := (field165 h6.1 g).trans (h6.2 g)
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) h9.le

end ExplicitBounds2.NS393.Zero4
