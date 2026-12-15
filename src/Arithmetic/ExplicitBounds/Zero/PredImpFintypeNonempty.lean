import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSDominates.AbsNoneEq

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial MvPolynomialPolynomialMvPolynomial Arithmetic2.V.EffectiveForm
open CoreLib.ModP (Fbar)

variable {p : ℕ} [Fact p.Prime]

private lemma specialize_pow_mul_eq_elim_eq_gt {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    NSDominates.FieldCharImpAlgOfSize.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * NSDominates.FieldCharImpAlgOfSize.specialize c f := by
  simp [NSDominates.FieldCharImpAlgOfSize.specialize]

private lemma specialize_monomial_totalDegree_le_degree {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (NSDominates.FieldCharImpAlgOfSize.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', NSDominates.FieldCharImpAlgOfSize.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_pow_mul_eq_elim_eq_gt, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma specialize_totalDegree_le_totalDegree {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (NSDominates.FieldCharImpAlgOfSize.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, NSDominates.FieldCharImpAlgOfSize.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (specialize_monomial_totalDegree_le_degree c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma mul_add_le6 {a : ℕ} {G G' : ℕ → ℕ} (hG : Pred28 a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have h8 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = addPowAdd a b := rfl
    _ ≤ G b := hG.1.2 b
  have fn99 : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := h8 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := h8 g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le fn99 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem fbar_genPt_sub_genPt {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ) ℤ}
    {num : NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : NSDominates.FieldCharImpAlgOfSize.CommRingOptionImp 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (Fbar p)}
    {c : γ → WittVector p (Fbar p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → Alg (Fbar p) fun _ : σ => n} {R : Fin m → φ → Alg (Fbar p) fun _ : ζ => n}
    {h : MvPolynomial σ (Fbar p)} (he : h.totalDegree ≤ e)
    (h6 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Fbar p) S] (x : WittPt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → WittPt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (Fbar p) S) (c g)
      (field3 c' x 𝒜.D).coeff 0 ≠ 0 → field8 c' x Θ 𝒜.W = 0 →
      (∀ f i, field3 c' x 𝒜.D * Z f i = field8 c' x Θ (𝒜.z f i)) →
      (∀ f, field3 c' x 𝒜.D * β f = field8 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = fn80 (β f) (R i f) (Z f)) ∧
        ev (Fbar p) _ (fun l => x (.inl l)) (inclOf p (fun _ : σ => n) _ h) =
          ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) * q i)
    (f3 : NSEq.FintypeImpInjective p (Fbar p) n)
    {R' : Fin m → φ → NSEq.AlgEqGt (Fbar p) n (Option ζ)} {A' : Fin m →
        NSEq.AlgEqGt (Fbar p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (Fbar p) S] (x : WittPt p (Option ζ) S) (y : WittPt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (Fbar p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (Fbar p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (Fbar p) S] (x : WittPt p (Option σ) S) (y : WittPt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (Fbar p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (Fbar p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (Fbar p) S]
    (x : WittPt p (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ) S)
    (h0 : (NSEq.eval₂HomMapAlgebraMap p _ (x ∘ Sum.inl) (NSDominates.FieldCharImpAlgOfSize.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, NSEq.eval₂HomMapAlgebraMap p _ (x ∘ Sum.inl) (NSDominates.FieldCharImpAlgOfSize.specialize c' den) * x (.inr
        l) =
      NSEq.eval₂HomMapAlgebraMap p _ (x ∘ Sum.inl) (NSDominates.FieldCharImpAlgOfSize.specialize c' (num l))) :
    (∀ i, ev (Fbar p) _ x (NSDominates.FieldCharImpAlgOfSize.genPtInlInr p _ n (R' i) -
      NSDominates.FieldCharImpAlgOfSize.genPtEqGtCoeffZero p _ n (.inl (.inr (.inr 0))) * NSDominates.FieldCharImpAlgOfSize.falseAddGenPt p _ n (R'
          i)) = 0) ∧
    ev (Fbar p) _ x (NSEq.eval₂HomMapAlgebraMapEqGt p _ n (β := NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ)
        (NSDominates.FieldCharImpAlgOfSize.specialize c' den) *
        inclOf p _ _ (rename
                (fun s => Sum.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn42 s))
                    (NSDominates.FieldCharImpAlgOfSize.sumMem e h)) -
      ∑ i, NSEq.eqGt10 p _ n Sum.inl (NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGtGenPtSpecialize p _ n c' cof (A' i)) *
          NSDominates.FieldCharImpAlgOfSize.genPtInlInr p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (Fbar p) S).injective p
  simp only [NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMap_specialize_eq_field] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (Fbar p) S) (c' g)
    with x2
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (Fbar p) S) (c g) with hcc
  have hden : IsUnit (field3 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨x3, x4⟩ := hN.exists_left_inv
  have h8 : x3 * x (.inl (.inl none)) = 1 := x4
  set t : σ ⊕ ν → WittVector p S := fun l => x3 * x (.inl (.inl (some l))) with x5
  have h9 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h8
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -field3 cc t (𝒜.W.coeff 0) with h10
  have hΘ : field8 cc t Θ 𝒜.W = 0 := by
    rw [field8, 𝒜.monic.eq_X_add_C hW]
    simp [h10]
  obtain ⟨hunit, fn99, x6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h9 ht hΘ
  obtain ⟨-, -, hD, hB, h11, -, -⟩ := hunit.1 hden
  obtain ⟨hz, h14⟩ := (x6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz h14 fn99 h11
  obtain ⟨x7, h15⟩ := hD.exists_left_inv
  obtain ⟨q, hq, h16⟩ := h6 S t Θ (fun f => x7 * field8 cc t Θ (𝒜.β f))
    (fun f j => x7 * field8 cc t Θ (𝒜.z f j))
        (NSDominates.FieldCharImpAlgOfSize.coeff_zero_ne_zero3 hD) hΘ
    (fun f j => NSDominates.FieldCharImpAlgOfSize.mul_eq4 h15 _)
        (fun f => NSDominates.FieldCharImpAlgOfSize.mul_eq4 h15 _)
  have hQ : ∀ i f, q i = NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x7 * field8 cc t Θ (𝒜.β f)) *
      ev (Fbar p) _ (fun j => x7 * field8 cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, fn80, NSDominates.FieldCharImpAlgOfSize.iterateFrobenius_eq_coeff_zero]
  have h17 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f b)) * (x7 * field8 cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination x7 * hz f b j - x (.inr (some (f, b, j))) * h15
  have h18 : ∀ i f b, ev (Fbar p) _ x (NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 b f) (R' i
      f)) =
      NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f b))) ^ (n * k) *
        ev (Fbar p) _ (fun j => x7 * field8 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(f3 _ (NSDominates.FieldCharImpAlgOfSize.injective_absNone_eq b f)).2.2.1 S x]
    exact hR' i f S (x ∘ NSDominates.FieldCharImpAlgOfSize.absNoneEq3 b f) _ (NSDominates.FieldCharImpAlgOfSize.coeff_zero_ne_zero3 (h11 f
        b)) (fun j => h17 f b j)
  have hd : NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S x7 * NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, h15, map_one]
  have indicMulIndic : ∀ i f b, ev (Fbar p) _ x (NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 b f) (R' i
      f)) *
      NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) =
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f b))) ^ (n * k) *
          NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [h18, hQ i f, map_mul]
    linear_combination -(NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f
        b))) ^ (n * k) *
      NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) *
      ev (Fbar p) _ (fun j => x7 * field8 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (Fbar p) _ x (NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 b f) (R' i f))) *
        ∏ f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) =
      NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (NSDominates.FieldCharImpAlgOfSize.sumInrInl (n * k) (x ∘ Sum.inl) (field3
          cc t 𝒜.D)
          (fun f => field8 cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [NSDominates.FieldCharImpAlgOfSize.sumInrInl, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f')))
          * indicMulIndic i f b
  have x8 : ∏ f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S)).ne_zero
  have h19 := congrArg (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S) h14
  have h20 := congrArg (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S) fn99
  simp only [map_mul, map_add, map_pow, map_prod] at h19 h20
  have h22 : ∀ i (j : Fin 4) b, ev (Fbar p) _ x (NSDominates.FieldCharImpAlgOfSize.sumGenPtInl p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (Fbar p) _ x (NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 b f) (R' i f)) :=
            fun i j b => by
    simp only [NSDominates.FieldCharImpAlgOfSize.sumGenPtInl, map_sum, map_mul, NSDominates.FieldCharImpAlgOfSize.genPt_eq_iterateFrobenius hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, NSDominates.FieldCharImpAlgOfSize.genPtInlInr, NSDominates.FieldCharImpAlgOfSize.falseAddGenPt, map_mul, map_add,
      map_mul, h22, h22,
      NSDominates.FieldCharImpAlgOfSize.genPt_eq_iterateFrobenius hn, NSDominates.FieldCharImpAlgOfSize.genPt_eq_iterateFrobenius hn, NSDominates.FieldCharImpAlgOfSize.genPt_eq_iterateFrobenius hn]
    refine (mul_left_inj' x8).1 ?_
    rw [zero_mul]
    linear_combination NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 0)))) * NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inr
          none)) * hL i 2 true +
      q i * h19
  ·
    have h24 : ev (Fbar p) _ x (NSEq.eval₂HomMapAlgebraMapEqGt p _ n (β := NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ
        φ) (NSDominates.FieldCharImpAlgOfSize.specialize c' den)) =
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) den) := by
      rw [NSEq.eval₂HomMapAlgebraMapEqGt, map_pow, NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMap_eq_gt_genPt hn Sum.inl,
          NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMap_specialize_eq_field]
      rfl
    have h25 := NSDominates.FieldCharImpAlgOfSize.eq_gt_inclOf_eq_gt (K := Fbar p) hn (fun l => t (.inl l)) h
    have e3 : ev (Fbar p)
        (fun _ : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ => n) x
        (inclOf p _ _ (rename
            (fun s => Sum.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn42 s))
                (NSDominates.FieldCharImpAlgOfSize.sumMem e h))) =
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (Fbar p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [NSDominates.FieldCharImpAlgOfSize.eq_gt_inclOf_eq_gt hn, aeval_rename,
        NSDominates.FieldCharImpAlgOfSize.aeval_sumMem_eq_pow_mul_aeval he _
            (fun l => NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (t (.inl l))) (fun l => by
        change NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inl (some (.inl l))))) =
          NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inl none))) * NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← h25, h16]
      rfl
    have hAv : ∀ i, ev (Fbar p) _ x (NSEq.eqGt10 p _ n Sum.inl (NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGtGenPtSpecialize
        p _ n c' cof (A' i))) =
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) *
          (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (Fbar p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(f3 _ Sum.inl_injective).2.2.1, NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGtGenPtSpecialize, map_mul, map_pow,
        NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMap_eq_gt_genPt hn
            (fun a => a), (f3 _ NSDominates.FieldCharImpAlgOfSize.injective_eq2).2.2.1,
        NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMap_specialize_eq_field,
        hA' i S ((x ∘ Sum.inl) ∘ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn42)
            (fun l => t (.inl l)) (NSDominates.FieldCharImpAlgOfSize.coeff_zero_ne_zero3 hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, h24, e3, map_sum]
    simp only [map_mul, hAv, NSDominates.FieldCharImpAlgOfSize.genPtInlInr, NSDominates.FieldCharImpAlgOfSize.genPt_eq_iterateFrobenius hn, h22]
    refine (mul_left_inj' x8).1 ?_
    rw [zero_mul]
    have hs : (∑ i, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) *
          (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (Fbar p) _
              (fun l => t (.inl l)) (A i)) *
                  (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (Fbar p) _ x (NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 true f) (R' i f))))
                *
          ∏ f, NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field8 cc t Θ (𝒜.β f)) =
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) * NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p
            n S (x (.inl (.inl none))) ^ (n * k) *
          NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1)))) * NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S
              (NSDominates.FieldCharImpAlgOfSize.sumInrInl (n * k) (x ∘ Sum.inl)
            (field3 cc t 𝒜.D) (fun f => field8 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (Fbar p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (field3 cS (x ∘ Sum.inl) cof) *
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inl none))) ^ (n * k) * ev (Fbar p) _
            (fun l => t (.inl l)) (A i) *
        NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusSubOne p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (Fbar p) _ (fun l => t (.inl l)) (A i) * q i) * h20 - hs

theorem HeightResidueShort.predImp_fintypeNonempty : PredImpStructure FintypeNonemptyMvPolynomial := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h8 _
    p _ c' c hc x2 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, x3, h6⟩ := x2
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (mul_add_le6 hG (by omega) (by omega)).trans hk''
  have f3 : NSEq.FintypeImpInjective p (Fbar p) n := NSEqGtTeichmuller.fintypeImp29 p (Fbar p) n
  have f4 : NSEq.FintypeZeroLtImpMem p (Fbar p) n := NSEqGtTeichmuller.clear p (Fbar p) n
  choose R' hR' using fun i f => f4 (ζ := ζ) k (R i f) hn ((x3 i).2 f)
  choose A' hA' using fun i => f4 (ζ := σ) k (A i) hn (x3 i).1
  have key := fbar_genPt_sub_genPt hn hW hP hc he h6 f3
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have h9 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h10 : ∀ i f b, NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      wtLE p (fun _ => n) (Fbar p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (f3 _ (NSDominates.FieldCharImpAlgOfSize.injective_absNone_eq b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact NSAevalSubZero.mem_wtLE_dep5 (hR' i f).1)
  have h11 : ∀ i j b, NSDominates.FieldCharImpAlgOfSize.sumGenPtInl p (Fbar p) n (ι := σ ⊕ ν) j b (R' i) ∈
      wtLE p (fun _ => n) (Fbar p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_wtLE_dep_add (NSDominates.FieldCharImpAlgOfSize.genPt_mem_wtLE_eq_gt_one hn _) (h10 i f b)
  have h14 : ∀ i f, NSEq.eqGt10 p _ n (NSDominates.FieldCharImpAlgOfSize.absNoneEq3 (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      wtLE p (fun _ => n) (Fbar p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (f3 _ (NSDominates.FieldCharImpAlgOfSize.injective_absNone_eq true f)).1 τ _ _
        (NSDominates.FieldCharImpAlgOfSize.mem_wtLE (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => NSDominates.FieldCharImpAlgOfSize.genPtInlInr p _ n (R' i), fun i =>
          NSDominates.FieldCharImpAlgOfSize.falseAddGenPt p _ n (R' i),
    fun i => NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGtGenPtSpecialize p _ n c' cof (A' i), NSDominates.FieldCharImpAlgOfSize.sumMem e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    NSDominates.FieldCharImpAlgOfSize.sumMem_ne_zero3 he h0, NSDominates.FieldCharImpAlgOfSize.sumMem_isHomogeneous he,
    NSDominates.FieldCharImpAlgOfSize.field173 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (mul_mem_wtLE_dep_add (NSDominates.FieldCharImpAlgOfSize.genPt_mem_wtLE_eq hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      mul_mem_wtLE_dep_add (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (NSDominates.FieldCharImpAlgOfSize.genPt_mem_wtLE_eq hn τ _) (hτ f).2.1)
          (h14 i f))) (le_of_eq ?_)
    ring
  · exact NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (mul_mem_wtLE_dep_add (NSDominates.FieldCharImpAlgOfSize.genPt_mem_wtLE_eq_gt_one hn _) (h11 i 2
      true)) (by linarith)
  · exact add_mem (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (h11 i 3 false) (by linarith))
      (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (mul_mem_wtLE_dep_add (NSDominates.FieldCharImpAlgOfSize.genPt_mem_wtLE_eq_gt_one hn _) (h11 i 2
          true)) (by linarith))
  · refine NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (mul_mem_wtLE_dep_add (NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMap_genPt_eq_gt_coeff hn _)
      ((f3 _ NSDominates.FieldCharImpAlgOfSize.injective_eq2).1 1 _ _ (by
        rw [Pi.one_comp]; exact NSAevalSubZero.mem_wtLE_dep5 (hA' i).1))) ?_
    have : ((NSDominates.FieldCharImpAlgOfSize.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (specialize_totalDegree_le_totalDegree c' cof).trans h8.1
    linarith
  · exact NSDominates.FieldCharImpAlgOfSize.field173 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds2.NS393.Zero4
