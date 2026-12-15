module

public import Arithmetic.CoreLib.ModP.DistUnitEqDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLineZeroEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

theorem le_pow_add_one2 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem pDigit_zMod_pow_eq_pow (n : ℕ) : pDigit p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [pDigit, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem mapRange_add_eq_mapRange_add_mapRange (a b : VecPow p j) : mapRangePDigitZero (a + b) = mapRangePDigitZero a + mapRangePDigitZero b :=
  Finsupp.ext fun i => pDigit_zero_add_eq (a i) (b i)
theorem mapRange_smul_eq_pDigit_zero_smul_mapRange (s : ZMod p) (a : VecPow p j) : mapRangePDigitZero ((s.val : ZMod (p ^ (j + 1))) • a) = s • mapRangePDigitZero a :=
  Finsupp.ext fun i => (pDigit_zero_mul_eq _ (a i)).trans (by rw [pDigit_zMod_pow_eq_pow, ZMod.natCast_zmod_val]; rfl)
theorem mapRange_basisVec_vecPow_eq_single_one (i : ℕ) : mapRangePDigitZero (basisVec i : VecPow p j) = Finsupp.single i 1 := by
  rw [mapRangePDigitZero, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), pDigit_zMod_pow_eq_pow, Nat.cast_one]
theorem absEq_absEq (g : fn85 p j) : LinearIndependent (ZMod p) ![mapRangePDigitZero (absEqGt g 0), mapRangePDigitZero (absEqGt g 1)] := by
  obtain ⟨b, -, hb, -⟩ := eq_and_within (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, mapRange_basisVec_vecPow_eq_single_one]

def zeroEqGt : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem ne_zeroEq (s : OnePoint (ZMod p)) : s ≠ zeroEqGt s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem linearIndependent_zMod_absInfty_zeroEq {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![absInftyEq3 p d d' s, absInftyEq3 p d d' (zeroEqGt s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [absInftyEq3, zeroEqGt] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem absInfty_ne_zero4 {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    absInftyEq3 p d d' s ≠ 0 := (linearIndependent_zMod_absInfty_zeroEq h s).ne_zero 0

structure LineZeroEq (g g' : fn85 p j) (s : OnePoint (ZMod p)) : Prop where
  line : linFormEvensAbbrev (absEqGt g' 0) = absInftyEq (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) s
  linFormAbsEqOneEqAbsInfty : linFormEvensAbbrev (absEqGt g' 1) = absInftyEqGtAbs (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) s
  mapRangeAbsEqZero : mapRangePDigitZero (absEqGt g' 0) = absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) s
  mapRangeAbsEqOne : mapRangePDigitZero (absEqGt g' 1) = absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) (zeroEqGt s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' ({0, 1} : Finset ℕ))
private theorem one_zero_eq_and_one_eq_and {a b : VecPow p j} (h : LinearIndependent (ZMod p) ![mapRangePDigitZero a, mapRangePDigitZero b]) :
    ∃ g : fn85 p j, absEqGt g 0 = a ∧ absEqGt g 1 = b := by
  obtain ⟨g, hg⟩ := eq339 ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem lineZero (g : fn85 p j) (s : OnePoint (ZMod p)) : ∃ g', LineZeroEq g g' s := by
  have h := absEq_absEq g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := one_zero_eq_and_one_eq_and (a := absEqGt g 1) (b := absEqGt g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg linFormEvensAbbrev e₀, congrArg linFormEvensAbbrev e₁, congrArg mapRangePDigitZero e₀, by simp [e₁, absInftyEq3, zeroEqGt], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have inclOf : mapRangePDigitZero (absEqGt g 0 + (s.val : ZMod (p ^ (j + 1))) • absEqGt g 1) = mapRangePDigitZero (absEqGt g 0) + s • mapRangePDigitZero (absEqGt g 1) := by
      rw [mapRange_add_eq_mapRange_add_mapRange, mapRange_smul_eq_pDigit_zero_smul_mapRange]
    obtain ⟨g', e₀, e₁⟩ := one_zero_eq_and_one_eq_and (inclOf ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg linFormEvensAbbrev e₁, (congrArg mapRangePDigitZero e₀).trans inclOf, congrArg mapRangePDigitZero e₁, ?_⟩
    · rw [e₀, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem absEq_one_eq (i : ℕ) : linFormEvensAbbrev (absEqGt (1 : fn85 p j) i) = coordOf (p ^ (j + 1)) (evens i) := linForm_single_one_eq evens i
theorem isUniform_paired_linForm_absEq_zero_linForm (g : fn85 p j) : IsUniform (paired (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))) :=
  (isUniform_eq_gt_linForm_absEq g Fin.valEmbedding).comp (cardDiv (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem isUniform_linForm_absEq3 (g : fn85 p j) (i : ℕ) : IsUniform (linFormEvensAbbrev (absEqGt g i)) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm_absEq g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem IsUniform.eqGt34 {Γ : Type} [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : EqGt E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem permute_eq5 {E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E₁ E₂)) :
    ∃ σ : Ren, permute σ E₁ = linFormEvensAbbrev (absEqGt (1 : fn85 p j) 0) ∧ permute σ E₂ = linFormEvensAbbrev (absEqGt (1 : fn85 p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (isUniform_paired_linForm_absEq_zero_linForm 1).1 (IsUniform.eqGt34 hE (isUniform_paired_linForm_absEq_zero_linForm 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem existsFinset_permute {Δ : Type} {Z : Omega → Δ} (eqGt5 : Loc Z) : ∃ σ : Ren, ExistsFinsetCoordIdxDependsOnSet p j (permute σ Z) := by
  obtain ⟨I, hI⟩ := eqGt5
  let Γ := (n : I) → Fin (Alphabet.size (n : CoordIdx))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := le_pow_add_one2 p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : IsUniform (coordOf N 0) :=
    (isUniform_eq_gt_iff.1 (isUniform_eq_gt_coordOf2 (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : IsUniform (Prod.fst ∘ e ∘ coordOf N 0) :=
    (isUniform_paired_iff_isUniform.1 (show IsUniform (paired _ (Prod.snd ∘ e ∘ coordOf N 0)) from u.comp (cardDiv e))).1
  obtain ⟨σ, hσ⟩ := conj' (isUniform_coordsOn I).1 u'.1 (IsUniform.eqGt34 (isUniform_coordsOn I) u')
  refine ⟨σ, {coordIdx N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : coordOf N 0 ω = coordOf N 0 ω' := by rw [coordOf, coordOf, h _ (by simp)]
    have : permute σ (coordsOn I) ω = permute σ (coordsOn I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [coordIdx] at this
    omega
theorem permute_eq_linForm_absEq {E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E₁ E₂)) {Δ : Type} {Z : Omega → Δ}
    (eqGt5 : Indep (paired E₁ E₂) Z) : ∃ σ : Ren, permute σ E₁ = linFormEvensAbbrev (absEqGt (1 : fn85 p j) 0) ∧
      permute σ E₂ = linFormEvensAbbrev (absEqGt (1 : fn85 p j) 1) ∧ ExistsFinsetCoordIdxDependsOnSet p j (permute σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := existsFinset_permute (p := p) (j := j) eqGt5.2.1
  have u := isUniform_paired_linForm_absEq_zero_linForm (1 : fn85 p j)
  have dep : DependsOn (paired (linFormEvensAbbrev (absEqGt (1 : fn85 p j) 0)) (linFormEvensAbbrev (absEqGt (1 : fn85 p j) 1)))
      (({coordIdx (p ^ (j + 1)) (evens 0), coordIdx (p ^ (j + 1)) (evens 1)} : Finset CoordIdx) : Set CoordIdx) := fun ω ω' h => by
    simp only [absEq_one_eq, paired, coordOf]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indep11 dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.paired eqGt5.2.1) (u.1.paired ind.2.1) fun c => by
    have law : prOf (fun ω => permute τ Z ω = c.2) = prOf fun ω => Z ω = c.2 := prOf_permute_eq_prOf τ (eqGt5.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [eqGt5.2.2, ind.2.2, law, IsUniform.eqGt34 hE u]
  have eZ : permute σ Z = permute τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem nrm_smul_eq_nrm2 (σ : Ren) (x : W.M.F) : nrm (σ • x) = nrm x := by rw [nrm, nrm, ← dist_smul σ x, smul_zero_eq_zero3]
theorem smul_eq_permute {q y : OmegaImpZMod W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : Omega → ZMod (p ^ (j + 1))}
    (hE : IsUniform (paired E₁ E₂)) (σ : Ren) (s) : σ • fn225 q y E₁ E₂ s = fn225 q y (permute σ E₁) (permute σ E₂) s := by
  obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 (isUniform20 hE s).1
  rw [fn225, smulEqSmul, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem coordIdx_evens_pred3 {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) (g : fn85 p j) : (coordIdxPowAdd evens g 0).Pred49 W (x (linFormEvensAbbrev (absEqGt g 1))) := by
  have u := (isUniform_paired_iff_isUniform.1 (isUniform_paired_linForm_absEq_zero_linForm (1 : fn85 p j))).2.1
  have e : x (linFormEvensAbbrev (absEqGt g 1)) = fn258 _ evens g • x (linFormEvensAbbrev (absEqGt 1 1)) := by
    rw [hx _ _ u, permute_linForm_eq_linForm_one evens (le_pow_add_one2 p j)]
    rfl
  rw [e, Struct4.Pred49, coordIdxPowAdd, inv_smul_smul]
  refine ((hx.dependsOnRV u).supportedIn5 (I := {coordIdx (p ^ (j + 1)) (evens 1)}) fun ω ω' h => ?_).offPart
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (evens.injective (congrArg Prod.snd e)))
  rw [absEq_one_eq, coordOf, coordOf, h _ (by simp)]
theorem ExistsSupportedInAndCoordIdxPow.offPart {y : W.M.F} (hy : ExistsSupportedInAndCoordIdxPow p j y) (i : ℕ) : (coordIdxPowAdd evens (1 : fn85 p j) i).Pred49 W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [Struct4.Pred49, coordIdxPowAdd, map_one, inv_one, one_smul]
  exact hI.offPart (by simp [off])

end CoreLib.ModP.NSLineZeroEq
