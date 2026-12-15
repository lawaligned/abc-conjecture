import Arithmetic.Assembly.FactPrimeFintype

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (Fpbar Eq6 fn216 one11)
open CoreLib.JetTheory.Jet (Mon VarT Alg weightEqGt restrictSupportAbsWeightEqLeDef fn100 indWt)

section CMFieldProperties
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem le_atomMap_eval (f : Constraint ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (atomMapEq w ws T θ).eval f := by
  intro v fn94
  unfold atomMapEq Term.foldrSupDef
  induction ws with
  | nil =>
    rw [List.mem_singleton] at fn94
    subst fn94
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, Term.eval]
    rcases List.mem_cons.1 fn94 with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem atomMap_allAtoms (q : Constraint ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (atomMapEq w ws T θ).AllAtoms q := by
  unfold atomMapEq Term.foldrSupDef
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, Term.AllAtoms]
    exact ⟨h u, ih⟩
end CMFieldProperties

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem aux_mapEnd_le_aux2 [Fact p.Prime] {N : FinSystem.{0} (Fpbar p)} {κ : Type} (G : Eq6 N κ)
    (f : N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.aux36 s).mapEnd f ≤ G.aux36 s' := by
  classical
  refine G.mapEnd_le4 fun t ht => ?_
  have h6 : G.prOf s'ᶜ * f * G.π t = 0 := by
    simp only [Eq6.prOf, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra h8
      exact hu (h u t ht h8)
    · simp
  have hsplit : f * G.π t = G.prOf s' * (f * G.π t) := by
    have h1 : G.prOf s' + G.prOf s'ᶜ = 1 := by
      rw [← G.prOf_union_eq_prOf disjoint_compl_right, Set.union_compl_self, G.prOf_univ_eq_one]
    calc f * G.π t = (G.prOf s' + G.prOf s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.prOf s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.prOf s'ᶜ), h6, add_zero]
  change (Sub.mapEnd (G.prOf {t}) ⊤).mapEnd f ≤ Sub.mapEnd (G.prOf s') ⊤
  rw [← Sub.mapEnd_mul_eq_mapEnd, G.prOf_eq, hsplit, Sub.mapEnd_mul_eq_mapEnd]
  exact Sub.mapEnd_le_mapEnd _ le_top

private theorem aux_mapEnd_le_aux [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : FactPrimeFintype2) (Z : FinSystemZeroFpbarVarTDep p dep) (ω : ι → ℝ) (φ : Alg (Fpbar p) dep)
    {s s' : Set (VarT dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      sumOneMul p ω u = sumOneMul p ω t + weightEqGt p ω a → u ∈ s') :
    (Z.G.aux36 s).mapEnd (Z.ϱ φ) ≤ Z.G.aux36 s' := by
  refine aux_mapEnd_le_aux2 Z.G _ fun u t ht h8 => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra h9
    simp only [not_exists, not_and, ne_eq, not_not] at h9
    apply h8
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : Fpbar p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, h9 a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem sumOne_indWt_eq_sum_mem_dep_divPow [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : VarT dep → ℕ) :
    sumOneMul p (indWt T) t = ∑ β ∈ fn216 dep T, divPowOne p t β := by
  simp only [sumOneMul, indWt, fn216, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem zero_le_divPow (t : VarT dep → ℕ) (β : VarT dep) : 0 ≤ divPowOne p t β := by
  unfold divPowOne
  positivity

private theorem zero_le_sumOne_one [Fintype ι] (t : VarT dep → ℕ) :
    0 ≤ sumOneMul p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact zero_le_divPow t β
end Cells

theorem structImp6 : StructImpImpFactPrime6 := by
  intro scale shift len field35 imp2 word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := fn110 (Fintype.card (VarT dep)) n a e σ
  obtain ⟨hΔ, x2, heN, x3, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (VarT dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.field32
  have hσ1 : 1 ≤ σ := by nlinarith
  have h9 : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have h10 : 0 < P.N := by linarith
  have h11 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) h10)
      h11 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have h14 := field35 p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (atomMapEq w ws T (x + x' + e))
    (atomMap_allAtoms _ w ws T _ fun _ => hT)
  have h15 := imp2 p ι dep n a e σ S z T' x' hT'
  set x4 := (atomMapEq w ws T (x + x' + e)).eval S.Z.eqEq22
  have h16 : ∀ v ∈ w :: ws, S.Z.eqEq22 (.t v T (x + x' + e)) ≤ x4 :=
    le_atomMap_eval S.Z.eqEq22 w ws T _
  have h17 : S.Z.L.lift (S.X.Alg P) ≤ x4 := le_sup_right.trans (h16 w List.mem_cons_self)
  set sz : Set (VarT dep → ℕ) :=
    {t | ∑ β ∈ fn216 dep T', (divPowOne p t β - P.Δ + 6) ≤ x' * P.N} with h18
  have h6 : (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ 0) ≤ x4 := by
    rw [map_zero, Sub.mapEnd_zero_eq_bot]
    exact bot_le
  have h19 : ∀ f g, (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ f) ≤ x4 →
      (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ g) ≤ x4 → (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ (f + g)) ≤ x4 :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.mapEnd_add_le_mapEnd _ _ _).trans (sup_le hf hg)
  have hsub : fn216 dep T ⊆ fn216 dep T' := fun β hβ => by
    simp only [fn216, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((fn216 dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have h20 : ∀ v ∈ w :: ws, ∀ φ ∈ restrictSupportAbsWeightEqLeDef p dep (Fpbar p) (indWt T) (x * P.N),
      (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ (S.E v * φ)) ≤ x4 := by
    intro v fn94 φ hφ
    rw [map_mul, Sub.mapEnd_mul_eq_mapEnd]
    refine (Sub.mapEnd_le_mapEnd _ (aux_mapEnd_le_aux shift S.Z.toFinSystemZeroFpbarVarTDep (indWt T) φ
      (s' := {t | ∑ β ∈ fn216 dep T, (divPowOne p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (h16 v fn94))
    intro c hc u t ht hut
    have hc' : weightEqGt p (indWt T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [sumOne_indWt_eq_sum_mem_dep_divPow, sumOne_indWt_eq_sum_mem_dep_divPow] at hut
    have hmono :
        ∑ β ∈ fn216 dep T, divPowOne p t β ≤ ∑ β ∈ fn216 dep T', divPowOne p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => zero_le_divPow t β
    rw [h18] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((fn216 dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((fn216 dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have h22 : ∀ χ ∈ fn100 p dep (Fpbar p) 1 ((1 + e) * P.N),
      (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ χ) ≤ x4 := by
    intro χ hχ
    refine (aux_mapEnd_le_aux shift S.Z.toFinSystemZeroFpbarVarTDep 1 χ ?_).trans
      (h14.2.2.1.trans h17)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ weightEqGt p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := zero_le_sumOne_one (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have h24 : S.Z.eqEq22 (.t z T' x') ≤ x4 := by
    refine sup_le ?_ h17
    obtain ⟨y, hy, χ, hχ, h25⟩ := Submodule.mem_sup.1 hE
    rw [← h25]
    refine h19 y χ ?_ (h22 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ f) ≤ x4) hy
      (fun v f hf => ?_) h6 h19
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.aux36 sz).mapEnd (S.Z.ϱ f) ≤ x4) hf
      (fun fn94 g hg => ?_) h6 h19
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact h20 v fn94 φ hφ
  set x5 := fn158 S.X.toStruct20 P (.t z T' x')
  set J := (atomMapEq w ws T (x + x' + e)).eval (fn158 S.X.toStruct20 P)
  have h26 : x5 ≤ S.X.M P := sup_le inf_le_left h14.2.1
  have h27 : S.X.fn272 P ≤ x5 := h14.1.trans le_sup_right
  have hlen := ((len p (VarT dep) (one11 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toStruct20 P S.Z.G
    (divPowOne p) S.Z.L x5 J h26).1 h27 (h14.1.trans hW.1.1) hW.1.2).1
  have hrel : ModularVal.rel (S.Z.L.lift x5) (S.Z.L.lift J) ≤
      ModularVal.rel (S.Z.L.lift x5) (S.Z.eqEq22 (.t z T' x')) :=
    sub_le_sub_left (ModularVal.strict.monotone (inf_le_inf_left _ (h24.trans hW.2.1))) _
  have h28 : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc ModularVal.rel x5 J ≤ ModularVal.rel (S.Z.L.lift x5) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [h15.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) h28.le

end Arithmetic2.Assembly
