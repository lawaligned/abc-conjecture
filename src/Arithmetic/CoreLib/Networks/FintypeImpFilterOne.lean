module

public import Arithmetic.CoreLib.Networks.ElimTrivObjInr

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAux5

variable {F F' : Flat} {I I' : Finset BitIdx} {r : FintypeImpTagNamespace (Pred30 I × Pred30 I') (Pred30 I × Pred30 I')}

abbrev FintypeImpFilterOne (F F' : Flat) (I I' : Finset BitIdx) (r : FintypeImpTagNamespace (Pred30 I × Pred30 I') (Pred30 I × Pred30 I')) : Prop :=
  FintypeImpTag5 F (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)) 1 (fun c z => (auxTheoremField F' I c.1 z).mul (auxTheoremField F' I' c.2 z))
    (fun k z => (eq37 F I k.1 z).mul (eq37 F I' k.2 z)) r

theorem tendstoEq_eq_gt_one {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {u' : C' → ∀ σ, LabelledNetwork (ℬ σ)} (h : TendstoEqGt 𝒰 u) (h' : TendstoEqGt 𝒰 u') :
    TendstoEqGt 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [LabelledNetwork.mul_field_eq_max, max_self] using (h c.1).max (h' c.2)

theorem fintypeImp_and_struct3 (hm : StructPlaneEq F F') (hF : F.Pred35) (hF' : F'.Pred35) (I I' : Finset BitIdx) :
    ∃ r, FintypeImpFilterOne F F' I I' r ∧ r.Struct55 := by
  refine fintypeImp_and_struct2 F hyperfilterDefTheoremImp one_pos _ _ (tendstoEq_eq_gt_one tendstoEq_hyperfilterDef_filter tendstoEq_hyperfilterDef_filter)
    (tendstoEq_eq_gt_one tendstoEq_hyperfilterDef_filter2 tendstoEq_hyperfilterDef_filter2) fun c k => ?_
  obtain ⟨B, hB⟩ := paired_one_auxTheorem_one hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := paired_one_auxTheorem_one hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [paired_mul_eq_paired_mul_paired]
  exact mul_le_mul hB hB' (Network.zero_le14 F 1 _) ((Network.zero_le14 F 1 _).trans hB)

theorem FintypeImpFilterOne.aux27 (hm : StructPlaneEq F F') (h : FintypeImpFilterOne F F' I I' r) : FintypeImpFilterOne F' F I I' r.aux27 := by
  have h' : FintypeImpTag5 F' (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)) 1 (fun k z => ((eq37 F I k.1 z).mul (eq37 F I' k.2 z)).aux27)
      (fun c z => ((auxTheoremField F' I c.1 z).mul (auxTheoremField F' I' c.2 z)).aux27) r.aux27 := FintypeImpTag5.aux27 hm @h
  simp only [mul_aux_eq_mul, auxTheorem_aux_eq] at h'
  exact @h'

theorem FintypeImpFilterOne.fintypeImp6 (hF : F.Pred35) (h : FintypeImpFilterOne F F' I I' r) {x : VarPath BitIdx} (hx : field45 I x)
    (hσ : 0 < field41 I x) (b : ℝ) (k : Pred30 I') : r.FintypeImpTag4 (andZeroLt I x b, k) (fn18 I VarPath.trivObj, k) := by
  rw [andZero_eq_inr hx hσ]
  exact FintypeImpTag5.fintypeImp6 F one_pos @h tendstoEq_hyperfilterDef_filter2 (Eventually.of_forall fun z => (aux500 z).2) (inr_mul_le_zero hF _) k

theorem FintypeImpFilterOne.fintypeImp7 (hF : F.Pred35) (h : FintypeImpFilterOne F F' I I' r) {x : VarPath BitIdx} (hx : field45 I' x)
    (hσ : 0 < field41 I' x) (b : ℝ) (k : Pred30 I) : r.FintypeImpTag4 (k, andZeroLt I' x b) (k, fn18 I' VarPath.trivObj) := by
  rw [andZero_eq_inr hx hσ]
  exact FintypeImpTag5.fintypeImp7 F one_pos @h tendstoEq_hyperfilterDef_filter2 (Eventually.of_forall fun z => (aux500 z).2) (inr_mul_le_zero hF _) k

theorem eq97 {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (VarPath BitIdx × VarPath BitIdx)}
  {a : ι → Tag (VarPath BitIdx × VarPath BitIdx)}

def oneEqGt (F : Flat) (I I' : Finset BitIdx) (b : κ → Tag (VarPath BitIdx × VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx × VarPath BitIdx))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (eqGt20 1 (fun k => (eqOptionExistsMemAbbrev (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (eqOptionExistsMemAbbrev (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def oneEqGtOneMul (F : Flat) (I I' : Finset BitIdx) (b : κ → Tag (VarPath BitIdx × VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx × VarPath BitIdx))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (eqGt20 1 (fun k => ((eqOptionExistsMemAbbrev I j (b k).c.1).mul (eqOptionExistsMemAbbrev I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((eqOptionExistsMemAbbrev I j (a i).c.1).mul (eqOptionExistsMemAbbrev I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, field45 I (b k).c.1 ∧ field45 I' (b k).c.2)
  (ha : ∀ i, field45 I (a i).c.1 ∧ field45 I' (a i).c.2)
include hb ha

theorem tendsto_oneEq_hyperfilterDef_map {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h₀ : FinsetBitIdxFintype F r₀) : Tendsto (oneEqGt F I I' b a m) hyperfilterDefFinsetBit
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : VarPath BitIdx × VarPath BitIdx => p.1.add p.2) ∘ b)
    (Tag.map (fun p : VarPath BitIdx × VarPath BitIdx => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem FintypeImpFilterOne.tendsto_abbrevHyperfilter_eq_gt_oneEq (h : FintypeImpFilterOne F F' I I' r) :
    Tendsto (fun z : ℕ × AbbrevHyperfilterDefUltrafilter => oneEqGtOneMul F I I' b a m z.2.2.2) hyperfilterDefTheoremImp
      (𝓝 (r.N (Tag.map (Prod.map (fn18 I) (fn18 I')) ∘ b) (Tag.map (Prod.map (fn18 I) (fn18 I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => eqGt_eq_eqGt6 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, eq_eqOption (hb k).1, eq_eqOption (hb k).2, one_mul]
    exact eqv10 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv8 (mul_eqv_mul (auxTheorem_eqv_eqOption (ha i).1 z) (auxTheorem_eqv_eqOption (ha i).2 z)) _

theorem oneEq_le_mul_oneEq (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    oneEqGt F I I' b a m j ≤ η * oneEqGtOneMul F I I' b a m j ∧ oneEqGtOneMul F I I' b a m j ≤ η * oneEqGt F I I' b a m j :=
  aux225 F hd b a m hb ha hη

theorem FintypeImpFilterOne.map_comp_map_comp_eq_map_eq {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : FintypeImpFilterOne F F' I I' r) (h₀ : FinsetBitIdxFintype F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (fn18 I) (fn18 I')) ∘ b) (Tag.map (Prod.map (fn18 I) (fn18 I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendsto_oneEq_hyperfilterDef_map m hb ha h₀).comp tendsto_abbrevHyperfilter_eq_gt2
  have hQ := FintypeImpFilterOne.tendsto_abbrevHyperfilter_eq_gt_oneEq m hb ha @h
  refine NNReal.coe_injective (eq97 hP hQ fun η hη => ?_).symm
  filter_upwards [tendsto_abbrevHyperfilter_eq_gt.eventually (oneEq_le_mul_oneEq (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem nonempty_cMFieldProperties_and_nonempty (I I' : Finset BitIdx) :
    ∀ᶠ z in (hyperfilterDefTheoremImp : Filter (ℕ × AbbrevHyperfilterDefUltrafilter)), Nonempty (CMFieldProperties I z.2.2.2) ∧ Nonempty (CMFieldProperties I' z.2.2.2) :=
  ((le124 I).mono fun _ => CMFieldProperties.nonempty6).and ((le124 I').mono fun _ => CMFieldProperties.nonempty6)

theorem ImpImp5.nonempty_mulFintype {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (S : ImpImp5 F F' r₀) (hd : Disjoint I I') :
    Nonempty (MulFintypeImp r₀ I I') := by
  obtain ⟨carrierEqAbsExistsMem, hA, hsA⟩ := fintypeImp_and_struct4 S.mirror S.fn14 S.pred2 I
  obtain ⟨x2, hB, hsB⟩ := fintypeImp_and_struct4 S.mirror S.fn14 S.pred2 I'
  obtain ⟨r, h, hs⟩ := fintypeImp_and_struct3 S.mirror S.fn14 S.pred2 I I'
  have h' : FintypeImpFilterOne F' F I I' r.aux27 := FintypeImpFilterOne.aux27 S.mirror @h
  exact ⟨{
    A := S.eqPredEq @hA hsA
    B := S.eqPredEq @hB hsB
    r := r
    struct := hs
    mul := FintypeImpTag5.mul F one_pos @hA @hB @h tendstoEq_hyperfilterDef_filter tendstoEq_hyperfilterDef_filter2 tendstoEq_hyperfilterDef_filter tendstoEq_hyperfilterDef_filter2
      (nonempty_cMFieldProperties_and_nonempty I I')
    agree := fun _ _ m hb ha => FintypeImpFilterOne.map_comp_map_comp_eq_map_eq m hb ha @h S.finsetBit hd
    field169 := fun _ b u hx hσ => FintypeImpMatrix.FintypeImpTag4.fintypeImp30 (FintypeImpFilterOne.fintypeImp6 S.pred2 @h' hx hσ (-b) u)
    field170 := fun _ b u hx hσ => FintypeImpMatrix.FintypeImpTag4.fintypeImp30 (FintypeImpFilterOne.fintypeImp7 S.pred2 @h' hx hσ (-b) u)
    fintypeImp6 := fun _ b τ hx hσ => FintypeImpFilterOne.fintypeImp6 S.fn14 @h hx hσ b τ
    fintypeImp7 := fun _ b τ hx hσ => FintypeImpFilterOne.fintypeImp7 S.fn14 @h hx hσ b τ }⟩

end CoreLib.Networks.NSAux5
