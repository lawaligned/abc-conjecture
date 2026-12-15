module

public import Arithmetic.CoreLib.Networks.PairedEqEqEqOptionLe
public import Arithmetic.CoreLib.Networks.OneSmulSubsetUnionLeft

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.Networks.NSEq4

variable {I I' J : Finset BitIdx} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BitIdx) (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (eqGt20 1 (fun k => (eqOptionExistsMemAbbrev I j (b k).c).up (-(b k).h)) (fun i => (eqOptionExistsMemAbbrev I j (a i).c).up (a i).h) m).ex F 1

theorem hyperfilterDef_filter_le_atTop : (hyperfilterDefFinsetBit : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem mul_eq_mul9 {A B : Type} (e : LabelledNetwork A) (f : LabelledNetwork B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [LabelledNetwork.mul, LabelledNetwork.up]
  congr 1
  ring

private theorem le34 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendsto_eq_gt_eqGt_one_unit_eq (I' : Finset BitIdx) {b : κ → Tag (VarPath BitIdx)} {a : ι → Tag (VarPath BitIdx)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) hyperfilterDefFinsetBit (𝓝 v)) :
    Tendsto (fun j => (eqGt20 1 (fun k : κ × Unit => ((eqOptionExistsMemAbbrev I j (b k.1).c).mul (eqOptionExistsMemAbbrev I' j .trivObj)).up (-(b k.1).h))
      (fun i : ι × Unit => ((eqOptionExistsMemAbbrev I j (a i.1).c).mul (eqOptionExistsMemAbbrev I' j .trivObj)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) hyperfilterDefFinsetBit (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (eqOptionExistsMemAbbrev I j (b k).c).field23 + ∑ i, (eqOptionExistsMemAbbrev I j (a i).c).field23
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendsto_eq_gt_eqOption_field_atTop_zero I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendsto_eq_gt_eqOption_field_atTop_zero I (a i).c)
  have h6 := h.mul ((((hR.mono_left hyperfilterDef_filter_le_atTop).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at h6
  have key : ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono hyperfilterDef_filter_le_atTop
  have both : ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), _ := key.mono fun j hj => by
    have := CMFieldProperties.nonempty6 (max_le_iff.1 hj).1
    have := CMFieldProperties.nonempty6 (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (eqOptionExistsMemAbbrev I j (b k).c).field23 := sum_nonneg fun _ _ => LabelledNetwork.zero_le_field2 _
    have ha : 0 ≤ ∑ i, (eqOptionExistsMemAbbrev I j (a i).c).field23 := sum_nonneg fun _ _ => LabelledNetwork.zero_le_field2 _
    have hp : (LabelledNetwork.eqEq8 (CMFieldProperties I' j)).field23 ≤ R j := (eqEq_field_eq_zero _).trans_le (add_nonneg hb ha)
    have H := aux203 F (s := 1) (R := R j) one_pos (fun k => (eqOptionExistsMemAbbrev I j (b k).c).up (-(b k).h))
      (fun i => (eqOptionExistsMemAbbrev I j (a i).c).up (a i).h) m (fun _ : Unit => LabelledNetwork.eqEq8 (CMFieldProperties I' j))
      (fun _ : Unit => LabelledNetwork.eqEq8 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (eqOptionExistsMemAbbrev I j (b k).c).field23) (fun _ _ => LabelledNetwork.zero_le_field2 _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (eqOptionExistsMemAbbrev I j (a i).c).field23) (fun _ _ => LabelledNetwork.zero_le_field2 _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [eqGt_unit_eq_gt, paired_eqEq_eq_one F zero_le_one, mul_one] at H
    exact H
  simp only [mul_eq_mul9]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h6 (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact Network.Eq16.le257 F (eqGt38 (fun _ => (LabelledNetwork.Eq16.aux37 _).mul eqOption_trivObj_eqvEq.2)
      (fun _ => (LabelledNetwork.Eq16.aux37 _).mul eqOption_trivObj_eqvEq.2) _) one_pos
  · exact Network.Eq16.le257 F (eqGt38 (fun _ => (LabelledNetwork.Eq16.aux37 _).mul eqOption_trivObj_eqvEq.1)
      (fun _ => (LabelledNetwork.Eq16.aux37 _).mul eqOption_trivObj_eqvEq.1) _) one_pos

private theorem eq242 (hd : Disjoint I I') {b : κ → Tag (VarPath BitIdx)} {a : ι → Tag (VarPath BitIdx)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, field45 I (b k).c) (ha : ∀ i, field45 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) hyperfilterDefFinsetBit (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) hyperfilterDefFinsetBit (𝓝 v')) : v' = v := by
  have hQ := tendsto_eq_gt_eqGt_one_unit_eq I' h
  have cover := fun η (hη : 1 < η) => (aux225 F hd (fun k : κ × Unit => ⟨((b k.1).c, .trivObj), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .trivObj), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, field_trivObj2 I'⟩) (fun i => ⟨ha i.1, field_trivObj2 I'⟩) hη).filter_mono hyperfilterDef_filter_le_atTop
  simp only [(add_trivObj_eq _).1] at cover
  exact le_antisymm
    (le34 fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (le34 fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def trivObjTheoremFinset (I : Finset BitIdx) (x : VarPath BitIdx) : VarPath BitIdx := if field45 I x then x else .trivObj

theorem field_trivObj (I : Finset BitIdx) (x : VarPath BitIdx) : field45 I (trivObjTheoremFinset I x) := by
  unfold trivObjTheoremFinset
  split_ifs with h
  exacts [h, field_trivObj2 I]

theorem trivObj_eq {x : VarPath BitIdx} (h : field45 I x) : trivObjTheoremFinset I x = x := by classical exact ite_eq_left h

structure LimFintypeImp (F : Flat) (I : Finset BitIdx) (r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (trivObjTheoremFinset I) ∘ b) (Tag.map (trivObjTheoremFinset I) ∘ a) m) hyperfilterDefFinsetBit (𝓝 (r.N b a m))

theorem limFintype_and_struct (F : Flat) (I : Finset BitIdx) : ∃ r, LimFintypeImp F I r ∧ r.Struct55 := by
  have hs : TendstoEqGt (hyperfilterDefFinsetBit : Filter ℕ) fun c j => eqOptionExistsMemAbbrev I j (trivObjTheoremFinset I c) := fun c =>
    (tendsto_eq_gt_eqOption_field_atTop_zero I _).mono_left hyperfilterDef_filter_le_atTop
  obtain ⟨r, hr, hr'⟩ := fintypeImp_and_struct2 F hyperfilterDefFinsetBit one_pos _ _ hs hs fun c k =>
    (paired_eqOption_le F (field_trivObj I c) (field_trivObj I k) one_pos).imp fun _ h => h.filter_mono hyperfilterDef_filter_le_atTop
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem map_trivObj_comp_eq {a : ι → Tag (VarPath BitIdx)} (ha : ∀ i, field45 I (a i).c) : Tag.map (trivObjTheoremFinset I) ∘ a = a :=
  funext fun i => Tag.ext (trivObj_eq (ha i)) rfl

theorem LimFintypeImp.tendsto6 {r} (h : LimFintypeImp F I r) {b : κ → Tag (VarPath BitIdx)} {a : ι → Tag (VarPath BitIdx)}
    (hb : ∀ k, field45 I (b k).c) (ha : ∀ i, field45 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hyperfilterDefFinsetBit (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [map_trivObj_comp_eq hb, map_trivObj_comp_eq ha] at this

theorem LimFintypeImp.tendsto_hyperfilterDef {r} (h : LimFintypeImp F J r) (tendstoAtTop : I ⊆ J) {b : κ → Tag (VarPath BitIdx)}
    {a : ι → Tag (VarPath BitIdx)} (hb : ∀ k, field45 I (b k).c) (ha : ∀ i, field45 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hyperfilterDefFinsetBit (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := limFintype_and_struct F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset tendstoAtTop⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto6 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono tendstoAtTop) (fun i => (ha i.1).mono tendstoAtTop) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.aux2 b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', eq242 hd hb ha (hr'.tendsto6 hb ha m) H]
  exact hr'.tendsto6 hb ha m

private theorem trivObj_eq_of_exists_field (x : VarPath BitIdx) : ∃ I x', field45 I x' ∧ ∀ J, I ⊆ J → trivObjTheoremFinset J x = x' := by
  by_cases h : ∃ I, field45 I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J tendstoAtTop => trivObj_eq (h.mono tendstoAtTop)⟩
  · classical
    exact ⟨∅, .trivObj, field_trivObj2 _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem eq343 {r : Finset BitIdx → FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : ∀ J, LimFintypeImp F J (r J))
    (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose x2 mul8 hb hb' using fun k => trivObj_eq_of_exists_field (b k).c
  choose Ia xa ha ha' using fun i => trivObj_eq_of_exists_field (a i).c
  let I := univ.biUnion x2 ∪ univ.biUnion Ia
  have field80 : ∀ k, x2 k ⊆ I := fun k => (subset_biUnion_of_mem x2 (mem_univ k)).trans subset_union_left
  have field77 : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (VarPath BitIdx) := fun k => ⟨mul8 k, (b k).h⟩
  let a' : ι → Tag (VarPath BitIdx) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, field45 I (b' k).c := fun k => (hb k).mono (field80 k)
  have pa : ∀ i, field45 I (a' i).c := fun i => (ha i).mono (field77 i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J tendstoAtTop => NNReal.coe_injective ?_⟩
  have mulSubEq : Tag.map (trivObjTheoremFinset J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((field80 k).trans tendstoAtTop)) rfl
  have fieldMulEqProdFinPow : Tag.map (trivObjTheoremFinset J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((field77 i).trans tendstoAtTop)) rfl
  have h₁ := (h J).lim b a m
  rw [mulSubEq, fieldMulEqProdFinPow] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto6 (fun k => (pb k).mono tendstoAtTop) (fun i => (pa i).mono tendstoAtTop) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_hyperfilterDef tendstoAtTop pb pa m) ((h I).tendsto6 pb pa m))

theorem finsetBit_and_struct (F : Flat) : ∃ r, FinsetBitIdxFintype F r ∧ r.Struct55 := by
  choose r hr hs using limFintype_and_struct F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset BitIdx))
  obtain ⟨r', hr'⟩ := FintypeImpMatrix.aux232 (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, fn94⟩ := eq343 hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (fn94.filter_mono h𝒰).mono fun J tendstoAtTop => (congrArg NNReal.toReal tendstoAtTop).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, fn94⟩ := eq343 hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((fn94.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact fn94.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_hyperfilterDef h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem finsetBit_aux {F F' : Flat} (hm : StructPlaneEq F F') {r} (h : FinsetBitIdxFintype F r) : FinsetBitIdxFintype F' r.aux27 := by
  intro I ι κ _ _ b a m hb ha
  rw [FintypeImpMatrix.eq_sub_comp_sub_comp_transpose]
  refine (h I (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [eqGt_eq_eqGt_eq_gt_aux_eq hm]
  simp only [Function.comp, Tag.sub6, neg_neg]
  exact le_antisymm
    (Network.Eq16.le257 F (eqGt38 (fun _ => eqOption_eqv_eqOption.2.up le_rfl) (fun _ => eqOption_eqv_eqOption.2.up le_rfl) _) one_pos)
    (Network.Eq16.le257 F (eqGt38 (fun _ => eqOption_eqv_eqOption.1.up le_rfl) (fun _ => eqOption_eqv_eqOption.1.up le_rfl) _) one_pos)

end CoreLib.Networks.NSEq4
