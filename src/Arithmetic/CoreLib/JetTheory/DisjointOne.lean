module
public import Arithmetic.CoreLib.JetTheory.BigSumRangeEq
public import Arithmetic.CoreLib.JetTheory.MemLam
public import Arithmetic.CoreLib.ModP.FlatZeroMemAdmissibleWt
public import Arithmetic.CoreLib.ModP.RenamingOneBoth
public import Arithmetic.CoreLib.ModP.FactorsThruCoordsOn

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime]

def aux33 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_zMod_pow_eq {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (truncMod p j x, aux33 p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (aux33 p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [truncMod, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : Struct50 p m}

abbrev one10 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : CoordIdx := coordIdx (p ^ (m + 1)) (ι l)

def fn152 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset CoordIdx := (rangeImageEq (p ^ (m + 1)) ι d).erase (one10 p m ι l)

omit [Fact p.Prime] in
theorem disjoint_one : Disjoint {one10 p m ι l} (fn152 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem one_mem3 {k : ℕ} (hk : k < d) (ne : k ≠ l) : one10 p m ι k ∈ fn152 p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (NSEqvIsFlat.coordIdx_eq_coordIdx_iff_eq.1 e)), NSEqvIsFlat.mem_rangeImage_iff_lt_coordIdx.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem union_one_eq_rangeImage (hl : l < d) : fn152 p m ι l d ∪ {one10 p m ι l} = rangeImageEq (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (NSEqvIsFlat.mem_rangeImage_iff_lt_coordIdx.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem dependsOn_linForm_basisVec_vecPow {I : Finset CoordIdx} (h : one10 p m ι l ∈ I) : DependsOn (linFormDefOneDef ι (basisVec l : VecPow p m)) (I : Set CoordIdx) := by
  rw [linFormDefOneDef, basisVec, linForm_single_one_eq]
  exact NSEqvIsFlat.dependsOn_coordOf_set_coordIdx h

omit [Fact p.Prime] in
theorem eq_zero18 {a : VecPow p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem dependsOn_oneDef_set_coordIdx (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (oneDefEqMap ι N) (fn152 p m ι l d : Set CoordIdx) := fun ω ω' e => funext fun a => by
  simp only [oneDefEqMap, linFormDefOneDef, linForm]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (NSEqvIsFlat.dependsOn_coordOf_set_coordIdx (one_mem3 ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (eq_zero18 (h' a.2))

theorem oneEq_one_linForm_basisVec : (Struct4.oneEq {one10 p m ι l}).Is (linFormDefOneDef ι (basisVec l : VecPow p m)) := by
  rw [linFormDefOneDef, basisVec, linForm_single_one_eq]
  exact oneEq_coordIdx_coordOf (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem existsAbs_basisVec_vecPow : ExistsAbsEqZero (basisVec l : VecPow p m) := existsAbs_absEq 1 l

theorem isUniform_linForm_basisVec_vecPow : IsUniform (linFormDefOneDef ι (basisVec l : VecPow p m)) := isUniform_linForm existsAbs_basisVec_vecPow

variable {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : IsValid p γ lam)
namespace ImpImp4
include ok

theorem aux502 {n j : ℕ} (hj : j ≤ n) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : ∃ y, InPolar y ∧ DependsOnRV E y ∧
    S.G γ n j E ⊞₂ y = lam • ofRV W E ∧
    ∀ j' ≤ j, lam * inner_ (S.G γ n j' E) (ofRV W E) ≤ inner_ (S.G γ n j' E) (S.G γ n j E) + inner_ (S.G γ n j' E) y := by
  have bij := bijective_zMod_pow_eq (p := p) hj
  have two : IsUniform (paired (truncMod p j ∘ E) (aux33 p n j ∘ E)) := NSImpFinSize.isUniform17 hE (.ofBijective _ bij)
  obtain ⟨u₁, powMulAddPowAdd, ind⟩ := isUniform_paired_iff_isUniform.1 two
  have co := S.eqvIs7 ok.pf lam j
  have i1 : InPolar (lam • ofRV W (aux33 p n j ∘ E)) := (inPolar_ofRV3 powMulAddPowAdd.1).smul lam
  have d4 : DependsOnRV (aux33 p n j ∘ E) (lam • ofRV W (aux33 p n j ∘ E)) := (zeroZero_abs_dependsOnRV_and _).1.smul lam _ (dependsOnRV_ofRV powMulAddPowAdd.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (truncMod p j ∘ E) := fun j' h => by rw [← S.eq460 h hj]
  have eqvIsEqvIsEqvIs := fun j' (h : j' ≤ j) => S.eqvIs3 ok.pf h
  refine ⟨S.co γ lam j (truncMod p j ∘ E) ⊞₂ lam • ofRV W (aux33 p n j ∘ E),
    (projAbs_eq_projAbs_and ind (co.inPolar _ u₁) (co.eqv.dependsOnRV u₁) d4).2 i1,
    (zeroZero_abs_dependsOnRV_and E).1.box _ ((co.eqv.dependsOnRV u₁).mono (NSImpFinSize.factorsThru E _)) _ (d4.mono (NSImpFinSize.factorsThru E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, eq70, eq70 (S.co _ _ _ _),
      ← (dist_eq_dist_and_eq ind.symm i1 d4 (co.eqv.dependsOnRV u₁) ((eqvIsEqvIsEqvIs j le_rfl).eqv.dependsOnRV u₁)).2, eq70 (S.co _ _ _ _),
      S.lam_eq_lam_smul ok.pf ok.le u₁, ← smul_eq_smul, eq70, ← (ofRV_paired_eq_ofRV ind).1]
    exact congrArg _ (ofRV_eq_ofRV3 (NSImpFinSize.factorsThru E fun x => (truncMod p j x, aux33 p n j x))
      fun _ _ e => bij.1 e)
  · have lower := inner__add_inner__inner_ (S.G γ n j' E) (S.co γ lam j (truncMod p j ∘ E)) (lam • ofRV W (aux33 p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [inner__eq_inner_ _ (ofRV W E), S.inner_OfRV ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.inner__lam_eq_mul ok.pf ok.le h u₁, inner__eq_zero8 ind ((eqvIsEqvIsEqvIs j' h).inPolar _ u₁) ((eqvIsEqvIsEqvIs j' h).eqv.dependsOnRV u₁) d4] at lower
    linarith

theorem opposite_add_one_linForm (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    RFiltration.Opposite (S.G γ (m + 1) j (linFormDefOneDef ι (basisVec l : VecPow p m))) o ∧ InPolar o ∧ SupportedIn {one10 p m ι l} o ∧
      ∀ j' ≤ j, RFiltration.Pred64 (S.G γ (m + 1) j (linFormDefOneDef ι (basisVec l : VecPow p m))) o (S.G γ (m + 1) j' (linFormDefOneDef ι (basisVec l : VecPow p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.aux502 ok hj (isUniform_linForm_basisVec_vecPow (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.eqvIs3 ok.pf (h.trans hj)).eqv.dependsOnRV (isUniform_linForm_basisVec_vecPow (ι := ι) (l := l))).on oneEq_one_linForm_basisVec.ge
  obtain ⟨opposite2, hN', field137, pred5⟩ := pred_field_smul_sub ⟨hN, fix.on oneEq_one_linForm_basisVec.ge⟩ (on j le_rfl) (by rw [sum, oneEq_one_linForm_basisVec.top])
  refine ⟨_, opposite2, hN', by simpa [Struct4.Supported, Struct4.oneEq] using field137, fun j' h => pred5 _ (on j' h) ?_⟩
  rw [oneEq_one_linForm_basisVec.top]
  exact prod j' h

theorem bigSum_range_eq_gt (hl : l < d) :
    (bigSum (Finset.range d) fun k => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec k : VecPow p m))) =
      S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m)) ⊞₂
        bigSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec k : VecPow p m)) := by
  have co := S.eqvIs7 ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_mem_and_mem_inPolar (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm3 (ι := ι) (1 : fn85 p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec k : VecPow p m))) fun k => ⟨co.inPolar _ isUniform_linForm_basisVec_vecPow, co.eqv.dependsOnRV isUniform_linForm_basisVec_vecPow⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact bigSum_insert_eq_bigSum flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem supportedIn_existsFin_lam2 (hl : l < d) (field35 : ∀ k, d ≤ k → basisVec k ∈ N) (mem : basisVec l ∈ N) :
    SupportedIn (fn152 p m ι l d) (S.existsFinExistsLe γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := fn152 p m ι l d
  set E := linFormDefOneDef ι (basisVec l : VecPow p m)
  have f3 : N₀.FG := aux372 (low2 d) (inf_le_left.trans inf_le_right)
  have line : addMul (basisVec l) (m + 1) ≤ N ⊓ low p m d := by
    rw [addMul_add_one_eq, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (addMul (basisVec l : VecPow p m) (m + 1)) (hyp 1 l) := addMul_add_one_eq (basisVec l : VecPow p m) ▸ isCompl_span_absEq 1 l
  have split : S.existsFinImpLeAdd γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.existsFinImpLeAdd γ ι N₀ := by
    rw [← S.existsFin_addMul_eq_add ok.pf existsAbs_basisVec_vecPow le_rfl, S.existsFin_eq_existsFin ok.pf (addMul4 _ _) f3,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.existsFin_bot_struct_eq ok.pf, zero_eq, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.eqvIs7 ok.pf lam (m + 1)
  have top := S.eqvIs3 ok.pf (le_refl (m + 1))
  have sum := S.lam_eq_lam_smul ok.pf ok.le (isUniform_linForm_basisVec_vecPow (ι := ι) (l := l) (m := m))
  have d4 : DependsOnRV (coordsOn J) (S.existsFinImpLeAdd γ ι N₀) := (S.inPolar_existsFin_and_dependsOnRV ok.pf f3).2.1.mono
    (NSCondProjCoords.factorsThru_coordsOn2 (dependsOn_oneDef_set_coordIdx (inf_le_left.trans inf_le_right) inf_le_right))
  set C := bigSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec k : VecPow p m))
  have d5 : DependsOnRV (coordsOn J) C := (zeroZero_abs_dependsOnRV_and _).1.bigSum fun k hk => (co.eqv.dependsOnRV isUniform_linForm_basisVec_vecPow).mono
    (NSCondProjCoords.factorsThru_coordsOn2 (dependsOn_linForm_basisVec_vecPow
      (one_mem3 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have d6 : DependsOn E ({one10 p m ι l} : Finset CoordIdx) := dependsOn_linForm_basisVec_vecPow (Finset.mem_singleton_self _)
  have ind : Indep E (coordsOn J) := indep11 d6 (NSImpFinSize.dependsOn_coordsOn_set_coordIdx J) disjoint_one
  have o := ((opposite_ofRV_coordsOn_leSub (W := W) (rangeImageEq (p ^ (m + 1)) ι d)).smul lam).symm
  have h6 : ∀ {y : W.M.F}, DependsOnRV E y → SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) y := fun h =>
    (h.supportedIn5 d6).mono (union_one_eq_rangeImage hl ▸ Finset.subset_union_right)
  have h8 : ∀ {y : W.M.F}, DependsOnRV (coordsOn J) y → SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) y := fun h =>
    (h.supportedIn5 (NSImpFinSize.dependsOn_coordsOn_set_coordIdx J)).mono (Finset.erase_subset _ _)
  have aux25 := fun {y : W.M.F} (h : SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) y) =>
    ((opposite_ofRV_coordsOn_leSub _).pred_smul7 h.pred5 lam).symm
  have cone := (zeroZero_abs_supportedIn_and (X := W.M.F) (rangeImageEq (p ^ (m + 1)) ι d)).1
  have h9 := (zeroZero_abs_dependsOnRV_and _).1.box _ d4 _ d5
  have d7 : DependsOnRV E (lam • ofRV W E) := (zeroZero_abs_dependsOnRV_and _).1.smul lam _ (dependsOnRV_ofRV ⟨_, d6⟩)
  have drop : leSubTopDef W J = ofRV W E ⊞₂ leSubTopDef W (rangeImageEq (p ^ (m + 1)) ι d) := by
    rw [leSub_eq_ofRV_leSub_union disjoint_one.symm, union_one_eq_rangeImage hl, ← oneEq_one_linForm_basisVec.top]
    rfl
  rw [S.existsFin_lam_eq_existsFin_low_bigSum_lam ok field35, split, bigSumRangeEq, S.bigSum_range_eq_gt ok hl,
    ← o.eq463 (aux25 (cone.box _ (h6 (top.eqv.dependsOnRV isUniform_linForm_basisVec_vecPow)) _ (h8 d4)))
      (aux25 (cone.box _ (h6 (co.eqv.dependsOnRV isUniform_linForm_basisVec_vecPow)) _ (h8 d5))),
    (dist_pow_eq_dist4 ind (top.inPolar _ isUniform_linForm_basisVec_vecPow) (co.inPolar _ isUniform_linForm_basisVec_vecPow) (sum ▸ (inPolar_ofRV3 ⟨_, d6⟩).smul lam)
      (top.eqv.dependsOnRV isUniform_linForm_basisVec_vecPow) (co.eqv.dependsOnRV isUniform_linForm_basisVec_vecPow) d4 d5).2.2, sum, eq70 (lam • ofRV W E),
    o.eq463 (aux25 (h8 h9)) (aux25 (h6 d7)), ← smul_eq_smul, ← drop]
  exact (zeroZero_abs_supportedIn_and J).1.box _ (h9.supportedIn5 (NSImpFinSize.dependsOn_coordsOn_set_coordIdx J)) _
    ((zeroZero_abs_supportedIn_and J).1.smul lam _ (NSCondProjCoords.supportedIn_leSub J))

theorem supportedIn_existsFin_lam (h : AndLeOr 1 l N) : ∃ d, SupportedIn (fn152 p m ι l d) (S.existsFinExistsLe γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := iff_exists_le_low.1 fg
    exact ⟨d, S.existsFin_lam_eq_existsFin2 fg ▸ (S.inPolar_existsFin_and_dependsOnRV ok.pf fg).2.1.supportedIn5 (dependsOn_oneDef_set_coordIdx hd le)⟩
  · obtain ⟨d, field35, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.supportedIn_existsFin_lam2 ok hl field35 mem⟩

end ImpImp4
end CoreLib.JetTheory
