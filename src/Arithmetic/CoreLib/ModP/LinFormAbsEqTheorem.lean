module

public import Arithmetic.CoreLib.ModP.RenamingOneBoth
public import Arithmetic.CoreLib.ModP.InclOfEqInclOfEq

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqvIsFlat
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : fn85 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem le202 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev linFormAbsEqTheorem (ι : ℕ ↪ ℕ) (g : fn85 p j) (l : ℕ) : Omega → ZMod (p ^ (j + 1)) := linForm _ ι (absEqGt g l)

theorem isUniform_eq_gt_linForm5 (ι : ℕ ↪ ℕ) (g : fn85 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniform fun ω α => linFormAbsEqTheorem ι g (i α) ω := by
  have := (isUniform_eq_gt_coordOf2 (le202 p j) (i.trans ι)).permute (fn258 _ ι g)
  simp only [← permute_coordOf_eq_linForm (le202 p j)]
  exact this
theorem isUniform_eq_gt_linForm4 (ι : ℕ ↪ ℕ) (g : fn85 p j) (s : Finset ℕ) : IsUniform fun ω (l : s) => linFormAbsEqTheorem ι g l ω :=
  isUniform_eq_gt_linForm5 ι g (Function.Embedding.subtype _)
theorem isUniform_linForm4 (ι : ℕ ↪ ℕ) (g : fn85 p j) (l : ℕ) : IsUniform (linFormAbsEqTheorem ι g l) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm4 ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem coordIdx_linForm (ι : ℕ ↪ ℕ) (g : fn85 p j) (l : ℕ) : (coordIdxPowAdd ι g l).Is (linFormAbsEqTheorem ι g l) := by
  rw [Struct4.Is, linFormAbsEqTheorem, ← permute_coordOf_eq_linForm (le202 p j), ker_permute_eq_move, oneEq_coordIdx_coordOf (le202 p j)]
  rfl
theorem permute_linForm_eq_linForm (g' : fn85 p j) (l : ℕ) : permute (fn258 _ ι g') (linFormAbsEqTheorem ι g l) = linFormAbsEqTheorem ι (g' * g) l :=
  permute_linForm_eq_linForm_one ι (le202 p j) g' _
theorem indep_eq_gt_linForm (ι : ℕ ↪ ℕ) (g : fn85 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => linFormAbsEqTheorem ι g l ω) fun ω (l : t) => linFormAbsEqTheorem ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => coordOf (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => coordIdx (p ^ (j + 1)) (ι l) : Finset CoordIdx) : Set CoordIdx) := fun s _ _ e =>
    funext fun l => dependsOn_coordOf_set_coordIdx (Finset.mem_image_of_mem (fun l => coordIdx _ (ι l)) l.2) e
  have := (indep11 (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (coordIdx_eq_coordIdx_iff_eq.1 e)).2 h)).permute (fn258 _ ι g)
  simp only [← permute_coordOf_eq_linForm (le202 p j)]
  exact this

theorem smul_eq7 {I : Finset CoordIdx} {z : W.M.F} (h : SupportedIn I z) (hI : ∀ l, coordIdx (p ^ (j + 1)) (ι l) ∉ I)
    (g : fn85 p j) : fn258 _ ι g • z = z :=
  let ⟨d, hd⟩ := (carrierEqAbsAtTopSingle.within g).exists
  h _ _ (renaming_one_rangeImage ι (le202 p j) hd) (disjoint_rangeImage hI d)
theorem supportedIn_rangeImage_pow_add_one (hg : carrierEqAbsAtTopSingle.Within g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (coordIdxPowAdd ι g l).Supported z) :
    SupportedIn (rangeImageEq (p ^ (j + 1)) ι d) z := by
  have := (SupportedIn.mono h (Finset.singleton_subset_iff.2 (mem_rangeImage_iff_lt_coordIdx.2 ⟨l, hl, rfl⟩))).renaming
    (renaming_one_rangeImage ι (le202 p j) hg)
  exact smul_inv_smul (fn258 _ ι g) z ▸ this

def Pred51 (W : ModPSystem p) (ι : ℕ ↪ ℕ) (g : fn85 p j) : Set W.M.F :=
  {z | ∀ l, MetricCone.Struct39 ((coordIdxPowAdd ι g l).top W) ((coordIdxPowAdd ι g l).sub6 W) z}
theorem zeroZero_pred : ZeroZero (Pred51 W ι g) :=
  ⟨fun _ => struct_zero3 _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (Struct4.opposite2 _) (hy l)⟩

theorem smul_ofRV_coordsOn_eq {a : Ren} {I : Finset CoordIdx} (h : Renaming a.1 I) :
    a • ofRV W (coordsOn I) = ofRV W (coordsOn I) ∧ a • leSubTopDef W I = leSubTopDef W I :=
  ⟨(Struct4.ofRV_coordsOn_eq_ofRV_coordsOn ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (VarPath.F Y)) h.ofCoords_move_eq_ofCoords_move.1),
    (Struct4.sub_eq_sub9 (B := ⟨a, I⟩) (B' := Struct4.oneEq I) h.ofCoords_move_eq_ofCoords_move.2).trans (one_smul _ _)⟩
theorem smul_eq_smul33 (a : Ren) (n n' : W.M.F) (b : ℝ) : a • fn162 n n' b = fn162 (a • n) (a • n') b := by
  rw [fn162, smulEqSmul, smul_comm, smul_comm a, fn162]
theorem smul_eq_mul13 (g' : fn85 p j) : fn258 _ ι g' • fn151 W ι g β = fn151 W ι (g' * g) β := by
  rw [fn151, smul_bigSum_eq_bigSum]
  refine bigSum_eq_bigSum4 fun l _ => ?_
  rw [smul_eq_smul33, ← (Struct4.move_top_eq_smul _ _).1, ← (Struct4.move_top_eq_smul _ _).2, coordIdxPowAdd, coordIdxPowAdd, map_mul]
  rfl
theorem supportedIn_rangeImage_pow_add (hg : carrierEqAbsAtTopSingle.Within g d) (hβ : β.support ⊆ Finset.range d) :
    SupportedIn (rangeImageEq (p ^ (j + 1)) ι d) (fn151 W ι g β) :=
  have cone := (zeroZero_abs_supportedIn_and (X := W.M.F) (rangeImageEq (p ^ (j + 1)) ι d)).1
  cone.bigSum fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (supportedIn_rangeImage_pow_add_one hg hl' (Struct4.supported_top _).1)) _
      (cone.smul _ _ (supportedIn_rangeImage_pow_add_one hg hl' (Struct4.supported_top _).2))
theorem smul_evens_eq_eqGt (W : ModPSystem p) (j d : ℕ) : ∃ τ : Ren, ∀ (g : fn85 p j) (β : ℕ →₀ ℝ), carrierEqAbsAtTopSingle.Within g d →
    β.support ⊆ Finset.range d → τ • fn151 W evens g β = fn151 W eqGtMul g β := by
  obtain ⟨τ, comm, move⟩ := carrierEq_zMod_within_imp (le202 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [fn151, smul_bigSum_eq_bigSum]
  refine bigSum_eq_bigSum4 fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((coordIdxPowAdd evens g l).move τ).aux45 = (coordIdxPowAdd eqGtMul g l).aux45 := by
    rw [Struct4.aux45, Struct4.move, coordIdxPowAdd, comm g hg, Subgroup.coe_mul, VarT.move_mul, e]; rfl
  have moveOneOffPart : ((coordIdxPowAdd evens g l).move τ).moveOneOffPart = (coordIdxPowAdd eqGtMul g l).moveOneOffPart := by
    rw [Struct4.moveOneOffPart, Struct4.move, coordIdxPowAdd, comm g hg, Subgroup.coe_mul, VarT.move_mul, e']; rfl
  rw [smul_eq_smul33, ← (Struct4.move_top_eq_smul _ _).1, ← (Struct4.move_top_eq_smul _ _).2, Struct4.sub_eq_sub9 moveOneOffPart, Struct4.top, var, ← Struct4.top]

variable [W.IsDense]
theorem mem_pred4 {I : Finset CoordIdx} {z : W.M.F} (h : SupportedIn I ((fn258 _ ι g)⁻¹ • z))
    (hI : ∀ l, coordIdx (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {coordIdx (p ^ (j + 1)) (ι l)}) : z ∈ Pred51 W ι g := fun l =>
  ((Struct4.opposite2 _).eq_pred_iff z).1 ((hI l).elim
    (fun hl => Struct4.pred58 (h.offPart (Finset.disjoint_singleton_left.2 hl))) fun hl => Struct4.pred_top_sub2 (h.mono hl))
theorem mem_pred {m : ℕ} {z : W.M.F} (h : (coordIdxPowAdd ι g m).Supported z) : z ∈ Pred51 W ι g :=
  mem_pred4 h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (coordIdx_eq_coordIdx_iff_eq.1 (Finset.mem_singleton.1 e)))
theorem mem_pred2 {m : ℕ} {z : W.M.F} (h : DependsOnRV (linFormAbsEqTheorem ι g m) z) : z ∈ Pred51 W ι g :=
  mem_pred (h.on (coordIdx_linForm ι g m).ge)
theorem mem_pred3 {I : Finset CoordIdx} {z : W.M.F} (h : SupportedIn I z) (hI : ∀ l, coordIdx (p ^ (j + 1)) (ι l) ∉ I)
    (g : fn85 p j) : z ∈ Pred51 W ι g :=
  mem_pred4 (I := I) (by rwa [← map_inv, smul_eq7 h hI]) fun l => .inl (hI l)

theorem struct_pred_coordIdx_top (l : ℕ) (b : ℝ) : Struct61 (Pred51 W ι g) (fn162 ((coordIdxPowAdd ι g l).top W) ((coordIdxPowAdd ι g l).sub6 W) b)
    fun z => b * inner_ z ((coordIdxPowAdd ι g l).top W) :=
  Struct61.fn162 zeroZero_pred (mem_pred (Struct4.supported_top _).1) (mem_pred (Struct4.supported_top _).2) (fun _ hz => hz l) b
theorem struct_pred_eq_gt (ι : ℕ ↪ ℕ) (g : fn85 p j) (β : ℕ →₀ ℝ) : Struct61 (Pred51 W ι g) (fn151 W ι g β)
    fun z => β.sum fun l b => b * inner_ z ((coordIdxPowAdd ι g l).top W) :=
  Struct61.bigSum zeroZero_pred fun l _ => struct_pred_coordIdx_top l (β l)

omit [W.IsDense] in
theorem zero_eq_zero24 : fn151 W ι g 0 = 0 := bigSum_empty_eq_zero _
theorem add_eq16 : fn151 W ι g (β + β') = fn151 W ι g β ⊞₂ fn151 W ι g β' :=
  (struct_pred_eq_gt ι g _).eq301 ((struct_pred_eq_gt ι g β).box zeroZero_pred (struct_pred_eq_gt ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem smul_eq_smul17 (c : ℝ≥0) : fn151 W ι g ((c : ℝ) • β) = c • fn151 W ι g β :=
  (struct_pred_eq_gt ι g _).eq301 ((struct_pred_eq_gt ι g β).smul zeroZero_pred c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem single_eq_coordIdx_top (l : ℕ) (b : ℝ) :
    fn151 W ι g (Finsupp.single l b) = fn162 ((coordIdxPowAdd ι g l).top W) ((coordIdxPowAdd ι g l).sub6 W) b :=
  (struct_pred_eq_gt ι g _).eq301 (struct_pred_coordIdx_top l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem single_eq_smul_ofRV (l : ℕ) (c : ℝ≥0) : fn151 W ι g (Finsupp.single l c) = c • ofRV W (linFormAbsEqTheorem ι g l) := by
  rw [single_eq_coordIdx_top, fn162, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), MetricCone.zero_ge_zero_smul,
    zero_eq, (coordIdx_linForm ι g l).top]

theorem sum_mem_single_one_eq_smul_ofRV (s : Finset ℕ) :
    fn151 W ι g (∑ l ∈ s, Finsupp.single l 1) = fn258 _ ι g • ofRV W (coordsOn (s.image fun l => coordIdx (p ^ (j + 1)) (ι l))) ∧
    fn151 W ι g (∑ l ∈ s, Finsupp.single l (-1)) = fn258 _ ι g • leSubTopDef W (s.image fun l => coordIdx (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : ofRV W (coordsOn ∅) = 0 :=
      (ofRV_eq_ofRV3 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (ofRV_eq_gt_eq ())
    have neg : leSubTopDef W ∅ = 0 := by simpa [RFiltration.Opposite, top] using opposite_ofRV_coordsOn_leSub (W := W) ∅
    simp [zero_eq_zero24, top, neg, smul_zero_eq_zero3]
  | insert a s ha ih =>
    have hd : Disjoint {coordIdx (p ^ (j + 1)) (ι a)} (s.image fun l => coordIdx (p ^ (j + 1)) (ι l)) := by
      simpa [coordIdx_eq_coordIdx_iff_eq] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_eq16, add_eq16, ih.1, ih.2, single_eq_coordIdx_top, single_eq_coordIdx_top,
      Finset.image_insert, Finset.insert_eq, ofRV_coordsOn_union_eq hd, leSub_union_eq_leSub hd, smulEqSmul, smulEqSmul, Struct4.ofRV_coordsOn_eq_ofRV_coordsOn]
    simp [fn162, coordIdxPowAdd, Struct4.sub6, Real.toNNReal_of_nonpos]
theorem sum_mem_range_single (hg : carrierEqAbsAtTopSingle.Within g d) :
    fn151 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) ι d)) ∧
    fn151 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = leSubTopDef W (rangeImageEq (p ^ (j + 1)) ι d) :=
  have fixed := smul_ofRV_coordsOn_eq (W := W) (renaming_one_rangeImage ι (le202 p j) hg)
  ⟨(sum_mem_single_one_eq_smul_ofRV _).1.trans fixed.1, (sum_mem_single_one_eq_smul_ofRV _).2.trans fixed.2⟩
theorem sum_mem_single_one_eq_ofRV_eq (s : Finset ℕ) :
    fn151 W ι g (∑ l ∈ s, Finsupp.single l 1) = ofRV W fun ω (l : s) => linFormAbsEqTheorem ι g l ω := by
  have names : ofRV W (coordsOn (s.image fun l => coordIdx (p ^ (j + 1)) (ι l))) =
      ofRV W fun ω (l : s) => coordOf (p ^ (j + 1)) (ι l) ω := by
    refine ofRV_eq_ofRV3 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      dependsOn_coordOf_set_coordIdx (Finset.mem_image_of_mem (fun l => coordIdx _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have statement_eq : Setoid.ker (coordOf (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [oneEq_coordIdx_coordOf (le202 p j)] at statement_eq
    exact congrFun statement_eq ⟨_, Finset.mem_singleton_self _⟩
  rw [(sum_mem_single_one_eq_smul_ofRV s).1, names]
  simp only [← permute_coordOf_eq_linForm (le202 p j)]
  exact smul_ofRV_eq_ofRV _ (isUniform_eq_gt_coordOf2 (le202 p j) ((Function.Embedding.subtype _).trans ι)).1

end CoreLib.ModP.NSEqvIsFlat
