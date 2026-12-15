module

public import Arithmetic.CoreLib.ModP.LinFormAbsEqTheorem
import Arithmetic.CoreLib.MetricCone.BigSumUnivEqZero

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace CoreLib.ModP.NSEqvIsFlat
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : fn85 p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem eq_eq_gt {q : ℕ} (a : ℕ →₀ ZMod q) (ω : Omega) :
    linForm q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coordOf q (ι l) ω) a := rfl

theorem linearIndependent_eq_gt_one {R : Type} [CommRing R] (g : carrierEqAbsAtTopSingle R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem aux150 {R : Type} [CommRing R] [Nontrivial R] {g g' : carrierEqAbsAtTopSingle R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (linearIndependent_eq_gt_one g s)
  let b' := (Module.Basis.span (linearIndependent_eq_gt_one g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem span_zMod_pow_add (hg : carrierEqAbsAtTopSingle.Within g d) : Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (absEqGt (1 : fn85 p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (absEqGt (1 : fn85 p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (absEqGt g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (VecPow p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem factorsThru_linForm_eq_gt {a : VecPow p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' s)) :
    FactorsThru (linForm _ ι a) fun ω (l : s) => linFormAbsEqTheorem ι g l ω := fun ω ω' e => by
  rw [eq_eq_gt, eq_eq_gt]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem isUniform_mulSum {R : Type} [CommRing R] [Fintype R] {E : σ → Omega → R} (hE : IsUniform fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : IsUniform fun ω α => mulSum (M α) E ω :=
  hE.comp (cardDiv2 M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem isUniform_eq_gt5 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → Omega → R} (hE : IsUniform fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : IsUniform (paired (E a) (E b)) :=
  hE.comp (cardDiv2 ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure EqvIsFlatOfRV (x : OmegaImpZMod W (j + 1)) (m : ℝ) : Prop where
  eqvIsEqvIsEqvIs : EqvIsUniformImp x
  flat : Le x x
  ofRV4 : Le x (ofRV W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, IsUniform E → x (fun ω => β * E ω) = x E
  mass : ∀ E, IsUniform E → inner_ (ofRV W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : OmegaImpZMod W (j + 1)) (g : fn85 p j) (s : Finset ℕ) : W.M.F := bigSum s fun l => x (linFormAbsEqTheorem ι g l)

variable {x y : OmegaImpZMod W (j + 1)} {m : ℝ}
theorem smul_eq_mul9 (hx : Eqv x) (g' : fn85 p j) : fn258 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, smul_bigSum_eq_bigSum]
  exact bigSum_eq_bigSum4 fun l _ => by rw [hx _ _ (isUniform_linForm4 ι g l), permute_linForm_eq_linForm]
theorem supportedIn_rangeImage_pow_add_one_range (hx : Eqv x) (hg : carrierEqAbsAtTopSingle.Within g d) : SupportedIn (rangeImageEq (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (zeroZero_abs_supportedIn_and _).1.bigSum fun l hl =>
    (hx.dependsOnRV (isUniform_linForm4 ι g l)).supportedIn5 (dependsOn_linForm_rangeImage_set ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem eqvIs_add_one_mul {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) :
    EqvIsFlatOfRV (G.up (j + 1)) (j * logRatio η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.bigSum_eq_gt_lt h j.le_succ
  ⟨a, b, c, d, e⟩

theorem aux349 (hx : EqvIsUniformImp x) {E : σ → Omega → ZMod (p ^ (j + 1))} (hE : IsUniform fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InPolar y :=
  let ⟨one, ind⟩ := isUniform_eq_gt_iff.1 hE
  zeroMem_and_mem_and_mem_inPolar ind fun α => ⟨hx.inPolar _ (one α), hx.eqv.dependsOnRV (one α)⟩

theorem bigSum_univ_eq_gt (hx : EqvIsFlatOfRV x m) {E : σ → Omega → ZMod (p ^ (j + 1))} (hE : IsUniform fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (bigSum Finset.univ fun α => x (mulSum (M α) E)) = bigSum Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (bigSum Finset.univ fun α => x (mulSum (M α) E)) = bigSum Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := aux349 hx.eqvIsEqvIsEqvIs (isUniform_mulSum hE unit)
    obtain ⟨x2, h6, mem', -⟩ := aux349 hx.eqvIsEqvIsEqvIs (isUniform_mulSum hE unit')
    have row : mulSum (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => mulSum (M a) E ω + n • mulSum (M b) E ω := by
      funext ω
      simp [mulSum, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.bigSum_univ_eq hab mem, h6.bigSum_univ_eq hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.smul_mul2 hx.eqvIsEqvIsEqvIs.eqv hx.eqvIsEqvIsEqvIs.eqv n (isUniform_eq_gt5 (isUniform_mulSum hE unit) hab)]
    refine congrArg _ (bigSum_eq_bigSum4 fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (aux337 ∅ P ⟨isUnit_one, bigSum_eq_bigSum4 fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [mulSum, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (bigSum_eq_bigSum4 fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((isUniform_eq_gt_iff.1 (isUniform_mulSum hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [mulSum, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem zeroMem_and_mem_linForm (hx : EqvIsUniformImp x) (ι : ℕ ↪ ℕ) (g : fn85 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ (∀ l ∈ s, x (linFormAbsEqTheorem ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InPolar y :=
  (aux349 hx (isUniform_eq_gt_linForm4 ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem eq382 (hx : EqvIsFlatOfRV x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨le202 p j⟩
  obtain ⟨i, M, hM, row⟩ := aux150 e
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_mem_linForm hx.eqvIsEqvIsEqvIs ι g s
  obtain ⟨x2, h6, mem', -⟩ := zeroMem_and_mem_linForm hx.eqvIsEqvIsEqvIs ι g' s'
  have left : V ι x g s = bigSum Finset.univ fun α : s => x (linFormAbsEqTheorem ι g α) :=
    flat.bigSum_eq_bigSum5 mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => inner_ z (x (linFormAbsEqTheorem ι g l))).symm
  have right : V ι x g' s' = bigSum Finset.univ fun α : s => x (linFormAbsEqTheorem ι g' (i α)) :=
    h6.bigSum_eq_bigSum5 mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => inner_ z (x (linFormAbsEqTheorem ι g' l))).symm.trans
        (i.sum_comp fun α => inner_ z (x (linFormAbsEqTheorem ι g' α))).symm
  rw [left, right, ← bigSum_univ_eq_gt hx (isUniform_eq_gt_linForm4 ι g s) hM]
  refine bigSum_eq_bigSum4 fun α _ => congrArg x (funext fun ω => ?_)
  rw [linFormAbsEqTheorem, absEqGt, row, eq_eq_gt, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem one_range_eq_range (hx : EqvIsFlatOfRV x m) (hg : carrierEqAbsAtTopSingle.Within g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  eq382 hx (span_zMod_pow_add hg).symm

theorem inPolar11 (hx : EqvIsUniformImp x) : InPolar (V ι x g s) :=
  let ⟨_, flat, mem, inPolar⟩ := zeroMem_and_mem_linForm hx ι g s
  inPolar _ (flat.bigSum_mem mem)
theorem mem_pred5 (hx : Eqv x) : V ι x g s ∈ Pred51 W ι g :=
  zeroZero_pred.bigSum fun l _ => mem_pred2 (hx.dependsOnRV (isUniform_linForm4 ι g l))

theorem inner__eq_inner__linForm (hx : EqvIsUniformImp x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : DependsOnRV (linFormAbsEqTheorem ι g i) u) :
    inner_ (V ι x g s) u = inner_ (x (linFormAbsEqTheorem ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_mem_linForm hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (linFormAbsEqTheorem ι g i) := by
    rw [eq70, V, V, ← bigSum_insert_eq_bigSum (u := fun l => x (linFormAbsEqTheorem ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => linFormAbsEqTheorem ι g l ω) (linFormAbsEqTheorem ι g i) :=
    (indep_eq_gt_linForm ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : DependsOnRV (fun ω (l : s.erase i) => linFormAbsEqTheorem ι g l ω) (V ι x g (s.erase i)) :=
    (zeroZero_abs_dependsOnRV_and _).1.bigSum fun l hl => (hx.eqv.dependsOnRV (isUniform_linForm4 ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (dist_pow_eq_dist4 ind (x' := 0) (inPolar11 hx) (fun _ _ => (inner__zero_eq_zero4 _).le) (by simpa using inPolar11 hx) fix
    (zeroZero_abs_dependsOnRV_and _).1.zero (hx.eqv.dependsOnRV (isUniform_linForm4 ι g i)) hu).2.1
  rw [split, ← zero_eq10 u, this, inner__zero_eq_zero3, zero_add, zero_eq10]

theorem inner__eq_sum_eq (hx : EqvIsFlatOfRV x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    inner_ (V ι x g s) (fn151 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(struct_pred_eq_gt ι g β).inner__eq _ (mem_pred5 hx.eqvIsEqvIsEqvIs.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(coordIdx_linForm ι g l).top, inner__eq_inner__linForm hx.eqvIsEqvIsEqvIs (hβ hl) (dependsOnRV_ofRV (isUniform_linForm4 ι g l).1), inner__eq_inner_,
    hx.mass _ (isUniform_linForm4 ι g l)]

theorem sum_mem_single_one : fn151 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (ofRV W) g s := by
  refine (struct_pred_eq_gt ι g _).eq301 (Struct61.bigSum zeroZero_pred fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := struct_pred_eq_gt (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [single_eq_smul_ofRV, one_smul] at this

theorem bigSum_eq_gt_bigSum (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) {A B : ℕ → Omega → ZMod (p ^ (j + 1))}
    (h : IsUniform (paired (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (bigSum s fun l => x (A l)) ⊞₂ (bigSum s fun l => y (B l)) = bigSum s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : IsUniform fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (cardDiv (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := isUniform_eq_gt_iff.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_mem_and_mem_inPolar ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.inPolar _ (one (.inl l)), hx.eqv.dependsOnRV (one (.inl l))⟩, ⟨hy.inPolar _ (one (.inr l)), hy.eqv.dependsOnRV (one (.inr l))⟩])
  exact (flat.bigSum_eq_bigSum_eq_gt (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem smul_evens_one_range (hx : EqvIsFlatOfRV x m) {τ : Ren} (hτ : RenamingOneBoth (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V evens x 1 (Finset.range d) ⊞₂ ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) =
      V eqGtMul x 1 (Finset.range d) ⊞₂ ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) := by
  have one : carrierEqAbsAtTopSingle.Within (1 : fn85 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, linFormAbsEqTheorem ι (1 : fn85 p j) l = coordOf _ (ι l) := linForm_single_one_eq
  have x3 := isUniform_paired4 (isUniform_paired_eq_gt_coordOf_evens_eq (le202 p j) (Finset.range d))
  have one3 : τ • V evens x 1 (Finset.range d) =
      bigSum (Finset.range d) fun l => x fun ω => coordOf _ (eqGtMul l) ω + coordOf _ (evens l) ω := by
    rw [V, smul_bigSum_eq_bigSum]
    refine bigSum_eq_bigSum4 fun l hl => ?_
    rw [hx.eqvIsEqvIsEqvIs.eqv _ _ (isUniform_linForm4 evens 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [one3, ← (sum_mem_range_single one).1, sum_mem_single_one, V, V]
  simp only [co]
  rw [bigSum_eq_gt_bigSum (A := fun l => coordOf _ (eqGtMul l)) hx.eqvIsEqvIsEqvIs eqvIs_ofRV_omega_imp x3,
    bigSum_eq_gt_bigSum (A := fun l ω => coordOf _ (eqGtMul l) ω + coordOf _ (evens l) ω) hx.eqvIsEqvIsEqvIs eqvIs_ofRV_omega_imp (isUniform_eq_gt4 x3)]
  refine bigSum_eq_bigSum4 fun l _ => hx.ofRV4 _ _ ?_
  exact isUniform_eq_gt5 (isUniform_eq_gt_coordOf2 (le202 p j) ⟨![eqGtMul l, evens l], by simp [Function.Injective, Fin.forall_fin_two,
    evens_ne_eqGt, (evens_ne_eqGt l l).symm]⟩) (zero_ne_one' (Fin 2))

end CoreLib.ModP.NSEqvIsFlat
