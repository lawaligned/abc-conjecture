module

public import Arithmetic.CoreLib.Networks.StructPlaneEq
public import Arithmetic.CoreLib.Networks.RelEqRel
import Arithmetic.CoreLib.Networks.TendstoEqGtMulExpMulDiv
import Arithmetic.CoreLib.Networks.RescaleByEqRescaleByMul

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace LabelledNetwork
section
set_option linter.unusedSectionVars false
theorem zero_le_field2 (e : LabelledNetwork A) : 0 ≤ e.field23 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_field (e : LabelledNetwork A) (l) : ‖e.d l‖ ≤ e.field23 :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem mul_field_eq_max (e : LabelledNetwork A) (e' : LabelledNetwork B) : (e.mul e').field23 = max e.field23 e'.field23 := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.zero_le_field2)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_le_field l), le_max_of_le_right (e'.norm_le_field l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_field (.inl l)) (zero_le_field2 _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_field (.inr l)) (zero_le_field2 _)
theorem piProd_field_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, LabelledNetwork (A p)) : (piProd e).field23 ≤ ∑ p, (e p).field23 := by
  have h0 (p) : 0 ≤ (e p).field23 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem rescaleBy_field_eq_mul (e : LabelledNetwork A) {t : ℝ} (ht : 0 ≤ t) : (e.rescaleBy t).field23 = t * e.field23 :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem field_eq_field5 (e : LabelledNetwork A) : e.aux27.field23 = e.field23 :=
  iSup_congr fun l => show ‖zeroSubOne (e.d l)‖ = ‖e.d l‖ by simp [zeroSubOne, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem Eq16.aux37 (e : LabelledNetwork A) : e.Eq16 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem Eq16.trans {e e' e'' : LabelledNetwork A} (h : e.Eq16 e') (h' : e'.Eq16 e'') : e.Eq16 e'' := Relation.ReflTransGen.trans h h'
theorem Eq16.aux299 {e e' : LabelledNetwork A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.fn149 z ≤ e'.fn149 fun l => r l (z (h l))) : e.Eq16 e' :=
  (Loc.loc9 _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (eq_gt_prod_mem _ fun l _ => EqImpEqImpEq.mem61 (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).aux23 hn
theorem Eq16.pullback {e e' : LabelledNetwork A} (h : e.Eq16 e') (f : B → A) : (e.pullback f).Eq16 (e'.pullback f) :=
  h.lift (LabelledNetwork.pullback · f) fun _ _ ho hl => ⟨ho, hl.pullback f⟩
theorem Eq16.up {e e' : LabelledNetwork A} (h : e.Eq16 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Eq16 (e'.up c') :=
  (h.lift (LabelledNetwork.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.aux37 e').up hc).aux23 (EqZeroOrExistsEq.aux37 e'))
theorem Eq16.mul {e e' : LabelledNetwork A} {f f' : LabelledNetwork B} (h : e.Eq16 e') (h' : f.Eq16 f') : (e.mul f).Eq16 (e'.mul f') :=
  (h.lift (LabelledNetwork.mul · f) fun _ _ ho hl => ⟨ho.mul (EqZeroOrExistsEq.aux37 f), hl.mul (Loc.aux37 f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(EqZeroOrExistsEq.aux37 e').mul ho, (Loc.aux37 e').mul hl⟩)
theorem Eq16.aux27 {e e' : LabelledNetwork A} (h : e.Eq16 e') : e.aux27.Eq16 e'.aux27 :=
  h.lift LabelledNetwork.aux27 fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg zeroSubOne h).trans zeroSub_zero_eq_zero)
    fun ⟨l', h⟩ => ⟨l', congrArg zeroSubOne h⟩, hl.aux27⟩
theorem Eq16.rescaleBy {e e' : LabelledNetwork A} (h : e.Eq16 e') {t : ℝ} (ht : 0 ≤ t) : (e.rescaleBy t).Eq16 (e'.rescaleBy t) :=
  h.lift (LabelledNetwork.rescaleBy · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.rescaleBy ht⟩

private theorem eqvEq (e : LabelledNetwork A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.fn149 x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = fn126 (φ x = ω)) : e.EqvEqEqLabelledNetwork := by
  have hp (ω : A) (z) : (eqEq8 A).T ω z = fn126 (z () = ω) := (zero_eq_mul3 1).trans (mul_one _)
  have hp' (z) : (eqEq8 A).fn149 z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.loc9 (e' := eqEq8 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (eq_gt_mem_closureAbs3 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).aux23 fun l => Or.inl (hd l)
  · exact (Loc.loc9 (e := eqEq8 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (eq_gt_mem_closureAbs3 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).aux23 fun _ => Or.inl rfl

theorem mul_eqvEq : ((eqEq8 A).mul (eqEq8 B)).EqvEqEqLabelledNetwork := by
  refine eqvEq _ (by rintro (l | l) <;> rfl) (fun x => (mul_eq_gt_inl_add_eq_gt ..).trans (by simp [fn149, eqEq8]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (zero_eq_mul3 1) (zero_eq_mul3 1)).trans ?_
  rw [mul_one, mul_one, ← and_eq_mul]
  exact congrArg fn126 (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem piProd_eq_gt_eqEq {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (piProd fun p => eqEq8 (A p)).EqvEqEqLabelledNetwork := by
  refine eqvEq _ (fun _ => rfl) (fun x => (piProd_eq_sum_eq_gt ..).trans (by simp [fn149, eqEq8]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (zero_eq_mul3 1).trans (mul_one _)).trans ((eq_prod _).symm.trans ?_)
  exact congrArg fn126 (propext funext_iff.symm)
theorem eqEq_eqvEq : (eqEq8 A).aux27.EqvEqEqLabelledNetwork :=
  eqvEq _ (fun _ => zeroSub_zero_eq_zero) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (zero_eq_mul3 1).trans (mul_one _)
theorem rescaleBy_eqvEq2 (t : ℝ) : ((eqEq8 A).rescaleBy t).EqvEqEqLabelledNetwork :=
  eqvEq _ (fun _ => smul_zero t) (fun _ => (rescaleBy_eq_mul2 ..).trans (by simp [fn149, eqEq8]))
    (Equiv.funUnique Unit A) fun _ _ => (zero_eq_mul3 1).trans (mul_one _)
end
end LabelledNetwork

theorem paired2 {s : ℝ} {t t' u u' : LabelledNetwork A} (h : t.Eq16 t') (h' : u.Eq16 u') : (paired s t u).Eq16 (paired s t' u') :=
  (eqEq25 h h' _).up _
theorem eqGt38 {s : ℝ} {b b' : κ → LabelledNetwork A} {a a' : ι → LabelledNetwork A} (h : ∀ k, (b k).Eq16 (b' k))
    (h' : ∀ i, (a i).Eq16 (a' i)) (m : Matrix κ ι ℚ) : (eqGt20 s b a m).Eq16 (eqGt20 s b' a' m) :=
  (eqEq25 (LabelledNetwork.aux465 h) (LabelledNetwork.aux465 h') _).up _
theorem eqGt_eq_gt_pullback (e : B ≃ A) (s G : ℝ) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ) :
    (eqGt20 s (fun k => (b k).pullback e) (fun i => (a i).pullback e) m).ex F G = (eqGt20 s b a m).ex F G := by
  classical
  refine congrArg (Network.ex F G) (congrArg₂ Network.up ?_ (by rw [Fintype.card_congr e]))
  refine eqEq_pullback_eq_eqEq s (LabelledNetwork.fn170 b) (LabelledNetwork.fn170 a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem eqGt_unit_eq_gt (s G : ℝ) (t u : LabelledNetwork A) :
    (eqGt20 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (paired s t u).ex F G := by
  refine Network.eq236 F G ?_ ?_
  · convert eqGt_single_paired (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert paired_eqGt_single_one (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem paired_eqEq_eq_one [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (paired s (LabelledNetwork.eqEq8 A) (LabelledNetwork.eqEq8 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → Plane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (Network.twistBy A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (Network.twistBy A y).fn149 z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (eqEqEq s (LabelledNetwork.eqEq8 A) (LabelledNetwork.eqEq8 A) k).fn149 z = 0 :=
    (eqEq_eq_add_eq ..).trans (by simp [LabelledNetwork.fn149, LabelledNetwork.eqEq8])
  have h0 : (Network.twistBy A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.halfPerimeter y = s := by
    rw [halfPerimeter_eq_halfPerimeter y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), halfPerimeter_eq_dist]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [paired, Network.eq_exp_div_mul, Network.eq236 F G (b := Network.twistBy A y), Network.ex, ite_eq_right h0, Network.twistBy_eq_halfPerimeter_mul, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine Network.Eq16.aux299 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine Network.Eq16.aux299 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem eqGt_mul_eq_gt (hF : F.Pred35) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A)
    (m : Matrix κ ι ℚ) : (eqGt20 (t * s) (fun k => (b k).rescaleBy t) (fun i => (a i).rescaleBy t) m).ex F (t * G) =
      (eqGt20 s b a m).ex F G := by
  refine Eq.trans (congrArg (Network.ex F (t * G)) ?_) (Network.rescaleBy_mul_eq F hF (eqGt20 s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (eqGt20 s b a m).eqFieldEq y w c = (eqGt20 s b a m).eqFieldEq y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : Plane) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem aux_eq_gt_aux (a : ι → LabelledNetwork A) : (LabelledNetwork.fn170 a).aux27 = LabelledNetwork.fn170 fun i => (a i).aux27 := by
  simp only [LabelledNetwork.aux27, LabelledNetwork.fn170]
  congr 1
  funext o
  cases o
  exacts [LabelledNetwork.zeroSub_zero_eq_zero, rfl]
theorem eqGt_eq_eqGt_eq_gt_aux_eq {F F' : Flat} (h : StructPlaneEq F F') (s G : ℝ) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A)
    (m : Matrix κ ι ℚ) : (eqGt20 s b a m).ex F' G =
      (eqGt20 s (fun i => (a i).aux27) (fun k => (b k).aux27) m.transpose).ex F G := by
  classical
  rw [eqGt20, eqGt20, Network.eq_exp_div_mul, Network.eq_exp_div_mul, Network.eq486 h, eqEq_aux_eq_eqEq_sub_aux, eqEq_eq_eqEq_sub, neg_neg, aux_eq_gt_aux, aux_eq_gt_aux]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem eqGt_le_sum_paired2 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).field23 ≤ R) (ha : ∀ i, (a i).field23 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (eqGt20 s b a m).ex F G ≤ ∑ k, ∑ i, (paired s (b k) (a i)).ex F G :=
  eqGt_le_sum_paired F b a hs m hR (fun k l => ((b k).norm_le_field l).trans (hb k))
    (fun i l => ((a i).norm_le_field l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem fintypeImp_and_struct2 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, LabelledNetwork (𝒜 σ)) (t : R → ∀ σ, LabelledNetwork (𝒜 σ))
    (hu : TendstoEqGt (𝒰 : Filter S) u) (ht : TendstoEqGt (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (paired s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : FintypeImpTagNamespace C R, FintypeImpTag5 F 𝒰 s u t r ∧ r.Struct55 := by
  refine NSZeroEq2.fintypeImp_and_struct hs hu ht (fun b a m => (fn139 𝒰 fun σ => (NSZeroEq2.eq9 s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := NSZeroEq2.abs_le3 hs hu ht hb b a m
  have h := tendsto5 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => Network.zero_le14 ..)]

theorem FintypeImpTag5.one_one {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {t : R → ∀ σ, LabelledNetwork (𝒜 σ)} {r : FintypeImpTagNamespace C R}
    (h : FintypeImpTag5 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (paired s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.one_one ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [eqGt_unit_eq_gt, paired_eq_exp_add_div_mul_paired]

theorem FintypeImpTag5.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, LabelledNetwork (𝒜 σ)} {t t' : R → ∀ σ, LabelledNetwork (𝒜 σ)}
    {r : FintypeImpTagNamespace C R} (h : FintypeImpTag5 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : FintypeImpTag5 F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact Network.eq236 F s (eqGt38 (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (eqGt38 (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.eq30 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem FintypeImpTag5.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {t : R → ∀ σ, LabelledNetwork (𝒜 σ)} {r : FintypeImpTagNamespace C R}
    (h : FintypeImpTag5 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    FintypeImpTag5 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.eq30 f) (Tag.eq30 g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem FintypeImpTag5.aux27 {F F' : Flat} (hm : StructPlaneEq F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, LabelledNetwork (𝒜 σ)}
    {t : R → ∀ σ, LabelledNetwork (𝒜 σ)} {r : FintypeImpTagNamespace C R} (h : FintypeImpTag5 F 𝒰 s u t r) :
    FintypeImpTag5 F' 𝒰 s (fun k σ => (t k σ).aux27) (fun c σ => (u c σ).aux27) r.aux27 := by
  intro ι κ _ _ b a m
  rw [FintypeImpMatrix.eq_sub_comp_sub_comp_transpose]
  refine (h (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose).congr fun σ => ?_
  rw [eqGt_eq_eqGt_eq_gt_aux_eq hm]
  simp only [NSAuxEq.aux_eq13, LabelledNetwork.aux_eq8, Function.comp, Tag.sub6, mul_neg, neg_neg]

end CoreLib.Networks
