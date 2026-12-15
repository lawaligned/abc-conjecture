module

public import Arithmetic.CoreLib.ModP.InnerEqInner2
public import Arithmetic.CoreLib.ModP.MapRangePDigitZero
public import Arithmetic.CoreLib.ModP.EqvIsUniformImp

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux16
open MetricCone Convexity

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem factorsThru (f : Γ → Δ) (Z : Omega → Γ) : FactorsThru (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem factorsThru_paired3 (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z (paired Z Z') := fun _ _ e => congrArg Prod.fst e
theorem factorsThru_paired (Z : Omega → Γ) (Z' : Omega → Δ) : FactorsThru Z' (paired Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem isUniform_comp {E : Omega → Γ} (h : IsUniform E) {f : Γ → Δ} (hf : Function.Bijective f) : IsUniform (f ∘ E) :=
  h.comp (cardDiv (Equiv.ofBijective f hf))
theorem isUniform_paired_comp {E : Omega → Γ} {E' : Omega → Δ} (h : IsUniform (paired E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : CardDivEq f) (hf' : CardDivEq f') : IsUniform (paired (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 h
  isUniform_paired_iff_isUniform.2 ⟨u.comp hf, u'.comp hf', ind.mono (factorsThru f E) (factorsThru f' E')⟩
theorem isUniform_paired_eq_gt_add2 [AddCommGroup Γ] {E E' : Omega → Γ} (h : IsUniform (paired E E')) :
    IsUniform (paired (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 h
  let ⟨v, x2⟩ := ind.eq_gt u fun c => Equiv.addRight c
  isUniform_paired_iff_isUniform.2 ⟨v, u', x2⟩
theorem aux324 {E : Omega → Γ} (h : IsUniform E) : ∃ B : Struct4, B.Is E :=
  let ⟨_, _, ind⟩ := isUniform_and_indep_of_exists_omega Unit h.1
  (h.aux426 ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def zMod (s : Finset ℕ) {q : ℕ} (E : Omega → ZMod q) : Omega → s → ZMod p := fun ω i => pDigit p i (E ω)

theorem eq332 {x y : ZMod (p ^ j)} (h : ∀ i < j, pDigit p i x = pDigit p i y) : x = y :=
  (bijective_zMod_pow_fin_eq_gt_pDigit j).1 (funext fun i => h i i.2)
theorem truncMod_eq_truncMod_iff2 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    truncMod p i x = truncMod p i y ↔ ∀ l < i, pDigit p l x = pDigit p l y :=
  ⟨fun e l hl => by rw [← pDigit_truncMod_eq_pDigit hl hi, e, pDigit_truncMod_eq_pDigit hl hi],
    fun e => eq332 fun l hl => by rw [pDigit_truncMod_eq_pDigit hl hi, pDigit_truncMod_eq_pDigit hl hi, e l hl]⟩
theorem pDigit_eq_pDigit {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → pDigit p l x = pDigit p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), pDigit p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [pDigit, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (eq332 fun l hl => ?_)
    rw [pDigit, pDigit, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem truncMod_divZ_eq_divZ {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    truncMod p j (divZModPow p n x) = divZModPow p j (truncMod p (j + 1) x) := eq332 fun i hi => by
  rw [pDigit_truncMod_eq_pDigit hi h, pDigit_divZ_eq_pDigit, pDigit_divZ_eq_pDigit, pDigit_truncMod_eq_pDigit (by omega) (by omega)]

variable {E : Omega → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem pDigit_eq_pDigit_of_factorsThru_zMod {Γ : Type} {Z : Omega → Γ} : FactorsThru (zMod p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, pDigit p i (E ω) = pDigit p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem factorsThru_zMod {Γ : Type} {Z : Omega → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, pDigit p i (E ω) = pDigit p i (E ω')) → Z ω = Z ω') : FactorsThru Z (zMod p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem factorsThru_zMod2 (h : s ⊆ t) : FactorsThru (zMod p s E) (zMod p t E) :=
  factorsThru_zMod fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem factorsThru_pDigit_comp_zMod {i : ℕ} (h : i ∈ s) : FactorsThru (pDigit p i ∘ E) (zMod p s E) := factorsThru_zMod fun _ _ e => e i h

theorem isUniform_fin_eq_gt_pDigit_comp (hE : IsUniform E) : IsUniform fun ω (i : Fin j) => (pDigit p i ∘ E) ω := isUniform_comp hE (bijective_zMod_pow_fin_eq_gt_pDigit j)
theorem isUniform_pDigit_comp (hE : IsUniform E) {i : ℕ} (hi : i < j) : IsUniform (pDigit p i ∘ E) := hE.comp (cardDiv_pDigit_zMod_pow hi)
theorem isUniform_paired_zMod_range (hE : IsUniform E) (hs : s ⊆ Finset.range j) :
    IsUniform (paired (zMod p s E) (zMod p (Finset.range j \ s) E)) := by
  refine isUniform_comp hE (f := fun x => (fun i : s => pDigit p i x, fun i : ↥(Finset.range j \ s) => pDigit p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => eq332 fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem indep_zMod (hE : IsUniform E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (zMod p s E) (zMod p t E) :=
  (isUniform_paired_iff_isUniform.1 (isUniform_paired_zMod_range hE hs)).2.2.mono (fun _ _ e => e) (factorsThru_zMod2 (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem indep_pDigit_comp_pDigit (hE : IsUniform E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (pDigit p i ∘ E) (pDigit p l ∘ E) :=
  (indep_zMod hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (factorsThru_pDigit_comp_zMod (by simp))
    (factorsThru_pDigit_comp_zMod (by simp))

variable {K : Type} [Field K] {W : FieldSystem K}
theorem ofRV_truncMod_comp_eq {i : ℕ} (hi : i ≤ j) : ofRV W (truncMod p i ∘ E) = ofRV W (zMod p (Finset.range i) E) :=
  ofRV_eq_ofRV3 (factorsThru_zMod fun _ _ e => (truncMod_eq_truncMod_iff2 hi).2 (by simpa using e))
    (pDigit_eq_pDigit_of_factorsThru_zMod.2 fun _ _ e => by simpa using (truncMod_eq_truncMod_iff2 hi).1 e)
theorem ofRV_eq_gt_div {i : ℕ} (hi : i ≤ j) :
    ofRV W (fun ω => (E ω).val / p ^ i) = ofRV W (zMod p (Finset.range j \ Finset.range i) E) :=
  ofRV_eq_ofRV3 (factorsThru_zMod fun _ _ e => (pDigit_eq_pDigit hi).2 fun l h h' => e l (by simp [h, h']))
    (pDigit_eq_pDigit_of_factorsThru_zMod.2 fun _ _ e l hl => (pDigit_eq_pDigit hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem ofRV_zMod_insert_eq (hE : IsUniform E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    ofRV W (zMod p (insert a s) E) = ofRV W (pDigit p a ∘ E) ⊞₂ ofRV W (zMod p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (indep_zMod hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (factorsThru_pDigit_comp_zMod (i := a) (by simp))
    fun _ _ e => e
  rw [← (ofRV_paired_eq_ofRV ind).1]
  refine ofRV_eq_ofRV3 (pDigit_eq_pDigit_of_factorsThru_zMod.2 fun _ _ e i hi => ?_) (factorsThru_zMod fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem ofRV_zMod_empty_eq : ofRV W (zMod p ∅ E) = 0 := by
  rw [← ofRV_eq_gt_eq (W := W) ()]
  exact ofRV_eq_ofRV3 (pDigit_eq_pDigit_of_factorsThru_zMod.2 (by simp)) fun _ _ _ => rfl
theorem ofRV_zMod_mem (hE : IsUniform E) {𝒦 : Set W.M.F} (h : ZeroZero 𝒦) (hd : ∀ i < j, ofRV W (pDigit p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : ofRV W (zMod p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact ofRV_zMod_empty_eq (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [ofRV_zMod_insert_eq hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem ofRV_zMod_eq_bigSum (hE : IsUniform E) {𝒦 : Set W.M.F} (h : ZeroMemSmulGeZero 𝒦) (hd : ∀ i < j, ofRV W (pDigit p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : ofRV W (zMod p s E) = bigSum s fun i => ofRV W (pDigit p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact ofRV_zMod_empty_eq.trans (bigSum_empty_eq_zero _).symm
  | insert a s ha ih =>
    rw [ofRV_zMod_insert_eq hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      bigSum_insert_eq_bigSum h ha fun i hi => hd i (by simpa using hs hi)]
theorem ofRV_eq_ofRV_zMod : ofRV W E = ofRV W (zMod p (Finset.range j) E) := by
  rw [← ofRV_truncMod_comp_eq le_rfl]
  exact congrArg _ (funext fun ω => (truncMod_eq2 _).symm)
theorem struct_and_zMod_and (hE : IsUniform E) {B : Struct4} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.Struct42 B₁ B₂ ∧ B₁.Is (zMod p s E) ∧ B₂.Is (zMod p (Finset.range j \ s) E) := by
  refine Struct4.aux238 ?_ (isUniform_paired_zMod_range hE hs)
  rw [Struct4.Is, ← hB]
  refine le_antisymm (ker_le_ker fun _ _ e => eq332 fun i hi => ?_) (ker_le_ker fun _ _ e =>
    Prod.ext (funext fun i => congrArg (pDigit p i) e) (funext fun i => congrArg (pDigit p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem zeroMem_and_lt_ofRV (hE : IsUniform E) : ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ ∀ i < j, ofRV W (pDigit p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := zeroMem_and_mem_and_mem_inPolar (isUniform_eq_gt_iff.1 (isUniform_fin_eq_gt_pDigit_comp hE)).2 (x := fun i : Fin j => ofRV W (pDigit p i ∘ E))
    fun i => ⟨inPolar_ofRV3 (isUniform_pDigit_comp hE i.2).1, dependsOnRV_ofRV (isUniform_pDigit_comp hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem struct_of_eq_zero (hE : IsUniform E) {B : Struct4} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = ofRV W (zMod p s E)) (hn' : n' = ofRV W (zMod p (Finset.range j \ s) E) ⊞₂ B.sub6 W) :
    n ⊞₂ n' = 0 ∧ (InPolar n ∧ ExistsSupportedInDef n) ∧ (InPolar n' ∧ ExistsSupportedInDef n') ∧ (∀ i < j, ∀ y, DependsOnRV (pDigit p i ∘ E) y → Struct39 n n' y) ∧
      Struct39 n n' (B.sub6 W) ∧ ∀ y, B.Pred49 W y → Struct39 n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := struct_and_zMod_and hE hB hs
  obtain ⟨-, neg, h6⟩ := split.fn156 (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← h6] at hn'
  subst hn hn'
  have h8 : ∀ y : W.M.F, B₁.Supported y → Struct39 (B₁.top W) (B₁.sub6 W) y := fun y hy =>
    (B₁.opposite2.eq_pred_iff y).1 (Struct4.pred_top_sub2 hy)
  have h9 : ∀ y : W.M.F, B₁.Pred49 W y → Struct39 (B₁.top W) (B₁.sub6 W) y := fun y hy =>
    (B₁.opposite2.eq_pred_iff y).1 (Struct4.pred58 hy)
  refine ⟨B₁.opposite2, ⟨B₁.inPolar.1, B₁.supported_top.1.existsSupported⟩, ⟨B₁.inPolar.2, B₁.supported_top.2.existsSupported⟩, fun i hi y hy => ?_, ?_,
    fun y hy => h9 y (split.offPart hy)⟩
  · by_cases h : i ∈ s
    · exact h8 y ((hy.mono (factorsThru_pDigit_comp_zMod h)).on h₁.ge)
    · exact h9 y (split.pred71 ((hy.mono (factorsThru_pDigit_comp_zMod (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact Struct39.box B₁.opposite2 (h8 _ B₁.supported_top.2) (h9 _ (split.pred71 B₂.supported_top.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (Omega → Γ) → W.M.F}
omit [W.IsDense] in
theorem aux250 (h : Le x y) (hx : ∀ E, IsUniform E → x E = x' E) (hy : ∀ E, IsUniform E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 hE
    rw [← hx _ (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem eq_gt_comp_eq_gt_comp (h : Le x y) {f : Δ → Γ} (hf : CardDivEq f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (isUniform_paired_comp hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem eqvIs_eq_gt_comp (h : EqvIsUniformImp x) {f : Δ → Γ} (hf : CardDivEq f) : EqvIsUniformImp fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.inPolar _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem isUniform_zero2 (h : Le x y) {E : Omega → Γ} (hE : IsUniform E) : IsUniformImpIndep 0 x E id (y E) :=
  isUniform_of_isUniform_iff.1 (le_iff_le3.1 h) E hE
theorem aux444 (hx : EqvIsUniformImp x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  le_iff_le3.2 (isUniform_of_isUniform_iff.2 fun _ hE => (isUniform_zero2 h hE).box hx (hy.dependsOnRV hE) (hy'.dependsOnRV hE))
theorem ofRV_eq_gt_add (hx : Eqv x) (h : Le x (ofRV W)) {E : Omega → Γ} {Z : Omega → Θ} (hE : IsUniform E) (hi : Indep E Z) (κ : Θ → Γ) :
    ofRV W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = ofRV W Z ⊞₂ x E := by
  have := eq_gt_add_smul hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, eq70, eq70 (x E)] at this
end Order

end CoreLib.ModP.NSAux16
