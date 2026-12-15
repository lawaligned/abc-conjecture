module

public import Arithmetic.CoreLib.ModP.ImpIdemMul
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {I : Type} [Fintype I]

namespace ImpIdemMul
variable (F : ImpIdemMul M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def eq7 (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def eq53 (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.eq7 f Z n
def Pred51 (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ oneComapEqGt Z, F.p {k | h k = m} w ∈ oneComapEqGt Z

variable {F}
theorem Struct41.aux29 {c : ProjLine.OppositePair M} (hc : F.Struct41 c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem Struct41.step_sub_eq_abs {c : ProjLine.OppositePair M} (hc : F.Struct41 c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem Struct41.eq50 {c : ProjLine.OppositePair M} (hc : F.Struct41 c f) (Z : M.Sub Unit) : c.eq50 Unit Z = F.eq53 f Z := by
  refine iSup_congr fun n => ?_
  rw [boxProd_unit_eq_gt_eq, boxProd_unit_eq_gt_eq, boxProd_unit_eq_gt_eq, hc.aux29, hc.step_sub_eq_abs, ← Int.cast_one, ← Int.cast_add, hc.aux29]
  rfl
theorem Struct41.eq {c c' : ProjLine.OppositePair M} (hc : F.Struct41 c f) (hc' : F.Struct41 c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨RFiltration.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), RFiltration.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem monotone15 (f : I → ℤ) : Monotone (F.eq53 f) := by
  obtain ⟨c, hc⟩ := F.struct41 f
  simpa only [← funext hc.eq50] using c.monotone24 Unit
theorem eq507 (f : I → ℤ) (Z : M.Sub Unit) : val (F.eq53 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.struct41 f
  exact hc.eq50 Z ▸ c.dimOf_eq_dimOf5 Unit Z
theorem spread_le_spread6 (f : I → ℤ) (Y Z : M.Sub Unit) : ModularVal.spread (F.eq53 f Y) (F.eq53 f Z) ≤ ModularVal.spread Y Z :=
  ModularVal.spread_le_spread5 (F.monotone15 f) (F.eq507 f) Y Z

theorem spread_le_mul_dimOf {c c' : ProjLine.OppositePair M} (hc : F.Struct41 c f) (hc' : F.Struct41 c' g) (hB : ∀ k ∉ B, f k = g k) (X : SatIsSaturatedNamespace M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : ModularVal.spread (X.fn275 γ c) (X.fn275 γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, Pred54 (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.pred53 Bᶜ C
  refine SatIsSaturatedNamespace.spread_le_mul_dimOf hγ X c c' (F.isCompl3 B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← inter_eq3]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem spread_le_mul3 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    ModularVal.spread (F.eq53 f Z) (F.eq53 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.struct41 f
  obtain ⟨c', hc'⟩ := F.struct41 g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [SatIsSaturatedNamespace.const_eq_unit one, hc.eq50, hc'.eq50] using F.spread_le_mul_dimOf hc hc' hB (SatIsSaturatedNamespace.const Z) one

variable {F}
theorem mem_oneComap_iff_exists_mem_oneComap_mem {n : ℤ} {y : M.W} :
    y ∈ oneComapEqGt (F.eq7 f Z n) ↔ ∃ z ∈ oneComapEqGt Z, z ∈ oneComapEqGt (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, fn94, e⟩ := mem_oneComap_iff_exists_mem_oneComap_exists.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.mem_iff_eq_mem.1 hy'
    rw [← h₁, ← e, map_add, eq_zero43 fn94 (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact eq330 hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨mem_oneComap_iff_exists_mem_oneComap_exists.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (mem_oneComap2 hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, mem_oneComap2 hz' fun k _ h => le_of_eq h⟩
    have := F.inter_add_inter_eq2 Set.univ {k | f k = n} z
    rw [Set.univ_inter, univ_eq] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem mem_eq_mem {n : ℤ} {z : M.W} (hz : z ∈ oneComapEqGt Z) (hz' : z ∈ oneComapEqGt (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ oneComapEqGt (F.eq53 f Z) := oneComap_le_oneComap (le_iSup (F.eq7 f Z) n) (mem_oneComap_iff_exists_mem_oneComap_mem.2 ⟨z, hz, hz', rfl⟩)
theorem eq_sup {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.eq53 f Z = s.sup (F.eq7 f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.eq7 f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine le229 fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := mem_oneComap_iff_exists_mem_oneComap_mem.1 hy
    rw [eq_zero43 hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem oneComap_le {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ oneComapEqGt Z, z ∈ oneComapEqGt (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : oneComapEqGt (F.eq53 f Z) ≤ T := by
  rw [eq_sup (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine oneComap_sup_le fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := mem_oneComap_iff_exists_mem_oneComap_mem.1 hy
  exact H n z hz hz'
theorem le218 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ oneComapEqGt Z, z ∈ oneComapEqGt (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ oneComapEqGt T) : F.eq53 f Z ≤ T :=
  le229 fun _ hw => oneComap_le H hw
theorem le141 {T : M.Sub Unit} (eqGt5 : F.Pred51 h Z) (H : ∀ k₀, ∀ z ∈ oneComapEqGt Z,
    z ∈ oneComapEqGt (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ oneComapEqGt T) : F.eq53 f Z ≤ T := by
  refine le218 fun n z hz hz' => ?_
  rw [← F.sum_mem_image_inter h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← eq_inter]
    exact H k₀ _ (eqGt5 _ z hz) (mem_oneComap2 hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [eq_zero43 hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem pred_sub (F : ImpIdemMul M I) (f : I → ℤ) (Z : M.Sub Unit) : F.Pred51 f (F.eq53 (-f) Z) := by
  intro m w hw
  refine oneComap_le (T := (oneComapEqGt (F.eq53 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [eq381 (F.mem35 _ z) (B := {k | f k = m}) (by tiles)]
    exact mem_eq_mem hz hz'
  · rw [eq_zero43 (F.mem35 _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem eq416 (F : ImpIdemMul M I) (f : I → ℤ) (A : Set I) : F.eq53 f (F.E A) = F.E A :=
  ModularVal.eq179 (le218 fun _ _ hz _ => mem_oneComap2 hz fun _ hk _ => hk) (F.eq507 f _).ge
theorem abs_le_eq_abs (F : ImpIdemMul M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.eq53 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.eq507 f (Z ⊓ _)]
  congr 1
  refine le_antisymm (le229 fun w hw => ?_)
    (le_inf (F.monotone15 f inf_le_left) ((F.monotone15 f inf_le_right).trans (F.eq416 f _).le))
  rw [← F.mem_iff_eq_mem.1 hw.2]
  refine oneComap_le (T := (oneComapEqGt (F.eq53 f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [eq381 (F.mem35 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact mem_eq_mem ⟨hz, oneComap_le_oneComap (le227 fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [eq_zero43 (F.mem35 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem eq437 (eqGt5 : F.Pred51 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.eq53 f Z = F.eq53 g Z := by
  refine ModularVal.eq179 (le141 eqGt5 fun k₀ z hz hz' => ?_) (by rw [eq507, eq507])
  rw [eq330 hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact mem_eq_mem hz (oneComap_le_oneComap (le227 fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem eq530 (hY : F.Pred51 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.eq53 g (F.eq53 f Y) = F.eq53 g Y := by
  refine (ModularVal.eq179 (le141 hY fun k₀ z hz hz' => ?_) (by rw [eq507, eq507, eq507])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ oneComapEqGt (F.eq53 f Y) :=
    mem_eq_mem hz (oneComap_le_oneComap (le227 fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := mem_eq_mem (f := g) (n := g k₀) h₁ (mem_oneComap2 hz' fun k hk _ => hk.1)
  rwa [eq_inter, eq330 hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem spread_le_mul2 (hY : F.Pred51 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    ModularVal.spread (F.eq53 g (F.eq53 f Y)) (F.eq53 g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← eq530 hY ref]
  refine (F.spread_le_spread6 g _ _).trans (F.spread_le_mul3 (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end ImpIdemMul

def sumMemTheorem (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem sumMem_le_card_mul (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : sumMemTheorem x s Z ≤ s.card * M.totalOf := by
  rw [sumMemTheorem]
  simpa using Finset.sum_le_card_nsmul s _ M.totalOf fun n _ => ModularVal.le79 (le_top (a := Z ⊓ x n))
theorem sumMem_sub_sumMem_le (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    sumMemTheorem x s Y - sumMemTheorem x s Z ≤ s.card * ModularVal.spread Y Z := by
  rw [sumMemTheorem, sumMemTheorem, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (ModularVal.spread Y Z) fun n _ =>
    ((le_abs_self _).trans (ModularVal.abs_sub_abs_le3 _ _)).trans (ModularVal.spread_le_spread4 Y Z (x n))

namespace ImpIdemMul
variable (F : ImpIdemMul M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem le236 (A : Set I) : F.eq53 g (Z ⊓ F.E A) ≤ F.eq53 g Z ⊓ F.E A :=
  le_inf (F.monotone15 g inf_le_left) ((F.monotone15 g inf_le_right).trans (F.eq416 g A).le)
theorem sumMem_eq_gt_le (A : ℤ → Set I) : sumMemTheorem (fun n => F.E (A n)) s Z ≤ sumMemTheorem (fun n => F.E (A n)) s (F.eq53 g Z) :=
  Finset.sum_le_sum fun n _ => (F.eq507 g _).ge.trans (ModularVal.le79 (F.le236 g Z (A n)))
theorem sumMem_eq_gt_abs : sumMemTheorem (fun n => F.E {k | n ≤ f k}) s (F.eq53 f Z) = sumMemTheorem (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.abs_le_eq_abs f Z n
theorem abs_le_abs_lt (n : ℤ) : (F.eq53 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.eq53 g (F.eq7 f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.isCompl3 {k | n < f k}
  have hU : F.eq53 g (S ⊓ Q) ≤ Q := (F.le236 g S _).trans inf_le_right
  have h6 : P ≤ F.eq53 g S := (F.eq416 g _).ge.trans (F.monotone15 g le_sup_right)
  have h8 : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := ModularVal.modular U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, ValLattice.val_bot, add_zero] at this
  have e : F.eq53 g (S ⊓ Q) ⊔ P = F.eq53 g S := by
    refine ModularVal.eq179 (sup_le (F.monotone15 g inf_le_left) h6) (le_of_eq ?_)
    rw [h8 _ hU, eq507, eq507, ← h8 _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.eq53 g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.monotone15 g le_sup_left) h6)
    _ = F.eq53 g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem spread_le_mul_sumMem (hs : ∀ k, f k ∈ s) : ModularVal.spread (F.eq53 f (F.eq53 g Z)) (F.eq53 g (F.eq53 f Z)) ≤
    2 * (sumMemTheorem (fun n => F.E {k | n ≤ f k}) s (F.eq53 g Z) - sumMemTheorem (fun n => F.E {k | n ≤ f k}) s Z) := by
  have fn94 : val (F.eq53 f (F.eq53 g Z)) = val (F.eq53 g (F.eq53 f Z)) := by simp only [eq507]
  have h₁ := ModularVal.sub_eq_rel_sub (F.eq53 f (F.eq53 g Z)) (F.eq53 g (F.eq53 f Z))
  rw [ModularVal.spread_eq_rel_add, show ModularVal.rel (F.eq53 g (F.eq53 f Z)) _ = ModularVal.rel _ (F.eq53 g (F.eq53 f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [eq_sup (f := f) (Z := F.eq53 g Z) hs, sumMemTheorem, sumMemTheorem, ← Finset.sum_sub_distrib]
  refine (ModularVal.rel_sup_le_sum_mem_rel _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (ModularVal.rel_le_rel3 _ ((F.abs_le_abs_lt f g Z n).trans (F.monotone15 g (le_iSup (F.eq7 f Z) n)))).trans ?_
  refine ((ModularVal.rel_le_rel2 _ _ _).trans (ModularVal.rel_le_rel4 _ _ _)).trans (le_of_eq ?_)
  rw [ModularVal.rel, inf_eq_right.2 (F.le236 g Z _), eq507]
end ImpIdemMul
end CoreLib.ModP.NSImpIdemMul
