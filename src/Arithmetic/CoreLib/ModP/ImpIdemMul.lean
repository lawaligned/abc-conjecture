module

public import Arithmetic.CoreLib.ProjLine.AntiAntitoneEqGtStep
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq
public import Arithmetic.CoreLib.LatticeSystem.MapLeIffLe

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {I : Type} [Fintype I]

def oneComapEqGt (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_oneComap_iff_eq_gt_mem {S : M.Sub Unit} {w : M.W} : w ∈ oneComapEqGt S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem le229 {S T : M.Sub Unit} (h : ∀ w ∈ oneComapEqGt S, w ∈ oneComapEqGt T) : S ≤ T := fun x hx => h (x ()) hx
theorem oneComap_le_oneComap {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ oneComapEqGt S) : w ∈ oneComapEqGt T := h hw
theorem mem_top_sub_unit_oneComap (w : M.W) : w ∈ oneComapEqGt (⊤ : M.Sub Unit) := trivial
theorem mem_bot_sub_unit_oneComap_iff_eq {w : M.W} : w ∈ oneComapEqGt (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 h) (), fun h => LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 (funext fun _ => h)⟩
theorem mem_oneComap_iff_mem_oneComap_and_mem {S T : M.Sub Unit} {w : M.W} : w ∈ oneComapEqGt (S ⊓ T) ↔ w ∈ oneComapEqGt S ∧ w ∈ oneComapEqGt T := Iff.rfl
theorem mem_oneComap_iff_exists_mem_oneComap_exists {S T : M.Sub Unit} {w : M.W} : w ∈ oneComapEqGt (S ⊔ T) ↔ ∃ u ∈ oneComapEqGt S, ∃ v ∈ oneComapEqGt T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, fn94, e⟩ => LatticeSystem.Sub.mem_one_iff_exists_mem_one_exists.2 ⟨_, hu, _, fn94, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, fn94, e⟩ := LatticeSystem.Sub.mem_one_iff_exists_mem_one_exists.1 h
  exact ⟨u (), hu, v (), fn94, congrFun e ()⟩
theorem oneComap_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, oneComapEqGt (A j) ≤ T) : oneComapEqGt (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => oneComapEqGt S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [mem_bot_sub_unit_oneComap_iff_eq.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, fn94, rfl⟩ := mem_oneComap_iff_exists_mem_oneComap_exists.1 hw
    exact T.add_mem (hS hu) (hS' fn94)
theorem boxProd_unit_eq_gt_eq (S : M.Sub Unit) : boxProd (fun _ : Unit => S) = S :=
  LatticeSystem.Sub.ext fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_oneComap_mapEnd_top {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hu : u * u = u) {w : M.W} :
    w ∈ oneComapEqGt (LatticeSystem.Sub.mapEnd u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure ImpIdemMul (M : FinSystem.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  idem : ∀ k, pr k * pr k = pr k
  neImpImp : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace ImpIdemMul
variable (F : ImpIdemMul M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := LatticeSystem.Sub.mapEnd (F.P A) ⊤

theorem mul_eq_inter (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.neImpImp k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem univ_eq_one : F.P Set.univ = 1 := by simp [P, F.sum]
theorem empty_eq_zero : F.P ∅ = 0 := by simp [P]
theorem inter_add_inter_eq (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem sum_mem_inter_abs {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem eq_inter (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.mul_eq_inter A B)) w
theorem univ_eq (w : M.W) : F.p Set.univ w = w := by rw [p, univ_eq_one]; rfl
theorem empty_eq_zero2 (w : M.W) : F.p ∅ w = 0 := by rw [p, empty_eq_zero]; rfl
theorem inter_add_inter_eq2 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.inter_add_inter_eq A B)) w
theorem sum_mem_image_inter {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sum_mem_inter_abs h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem mem_iff_eq_mem : w ∈ oneComapEqGt (F.E A) ↔ F.p A w = w := mem_oneComap_mapEnd_top (by rw [mul_eq_inter, Set.inter_self])
theorem mem35 (A : Set I) (w : M.W) : F.p A w ∈ oneComapEqGt (F.E A) := by rw [mem_iff_eq_mem, eq_inter, Set.inter_self]
variable {F}
theorem eq330 (hw : w ∈ oneComapEqGt (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.mem_iff_eq_mem.1 hw, eq_inter, eq_inter]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem eq_zero43 (hw : w ∈ oneComapEqGt (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (eq330 hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.empty_eq_zero2 w)
theorem eq381 (hw : w ∈ oneComapEqGt (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (eq330 hw fun k hk => iff_of_true (h k hk) hk).trans (F.mem_iff_eq_mem.1 hw)
theorem le227 (h : A ⊆ B) : F.E A ≤ F.E B := le229 fun _ hw => F.mem_iff_eq_mem.2 (eq381 hw h)
theorem mem_oneComap2 (hw : w ∈ oneComapEqGt (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ oneComapEqGt (F.E C) := by
  rw [← F.mem_iff_eq_mem.1 hw, eq_inter]
  exact oneComap_le_oneComap (le227 fun _ hl => h _ hl.2 hl.1) (F.mem35 _ w)
theorem mem_oneComap (hw : w ∈ oneComapEqGt (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ oneComapEqGt (F.E C) := by
  have e := F.inter_add_inter_eq2 Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, univ_eq] at e
  exact e ▸ mem_oneComap2 hw h
variable (F)
theorem univ_eq_top2 : F.E Set.univ = ⊤ := top_unique (le229 fun w _ => F.mem_iff_eq_mem.2 (F.univ_eq w))
theorem empty_eq_bot : F.E ∅ = ⊥ := bot_unique (le229 fun w hw => mem_bot_sub_unit_oneComap_iff_eq.2 ((F.mem_iff_eq_mem.1 hw).symm.trans (F.empty_eq_zero2 w)))
theorem inter_eq3 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (le227 Set.inter_subset_left) (le227 Set.inter_subset_right))
    (le229 fun w hw => by rw [mem_iff_eq_mem, ← eq_inter, F.mem_iff_eq_mem.1 hw.2, F.mem_iff_eq_mem.1 hw.1])
theorem union_eq (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le229 fun w hw => ?_)
    (sup_le (le227 Set.subset_union_left) (le227 Set.subset_union_right))
  refine mem_oneComap_iff_exists_mem_oneComap_exists.2 ⟨_, mem_oneComap2 hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, mem_oneComap2 hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [inter_add_inter_eq2, univ_eq]
theorem eq_top7 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, univ_eq_top2]
theorem eq_bot5 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, empty_eq_bot]
theorem isCompl3 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← inter_eq3, Set.inter_compl_self, empty_eq_bot]),
    codisjoint_iff.2 (by rw [← union_eq, Set.union_compl_self, univ_eq_top2])⟩
theorem pred53 (A B : Set I) : Pred54 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [Pred54, ← inter_eq3, ← inter_eq3, ← union_eq, Set.inter_union_compl]
theorem union_le_add (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [union_eq]
  linarith [ModularVal.modular (F.E A) (F.E B), ValLattice.zero_le28 (F.E A ⊓ F.E B)]
theorem inter_eq_sub (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := ModularVal.modular (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← union_eq, ← inter_eq3, F.eq_bot5 (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), ValLattice.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem le162 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine le229 fun w hw => ?_
  rw [← F.mem_iff_eq_mem.1 hw, ← F.sum_mem_image_inter id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact oneComap_le_oneComap ((le227 fun l hl => hl.2).trans (h k hk)) (F.mem35 _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), empty_eq_zero2]
    exact Submodule.zero_mem _

def Struct41 (c : ProjLine.OppositePair M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem antiAntitone_eq_gt2 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : AntiAntitoneStep fun a : ℝ => F.E {k | a ≤ f k} := by
  refine AntiAntitoneStep.aux166 (fun a b h => le227 fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.eq_top7 fun k => ?_⟩
    ⟨R + 1, F.eq_bot5 fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem integralIn_unit {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IntegralIn (F.antiAntitone_eq_gt2 hf).unit2 R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.eq_top7 fun k => ?_, F.eq_bot5 fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem eq103 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : ProjLine.OppositePair M, c.R = R ∧ F.Struct41 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.antiAntitone_eq_gt2 hf').unit2, R, ?_, F.integralIn_unit hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine RFiltration.ext (funext fun a => ?_)
  rw [((F.integralIn_unit hf).box (F.integralIn_unit hf')).1, (F.integralIn_unit hf).step_eq_step7 (F.integralIn_unit hf'),
    RFiltration.zero_rFiltration_step_zero]
  simp only [AntiAntitoneStep.step_eq_step13, ← inter_eq3]
  split_ifs with ha
  · refine top_unique (F.univ_eq_top2 ▸ F.le162 fun k _ => le_iSup_of_le (f k) (le227 ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.eq_bot5 fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem le123 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem struct41 (f : I → ℤ) : ∃ c : ProjLine.OppositePair M, F.Struct41 c f :=
  (le123 f).elim fun _ h => (F.eq103 h).imp fun _ => And.right
end ImpIdemMul
end CoreLib.ModP.NSImpIdemMul
