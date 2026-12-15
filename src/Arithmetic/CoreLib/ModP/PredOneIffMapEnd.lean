module

public import Arithmetic.CoreLib.ModP.SumMemTheorem
public import Arithmetic.CoreLib.ModP.DistGeZeroPow

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem pred_oneComap_oneComap {S : M.Sub Unit} {u : Module.End K M.W} : S.Pred u ↔ ∀ w ∈ oneComapEqGt S, u w ∈ oneComapEqGt S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem pred_one_iff_mapEnd {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} : S.Pred u.1 ↔ S.mapEnd u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem mem_oneComap_iff_eq {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ oneComapEqGt P ↔ q w = w)
    (hq : ∀ w, q w ∈ oneComapEqGt P) (h : IsCompl P N) (hN : N.Pred q) (w : M.W) : w ∈ oneComapEqGt N ↔ q w = 0 := by
  have zero : ∀ w ∈ oneComapEqGt N, q w = 0 := fun w hw => mem_bot_sub_unit_oneComap_iff_eq.1 (h.inf_eq_bot ▸ ⟨hq w, pred_oneComap_oneComap.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, fn94, rfl⟩ := mem_oneComap_iff_exists_mem_oneComap_exists.1 (h.sup_eq_top ▸ mem_top_sub_unit_oneComap w)
  rw [map_add, zero v fn94, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem commute2 {P N : M.Sub Unit} {q u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hq : q * q = q)
    (hP : ∀ w, w ∈ oneComapEqGt P ↔ q.1 w = w) (hN : ∀ w, w ∈ oneComapEqGt N ↔ q.1 w = 0) (h : P.Pred u.1) (h' : N.Pred u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (pred_oneComap_oneComap.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (pred_oneComap_oneComap.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem isCompl_step_sub2 (c : ProjLine.OppositePair M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.step_eq_step7 c.integralIn2
  rw [c.opposite2] at box
  constructor
  · have := box 1
    rw [RFiltration.zero_rFiltration_step_zero, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [RFiltration.zero_rFiltration_step_zero, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace ImpIdemMul
theorem struct15 (F : ImpIdemMul M I) {c : ProjLine.OppositePair M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).Pred (F.p A)) : F.Struct41 c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.integralIn2.1]
    have h := isCompl_step_sub2 c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := mem_oneComap_iff_eq (fun _ => F.mem_iff_eq_mem) (F.mem35 _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (le229 fun w hw => mem_oneComap (F.mem_iff_eq_mem.2 (F.univ_eq w)) ((e w).1 hw) (by tiles))
      (le229 fun w hw => (e w).2 (eq_zero43 hw (by tiles)))
theorem eq_abs_mem (F : ImpIdemMul M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.Pred51 m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (le229 fun w hw => ?_) (F.le162 fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.univ_eq w, ← F.sum_mem_image_inter m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ oneComapEqGt (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.mem35 _ w⟩
    rw [h, ← inter_eq3] at this
    exact oneComap_le_oneComap (le227 fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (le227 (Set.singleton_subset_iff.2 hk)) (le227 (Set.singleton_subset_iff.2 rfl))
theorem pred13 (F : ImpIdemMul M I) {S : M.Sub Unit} (h : ∀ k, S.Pred (F.pr k).1) (A : Set I) : S.Pred (F.p A) := by
  refine pred_oneComap_oneComap.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [pred_oneComap_oneComap.1 (h k) w hw, Submodule.zero_mem _]
theorem eq176 (F : ImpIdemMul M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def aux5 (F : ImpIdemMul M I) (G : ImpIdemMul M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : ImpIdemMul M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  neImpImp q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.neImpImp _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.neImpImp _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem aux_abs_one_mem (F : ImpIdemMul M I) (G : ImpIdemMul M J) (h) (A : Set I) : (F.aux5 G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, aux5, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem aux_abs_mem_eq (F : ImpIdemMul M I) (G : ImpIdemMul M J) (h) (B : Set J) : (F.aux5 G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, aux5, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def eqSubAdd (Q : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    ImpIdemMul M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  neImpImp i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem eqSub_mul_abs_le (Q : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (eqSubAdd Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, eqSubAdd, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end ImpIdemMul

theorem aux448 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : RFiltration.Opposite α α') (t : ℝ) :
    ∃ (q : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (y : M.F), q * q = q ∧ (∀ w, w ∈ oneComapEqGt (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ oneComapEqGt (y.step 0) ↔ q.1 w = 0) ∧ RFiltration.Pred64 α α' y ∧
      (∀ u u', RFiltration.Opposite u u' → RFiltration.Pred64 u u' α → RFiltration.Pred64 u u' α' → RFiltration.Pred64 u u' y) ∧
      ∀ x, RFiltration.Pred64 α α' x → ∀ b, (x.step b).Pred q.1 := by
  let c := mulPowDefOppositePairSub p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.mul_eq_and_eq
  have st : ∀ x, RFiltration.Pred64 α α' x → ∀ b, (x.step b).Pred (π 1).1 := fun x hx b =>
    pred_one_iff_mapEnd.2 ((keep _).1 (pred_mulPow h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (aux489 h (ge_zero_pow_inv p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [mulPow_eq_mul_pow_ge_zero_pow, fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.integralIn2.2.1
  have hP : ∀ w, w ∈ oneComapEqGt (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← mem_oneComap_mapEnd_top (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := isCompl_step_sub2 c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, mem_oneComap_iff_eq hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (pred_mulPow_and_pred_mulPow h 0 (1 - t) 1).2 0), (pred_mulPow_and_pred_mulPow h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (pred_mulPow_and_pred h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure Struct7 (e : ProjLine.OppositePair M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends ImpIdemMul M I where
  m : I → ℤ
  a : I → ℝ
  absLe : ∀ k, |m k| ≤ e.R
  memIccSub : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  eq79 : ∀ k, toImpIdemMul.E {l | m l = m k} = fn256 e (m k)
  pred5 : ∀ n S, RFiltration.Pred37 e.z e.z' S → S.mapEnd (toImpIdemMul.P {l | m l = n}) ≤ S
  le : ∀ s, toImpIdemMul.E {k | s ≤ a k} ≤ (α.aux11 ϱ).step s
  good : ∀ t ∈ Γ, toImpIdemMul.E {k | t ≤ a k} = (α.aux11 ϱ).step t
  predPred : ∀ x : M.F, RFiltration.Pred64 e.z e.z' x → RFiltration.Pred64 α α' x → ∀ t A, (x.step t).Pred (toImpIdemMul.p A)

theorem pred_one_of_exists_impIdem (e : ProjLine.OppositePair M) : ∃ F : ImpIdemMul M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = fn256 e k) ∧ ∀ k S, RFiltration.Pred37 e.z e.z' S → S.Pred (F.pr k).1 := by
  obtain ⟨π, idem, neImpImp, sum, im, -, -, keep⟩ := e.mul_eq_and_eq
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => neImpImp k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => pred_one_iff_mapEnd.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [ImpIdemMul.E, ImpIdemMul.eq176]; exact im k

theorem aux399 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : RFiltration.Opposite α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ t, LatticeSystem.Sub.mapEnd (q t) ⊤ = (α.aux11 ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, RFiltration.Pred64 α α' x → ∀ t b, (x.step b).Pred (q t).1) ∧
      ∀ (e : ProjLine.OppositePair M) (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'), RFiltration.Pred64 e.z e.z' α → RFiltration.Pred64 e.z e.z' α' →
        (∀ S, RFiltration.Pred37 e.z e.z' S → S.Pred u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using aux448 p h
  have self : RFiltration.Pred64 α α' α := (h.eq_pred_iff α).2 (struct50 h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    commute2 (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (oneComap_le_oneComap (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have one_sub_mul_one := (mul' t t le_rfl).1
    refine LatticeSystem.Sub.ext fun x => (mem_oneComap_mapEnd_top one_sub_mul_one (w := x ())).trans ?_
    simp only [q', RFiltration.aux_step_eq_le, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans mem_bot_sub_unit_oneComap_iff_eq.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, commute2 (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.opposite2 h₁ h₂ 0)), Commute.zero_right u]

theorem mem_icc_sub_and {q : ℝ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {ϱ : ℝ} (h6 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : ImpIdemMul M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self h6)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have h8 : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have h9 : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have h10 : Q 0 = 1 := (h8 ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have h11 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [h8 ⟨i, hi⟩, h8 ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (h8 _).symm
      · rw [h9 j hj, h9 (max i j) (by omega), mul_zero]
    · rw [h9 i hi, h9 (max i j) (by omega), zero_mul]
  refine ⟨_, ImpIdemMul.eqSubAdd Q T.card h10 (h9 _ (lt_irrefl _)) h11, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [ImpIdemMul.eqSub_mul_abs_le, h8]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (h8 i) (h8 ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (h8 i) (h9 _ hi)).trans (sub_zero _))⟩

theorem aux178 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : RFiltration.Opposite α α') (ϱ : ℕ) (e : ProjLine.OppositePair M)
    (h₁ : RFiltration.Pred64 e.z e.z' α) (h₂ : RFiltration.Pred64 e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Struct7 e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := pred_one_of_exists_impIdem e
  obtain ⟨q, im, one, mul, st, comm⟩ := aux399 p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := mem_icc_sub_and ϱ.cast_nonneg one mul hΓ
  have h6 : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.aux_abs_one_mem G h6
  have right := F.aux_abs_mem_eq G h6
  have pr : ∀ k, (F.aux5 G h6).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.aux5 G h6 = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.aux11 ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.pred13 fun k => ?_⟩⟩⟩
  · rw [← hF, ImpIdemMul.E, ImpIdemMul.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.pred13 (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [ImpIdemMul.p, ← left] at this
    exact pred_one_iff_mapEnd.1 this
  · refine H.le162 fun k hk => le_trans (ImpIdemMul.le227 ?_) ((cut k.2).le.trans ((α.aux11 ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [RFiltration.aux_step_eq_le, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.eq_top7 fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.eq_bot5 fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ oneComapEqGt (x.step b), (q s).1 w ∈ oneComapEqGt (x.step b) := fun s => pred_oneComap_oneComap.1 (st x hx' s b)
    refine pred_oneComap_oneComap.2 fun w hw => pr k ▸ pred_oneComap_oneComap.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end CoreLib.ModP.NSImpIdemMul
