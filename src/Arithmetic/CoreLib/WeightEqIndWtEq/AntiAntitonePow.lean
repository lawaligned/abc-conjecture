module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.FintypeSubGt
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.WeightEqIndWtEq
open LatticeSystem LatticeSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def botEq (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev Pred60 : Type u := ∀ q, M.W ⧸ botEq P q

def fn19 (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → Pred60 P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjective2 : Function.Surjective (fn19 P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (botEq P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def univEqGtOneMap (A : ℕ → M.Sub ι) : Submodule R (ι → Pred60 P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (fn19 P ι)

theorem mem_univEq {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : fn19 P ι y ∈ univEqGtOneMap P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem actOn_pred_eq_gt (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    actOn (Pred60 P) t (fn19 P ι y) = fn19 P κ fun q => actOn M.W t (y q) := by
  funext k q
  simp only [actOn_eq_sum_smul, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (botEq P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem eq_iff_sub_mem_pow_one {y z : ℕ → ι → M.W} : fn19 P ι y = fn19 P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, mem_one_iff_eq_gt_mem]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem mem_univEq_iff_mem {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    fn19 P ι y ∈ univEqGtOneMap P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact mem_one_iff_exists_mem_one_exists.2 ⟨z q, hz q trivial, _, (eq_iff_sub_mem_pow_one P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => mem_one_iff_exists_mem_one_exists.1 (h q)
    refine ⟨a, fun q _ => ha q, ((eq_iff_sub_mem_pow_one P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem univEq_le_univEq_iff {A B : ℕ → M.Sub ι} : univEqGtOneMap P A ≤ univEqGtOneMap P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (mem_univEq_iff_mem P).1 (h (mem_univEq P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (mem_univEq_iff_mem P).2 fun q => h q (hy q trivial)

theorem univEq_eq_gt_pow (A : ℕ → M.Sub ι) : univEqGtOneMap P (fun q => A q ⊔ (P q).pow ι) = univEqGtOneMap P A :=
  le_antisymm ((univEq_le_univEq_iff P).2 fun _ => le_rfl) ((univEq_le_univEq_iff P).2 fun _ => le_sup_left.trans le_sup_left)

theorem univEq_eq_gt_bot : univEqGtOneMap P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.mem_bot_sub_one_iff_eq_zero.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem univEq_eq_gt_eq (A B : ℕ → M.Sub ι) : univEqGtOneMap P (fun q => A q ⊔ B q) = univEqGtOneMap P A ⊔ univEqGtOneMap P B := by
  refine le_antisymm ?_ (sup_le ((univEq_le_univEq_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((univEq_le_univEq_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => mem_one_iff_exists_mem_one_exists.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (mem_univEq P ha) (mem_univEq P hb)

theorem univEq_eq_gt_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    univEqGtOneMap P (fun q => (A q).map t) = (univEqGtOneMap P A).map (actOn (Pred60 P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => mem_map_one_iff_exists_mem_one.1 (hy q trivial)
    exact ⟨_, mem_univEq P ha, by rw [actOn_pred_eq_gt, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [actOn_pred_eq_gt]
    exact mem_univEq P fun q => ⟨_, hy q trivial, rfl⟩

structure AntiAntitonePow (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem AntiAntitonePow.eq_pow_eq (hA : AntiAntitonePow P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem AntiAntitonePow.aux41 (hA : AntiAntitonePow P A) (hB : AntiAntitonePow P B) : AntiAntitonePow P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem AntiAntitonePow.pullback (t : Matrix κ ι R) (hC : AntiAntitonePow P C) : AntiAntitonePow P fun q => (C q).pullback t :=
  ⟨fun _ _ h => aux293 t (hC.anti h), fun q => map_le_iff_le_pullback.1 ((pow_map_le_pow t _).trans (hC.ge q))⟩

theorem antiAntitone_eq_gt_pow (hP : Antitone P) (hA : Antitone A) : AntiAntitonePow P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (pow_le_pow6 (hP h)), fun _ => le_sup_right⟩

theorem univEq_eq_gt_eq_univEq (hA : AntiAntitonePow P A) (hB : AntiAntitonePow P B) :
    univEqGtOneMap P (fun q => A q ⊓ B q) = univEqGtOneMap P A ⊓ univEqGtOneMap P B := by
  ext x
  obtain ⟨y, rfl⟩ := surjective2 P x
  simp only [Submodule.mem_inf, mem_univEq_iff_mem, (hA.aux41 hB).eq_pow_eq, hA.eq_pow_eq, hB.eq_pow_eq, mem_one_iff_mem_one_and_mem, forall_and]

theorem univEq_eq_gt_pullback (t : Matrix κ ι R) (hC : AntiAntitonePow P C) :
    univEqGtOneMap P (fun q => (C q).pullback t) = (univEqGtOneMap P C).comap (actOn (Pred60 P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := surjective2 P x
  simp only [Submodule.mem_comap, actOn_pred_eq_gt, mem_univEq_iff_mem, (hC.pullback t).eq_pow_eq, hC.eq_pow_eq, mem_pullback_one_iff_actOn_mem_one]

variable (P) in
def absExistsImpSubAntitone (ι : Type) : Set (Submodule R (ι → Pred60 P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ univEqGtOneMap P A = S}

theorem antiAntitone_and_univEq_eq (hP : Antitone P) {S : Submodule R (ι → Pred60 P)} (h : S ∈ absExistsImpSubAntitone P ι) :
    ∃ A, AntiAntitonePow P A ∧ univEqGtOneMap P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, antiAntitone_eq_gt_pow hP hA, univEq_eq_gt_pow P A⟩

theorem botMem (hP : Antitone P) : Bot_memFintypeBot R (Pred60 P) (absExistsImpSubAntitone P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, univEq_eq_gt_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := antiAntitone_and_univEq_eq hP hS
    obtain ⟨B, hB, rfl⟩ := antiAntitone_and_univEq_eq hP hT
    exact ⟨_, (hA.aux41 hB).anti, univEq_eq_gt_eq_univEq hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, univEq_eq_gt_eq P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => map_le_map2 t (hA h), univEq_eq_gt_map P t A⟩
  fintypeMatrixMemImpComap t _ hT := by
    obtain ⟨B, hB, rfl⟩ := antiAntitone_and_univEq_eq hP hT
    exact ⟨_, (hB.pullback t).anti, univEq_eq_gt_pullback t hB⟩

abbrev eqGtEq6 (hP : Antitone P) : LatticeSystem.{u} R := LatticeSystem.ofData (Pred60 P) (absExistsImpSubAntitone P) (botMem hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (eqGtEq6 hP).Sub ι := ⟨univEqGtOneMap P A, A, hA, rfl⟩

def tow (S : (eqGtEq6 hP).Sub ι) : ℕ → M.Sub ι := (antiAntitone_and_univEq_eq hP S.2).choose

theorem antiAntitone_tow (S : (eqGtEq6 hP).Sub ι) : AntiAntitonePow P (tow hP S) := (antiAntitone_and_univEq_eq hP S.2).choose_spec.1

theorem univEq_tow_eq_one (S : (eqGtEq6 hP).Sub ι) : univEqGtOneMap P (tow hP S) = S.1 := (antiAntitone_and_univEq_eq hP S.2).choose_spec.2

theorem tow_eq_pow {S : (eqGtEq6 hP).Sub ι} (h : univEqGtOneMap P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← univEq_tow_eq_one] at h
  refine le_antisymm ((univEq_le_univEq_iff P).1 h.ge q) (sup_le ?_ ((antiAntitone_tow hP S).ge q))
  exact ((univEq_le_univEq_iff P).1 h.le q).trans ((antiAntitone_tow hP S).eq_pow_eq q).le

theorem tow_le_tow {S T : (eqGtEq6 hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : univEqGtOneMap P (tow hP S) ≤ univEqGtOneMap P (tow hP T) := by rwa [univEq_tow_eq_one, univEq_tow_eq_one]
  exact ((univEq_le_univEq_iff P).1 h' q).trans ((antiAntitone_tow hP T).eq_pow_eq q).le

theorem tow_eq_tow (S T : (eqGtEq6 hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := antiAntitone_tow hP S
  have hT := antiAntitone_tow hP T
  rw [tow_eq_pow hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [univEq_eq_gt_eq_univEq hS hT, univEq_tow_eq_one, univEq_tow_eq_one]; rfl),
    (hS.aux41 hT).eq_pow_eq]

theorem tow_pullback_eq_tow (t : Matrix κ ι R) (T : (eqGtEq6 hP).Sub κ) (q : ℕ) :
    tow hP (T.pullback t) q = (tow hP T q).pullback t := by
  have hT := antiAntitone_tow hP T
  rw [tow_eq_pow hP (A := fun q => (tow hP T q).pullback t) (by rw [univEq_eq_gt_pullback t hT, univEq_tow_eq_one]; rfl),
    (hT.pullback t).eq_pow_eq]

theorem tow_map_eq_tow (t : Matrix κ ι R) (S : (eqGtEq6 hP).Sub ι) (T : (eqGtEq6 hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_eq_pow hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [univEq_eq_gt_eq, univEq_eq_gt_map, univEq_tow_eq_one, univEq_tow_eq_one]; rfl), sup_assoc, (antiAntitone_tow hP T).eq_pow_eq]

end CoreLib.WeightEqIndWtEq
