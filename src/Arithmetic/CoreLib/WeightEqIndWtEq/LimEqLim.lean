module

public import Arithmetic.CoreLib.WeightEqIndWtEq.AntiAntitonePow
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.WeightEqIndWtEq
open LatticeSystem LatticeSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : LatticeSystemRelFintypeSubImp.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iInf_eq_iInf {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def fn115 (A B : ℕ → M.toLatticeSystem.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toLatticeSystem.Sub ι}

theorem eq_zero54 (h : ∀ q, ∃ q', A q' ≤ B q) : fn115 M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel2 hq).le)

theorem eq475 {A' B' : ℕ → M.toLatticeSystem.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : fn115 M A B = fn115 M A' B' :=
  iSup_congr fun q => iInf_eq_iInf (fun _ _ h => M.rel_le_rel7 (hA h) _)
    (fun _ _ h => M.rel_le_rel7 (hA' h) _) q (h q)

theorem le_add6 (A B C : ℕ → M.toLatticeSystem.Sub ι) : fn115 M A C ≤ fn115 M A B + fn115 M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.rel_le_rel_add_rel _ _ _)

theorem eq_add3 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : fn115 M A C = fn115 M A B + fn115 M B C := by
  refine le_antisymm (le_add6 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.rel_le_rel3 _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.rel_le_rel3 _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.rel_le_rel7 (hA (le_max_right q n)) _))
  rw [← M.rel_eq_rel8 (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.fintypeSubRelEqRel]
  exact add_le_add (M.rel_le_rel7 le_sup_left _)
    (M.rel_le_rel7 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toLatticeSystem.Sub Unit} (hP : Antitone P)

theorem fintypeSub_eq_gt : FintypeSubLe (eqGtEq6 hP) fun S T => fn115 M (tow hP S) (tow hP T) where
  rel2 h := eq_zero54 fun q => ⟨q, tow_le_tow hP h q⟩
  fintypeSubRelEqRel S T := eq475 (antiAntitone_tow hP S).anti (antiAntitone_tow hP S).anti fun q q' h => by
    rw [tow_eq_tow]
    exact M.rel_eq_rel9 (by rw [← inf_assoc, inf_eq_left.2 ((antiAntitone_tow hP S).anti h)])
  rel_add {_ _ S T U} h h' := eq_add3 (antiAntitone_tow hP S).anti (antiAntitone_tow hP T).anti (antiAntitone_tow hP U).anti
    (tow_le_tow hP h) (tow_le_tow hP h')
  rel_map t S T := eq475 (antiAntitone_tow hP _).anti (antiAntitone_tow hP S).anti fun q q' h => by
    rw [tow_map_eq_tow, tow_pullback_eq_tow, sup_comm, M.rel_eq_rel6 ((antiAntitone_tow hP T).anti h), M.rel_map_eq_rel_pullback]

variable (M P) in
structure Struct41 where
  N : LatticeSystemStrictFintypeSubRel.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toLatticeSystem.Sub ι) → N.toLatticeSystem.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toLatticeSystem.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = fn115 M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toLatticeSystem.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toLatticeSystem.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toLatticeSystem.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toLatticeSystem.Sub ι}, AntiAntitonePow P A → AntiAntitonePow P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toLatticeSystem.Sub κ}, AntiAntitonePow P B →
    lim (fun q => (B q).pullback t) = (lim B).pullback t

open Classical in
def mk' (A : ℕ → M.toLatticeSystem.Sub ι) : (eqGtEq6 hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem mk'_one_eq_univEq (hA : Antitone A) : (mk' hP A).1 = univEqGtOneMap P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem eq103 : Nonempty (Struct41 M P) := by
  obtain ⟨N, φ, hφ⟩ := (LatticeSystemRelFintypeSubImp.ofData _ _ (fintypeSub_eq_gt hP)).app3
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (eq475 (antiAntitone_tow hP _).anti hA fun q q' h => ?_)
    rw [tow_eq_pow hP (mk'_one_eq_univEq hP hA).symm, tow_eq_pow hP (mk'_one_eq_univEq hP hB).symm, sup_comm,
      M.rel_eq_rel6 ((pow_le_pow6 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.appBotEqBot]
    exact congrArg _ (Subtype.ext ((mk'_one_eq_univEq hP antitone_const).trans (univEq_eq_gt_bot P)))
  · intro ι _ A B hA hB
    rw [← φ.appEqApp2]
    refine congrArg _ (Subtype.ext ?_)
    rw [one_eq_one5, mk'_one_eq_univEq hP hA, mk'_one_eq_univEq hP hB, ← univEq_eq_gt_eq]
    exact mk'_one_eq_univEq hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.fintypeMatrix2]
    refine congrArg _ (Subtype.ext ?_)
    rw [map_one_eq_one, mk'_one_eq_univEq hP hA, mk'_one_eq_univEq hP fun _ _ h => map_le_map2 t (hA h), univEq_eq_gt_map]
  · intro ι _ A B hA hB
    rw [← φ.app_eq_app]
    refine congrArg _ (Subtype.ext ?_)
    rw [one_eq_one3, mk'_one_eq_univEq hP hA.anti, mk'_one_eq_univEq hP hB.anti, mk'_one_eq_univEq hP (hA.aux41 hB).anti, univEq_eq_gt_eq_univEq hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.fintypeMatrix3]
    refine congrArg _ (Subtype.ext ?_)
    rw [pullback_one_eq_one, mk'_one_eq_univEq hP hB.anti, mk'_one_eq_univEq hP (hB.pullback t).anti, univEq_eq_gt_pullback t hB]

namespace Struct41
variable (r : Struct41 M P)

theorem aux142 (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_eq_gt_rel_pow_atTop_zero (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel2 h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.rel_le_rel7 (hA h) _

theorem lim_le_lim (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (eq_zero54 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_lim hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_eq_lim (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.lim_le_lim hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.lim_le_lim hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem eq_pow_eq (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_lim (antiAntitone_eq_gt_pow hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (antiAntitone_eq_gt_pow hP hA).anti fun _ => le_sup_left)
end Struct41

end CoreLib.WeightEqIndWtEq
