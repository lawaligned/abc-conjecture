module

public import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
public import Arithmetic.CoreLib.NSAntiAntitoneTop.AntiAntitoneTop
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRelAdd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

def SumPrimesOfReal (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace SumPrimesOfReal
variable {f g : Nat.Primes → ℝ≥0∞}

theorem trivObj : SumPrimesOfReal fun _ => 0 := by simp [SumPrimesOfReal]
theorem mono (hg : SumPrimesOfReal g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : SumPrimesOfReal f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : SumPrimesOfReal f) (hg : SumPrimesOfReal g) : SumPrimesOfReal fun ℓ => f ℓ + g ℓ := by
  simp only [SumPrimesOfReal, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem ne8 (hf : SumPrimesOfReal f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem summable_primes_eq_gt (hf : SumPrimesOfReal f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem summable_eq_gt_mul (hf : SumPrimesOfReal f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summable_primes_eq_gt.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end SumPrimesOfReal

namespace GlobalSystem
variable {A : GlobalSystem}

private theorem relIncl_fromCols_one_matrix (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.relInclOfMap ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (aux51 S S') =
      (A.pl ℓ).T.rel (A.inclOf ℓ (S ⊔ S')) (A.inclOf ℓ S ⊔ A.inclOf ℓ S') := by
  have : castMat ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [castMat]
  rw [relInclOfMap, this, A.fintypeSub2, LatticeSystem.Sub.oplus_map_fromCols_eq, LatticeSystem.Sub.oplus_map_fromCols_eq]
  simp only [LatticeSystem.Sub.map_one_matrix_eq]

variable (A) in
abbrev Pred20 := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toLatticeSystem.Sub Unit

instance : IsModularLattice A.Pred20 where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def eqGt17 (S : A.M.Sub Unit) : A.Pred20 := (S, fun ℓ => A.inclOf ℓ S)

namespace Pred20
def indic (a : A.Pred20) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.inclOf ℓ a.1) (a.2 ℓ)

structure And3 (a : A.Pred20) : Prop where
  word : A.Struct70 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.inclOf ℓ a.1
  fin : SumPrimesOfReal a.indic

variable {a b : A.Pred20}

theorem eqGt_indic_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (eqGt17 S).indic ℓ = 0 := (A.pl ℓ).T.rel2 le_rfl

theorem eqGt_and {S : A.M.Sub Unit} (h : A.Struct70 S) : (eqGt17 S).And3 :=
  ⟨h, fun _ => le_rfl, SumPrimesOfReal.trivObj.mono fun ℓ => (eqGt_indic_eq_zero S ℓ).le⟩

theorem indic_add_indic_eq (ha : a.And3) (hb : b.And3) (ℓ : Nat.Primes) :
    (a ⊔ b).indic ℓ + (a ⊓ b).indic ℓ =
      a.indic ℓ + b.indic ℓ + (A.pl ℓ).T.rel (A.inclOf ℓ (a.1 ⊔ b.1)) (A.inclOf ℓ a.1 ⊔ A.inclOf ℓ b.1) := by
  have hle : A.inclOf ℓ a.1 ⊔ A.inclOf ℓ b.1 ≤ A.inclOf ℓ (a.1 ⊔ b.1) := (A.inclOf ℓ).mono.le_map_sup _ _
  simp only [indic, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [inclOf_eq_inclOf3, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.rel_add_rel_eq_rel_add_rel (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : DegreeFn A)
include d

theorem sumPrimes_eq_gt_rel (ha : a.And3) (hb : b.And3) :
    SumPrimesOfReal fun ℓ => (A.pl ℓ).T.rel (A.inclOf ℓ (a.1 ⊔ b.1)) (A.inclOf ℓ a.1 ⊔ A.inclOf ℓ b.1) := by
  simp only [← relIncl_fromCols_one_matrix]
  exact d.summable _ _ (struct_aux2 ha.word hb.word)

theorem And3.aux20 (ha : a.And3) (hb : b.And3) : (a ⊔ b).And3 where
  word := struct42 ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.inclOf ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (sumPrimes_eq_gt_rel d ha hb)).mono fun ℓ =>
    le_self_add.trans (indic_add_indic_eq ha hb ℓ).le

theorem And3.aux41 (ha : a.And3) (hb : b.And3) : (a ⊓ b).And3 where
  word := struct43 ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (inclOf_eq_inclOf3 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (sumPrimes_eq_gt_rel d ha hb)).mono fun ℓ =>
    le_add_self.trans (indic_add_indic_eq ha hb ℓ).le

theorem sum_mul_indic_toReal (ha : a.And3) (hb : b.And3) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).indic ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).indic ℓ).toReal =
      ∑' ℓ, w ℓ * (a.indic ℓ).toReal + ∑' ℓ, w ℓ * (b.indic ℓ).toReal + ∑' ℓ, w ℓ * A.relInclOfToReal ℓ a.1 b.1 := by
  have hs := sumPrimes_eq_gt_rel d ha hb
  rw [← ((ha.aux20 d hb).fin.summable_eq_gt_mul hw).tsum_add ((ha.aux41 d hb).fin.summable_eq_gt_mul hw),
    ← (ha.fin.summable_eq_gt_mul hw).tsum_add (hb.fin.summable_eq_gt_mul hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_eq_gt_mul hw).add (hb.fin.summable_eq_gt_mul hw)).tsum_add (hs.summable_eq_gt_mul hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.aux20 d hb).fin.ne8 ℓ) ((ha.aux41 d hb).fin.ne8 ℓ),
    indic_add_indic_eq ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).ne8 ℓ) (hs.ne8 ℓ),
    ENNReal.toReal_add (ha.fin.ne8 ℓ) (hb.fin.ne8 ℓ), mul_add, mul_add]
  rfl
end Pred20

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem eqGt_bot_sub_unit : eqGt17 (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => inclOf_bot_eq_bot ℓ)

theorem monotone_eqGt_sub_unit : Monotone (eqGt17 : A.M.Sub Unit → A.Pred20) := fun _ _ h => ⟨h, fun ℓ => (A.inclOf ℓ).mono h⟩

theorem antiAntitone_eq_gt_eqGt (hY : NSAntiAntitoneTop.AntiAntitoneTop r Y) : NSAntiAntitoneTop.AntiAntitoneTop r fun j => eqGt17 (Y j) :=
  ⟨monotone_eqGt_sub_unit.comp_antitone hY.anti, fun j => monotone_eqGt_sub_unit (hY.top j), fun j hj => by rw [hY.bot j hj, eqGt_bot_sub_unit]⟩

def convEqGt (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.Pred20 :=
  NSAntiAntitoneTop.conv r (fun j => eqGt17 (Y j)) (fun j => eqGt17 (Z j)) i

theorem convEq_one_eq_conv (i : ℤ) : (convEqGt r Y Z i).1 = NSAntiAntitoneTop.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.Pred20 => a.1) (fun _ _ => rfl) rfl

theorem convEq_eq_icc_sub (i : ℤ) (ℓ : Nat.Primes) :
    (convEqGt r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.inclOf ℓ (Y j ⊓ Z (i - j)) := by
  simp only [inclOf_eq_inclOf3]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.Pred20 => a.2 ℓ) (fun _ _ => rfl) rfl

theorem convEq_and (d : DegreeFn A) (h : ∀ j, A.Struct70 (Y j) ∧ A.Struct70 (Z j)) (i : ℤ) : (convEqGt r Y Z i).And3 := by
  unfold convEqGt NSAntiAntitoneTop.conv
  exact Finset.sup_induction (eqGt_bot_sub_unit ▸ Pred20.eqGt_and struct_bot_sub2) (fun _ ha _ hb => Pred20.And3.aux20 d ha hb)
    fun j _ => (Pred20.eqGt_and (h j).1).aux41 d (Pred20.eqGt_and (h (i - j)).2)

theorem sum_mem_ioc_sub_add_sum_mem (d : DegreeFn A) (hY : NSAntiAntitoneTop.AntiAntitoneTop r Y) (eqGt5 : NSAntiAntitoneTop.AntiAntitoneTop r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.Struct70 (Y j) ∧ A.Struct70 (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.Struct70 S → A.Struct70 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.relInclOfToReal ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((convEqGt r Y Z i).indic ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NSAntiAntitoneTop.conv r Y Z i) := by
  have key := NSAntiAntitoneTop.sum_mem_ioc_sub_add_sub_pow (antiAntitone_eq_gt_eqGt hY) (antiAntitone_eq_gt_eqGt eqGt5) hq (congrArg eqGt17 h0) Pred20.And3
    (fun j => ⟨Pred20.eqGt_and (h j).1, Pred20.eqGt_and (h j).2⟩) (fun _ _ => Pred20.And3.aux20 d)
    (fun _ _ => Pred20.And3.aux41 d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.indic ℓ).toReal)
    (by rw [← eqGt_bot_sub_unit]; simp only [Pred20.eqGt_indic_eq_zero]; simpa [eqGt17] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := Pred20.sum_mul_indic_toReal d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [Pred20.eqGt_indic_eq_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← convEq_one_eq_conv]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convEqGt, eqGt17] at this ⊢; linarith)

end GlobalSystem
end CoreLib
