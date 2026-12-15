module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn
public import Arithmetic.CoreLib.NSBotEqZero.WindowEqShiftSub
import Arithmetic.CoreLib.Lemmas

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.NSBotEqZero2
open LatticeSystem LatticeSystem.Sub
variable (A : GlobalSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem pullback_smul_one_matrix [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toLatticeSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ pullback (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.field52 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((powerOf_le_powerOf_iff_le (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.fn87 ℓ _ hK q hq, powerOf_bot_sub_eq_bot]
  exact map_le_iff_le.2 inf_le_right
theorem pullback_bot_eq_bot {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toLatticeSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ pullback t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := ne_zero_and_mul_eq_smul_one ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (pullback_smul_one_matrix A ℓ hq hX).le)
  rw [← e, ← pullback_eq_pullback_mul]
  exact aux293 t bot_le
theorem rel_map_eq_rel {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toLatticeSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_eq_rel2 t (pullback_bot_eq_bot A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem injective_mulVec {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem rel_pow_map_eq_rel_pow_map {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toLatticeSystem.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (map_le_map2 p h) (pow_map_le_pow p _),
    rel_map_eq_rel A ℓ (injective_mulVec hp) (mem54 _) hY]
theorem rel_pow_unit_pow {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.fn87 ℓ _ (mem54 _) q hq, rel_pow_window_eq _ (Nat.cast_nonneg _)]
  simp
theorem pow_map_diagonal_update {R : Type} [CommRing R] {M : LatticeSystem.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).pullback (eqOneZeroTheoremCommRing R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      actOn M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [actOn_eq_sum_smul, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (pow_map_le_pow _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, mem_one_iff_eq_gt_mem.2 fun _ => mem_one_iff_eq_gt_mem.1 hx i, ?_⟩
    funext u
    simp [smul_eq_smul40, actOn_one_matrix_eq2, actOn_eqOne_eq_gt, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), mem_one_iff_eq_gt_mem.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using mem_one_iff_eq_gt_mem.1 hz ()
      · simpa [hk] using mem_one_iff_eq_gt_mem.1 hy k
    · have := congrFun e ()
      simp only [smul_eq_smul40, actOn_one_matrix_eq2, actOn_eqOne_eq_gt, Pi.smul_apply] at this
      simp [hact, this]
theorem rel_pow_map_eq {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← map_eq_map_mul, rel_pow_map_eq_rel_pow_map A ℓ ha ((A.pl ℓ).T.fintypeMatrixMemMapMem b _ (mem54 _)) (pow_map_le_pow b _)]
  refine aux86 (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.map_one_matrix_eq, LatticeSystemRelFintypeSubImp.rel_eq_zero2]
  · have hsplit : eqOneZeroTheoremCommRing ℤ (fun _ : Unit => i) * (eqOneZeroTheoremCommRing ℤ fun _ : Unit => i).transpose = 1 :=
      eqOne_mul_eqOne_transpose (Function.injective_of_subsingleton _)
    rw [pow_map_diagonal_update, LatticeSystemRelFintypeSubImp.fintypeSubRelEqRel, ← LatticeSystemRelFintypeSubImp.rel_map_eq_rel_pullback, pow_map_eq_pow2 hsplit, rel_pow_unit_pow A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [pow_map_eq_pow2 hinv, LatticeSystemRelFintypeSubImp.rel_eq_zero2, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end CoreLib.NSBotEqZero2
