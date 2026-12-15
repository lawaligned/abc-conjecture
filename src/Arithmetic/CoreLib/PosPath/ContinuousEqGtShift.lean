module

public import Arithmetic.CoreLib.PosPath.DistShiftPowEq
public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib
namespace PosPath
open ShiftLattice ModularVal
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem zero_le63 (F G : PosPath L) (r : ℝ) : 0 ≤ fn87 F G r := zero_le_rel ..

theorem antitone8 (F G : PosPath L) : Antitone (fn87 F G) := fun _ _ h => rel_le_rel3 _ (G.monotone_eq_gt_shift2 h)

theorem dist_pow_eq_integral_pow (F G : PosPath L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (fn87 F G r + fn87 G F r) := by
  rw [dist_eq_sqrt_mul_integral_ioi_zero, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (zero_le63 ..) (zero_le63 ..))

theorem monotone_eq_gt_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a) :
    Monotone fun s => ShiftLattice.shift s a := fun s t h => by
  have := (ShiftLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrableOn_eq_gt_rel (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftLattice.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (ShiftLattice.shift r a) := fun _ _ h => rel_le_rel3 _ (monotone_eq_gt_shift ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (zero_le_rel ..)]; exact h r)

theorem le_shift (F G : PosPath L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ ShiftLattice.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem le_shift2 (F G : PosPath L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ ShiftLattice.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def aux41 (F G : PosPath L) : PosPath L where
  pt := F.pt ⊓ G.pt
  chain := le_shift F G
  field160 := integrableOn_eq_gt_rel _ zeroLeImpBaseLe F.field160 fun _ => rel_le_rel7 inf_le_left _
  field158 := integrableOn_eq_gt_rel _ (le_shift F G) (F.field158.add G.field158) fun _ => by
    rw [OrderIso.map_inf]; exact rel_le_rel_add_rel4 ..

def aux20 (F G : PosPath L) : PosPath L where
  pt := F.pt ⊔ G.pt
  chain := le_shift2 F G
  field160 := integrableOn_eq_gt_rel _ zeroLeImpBaseLe (F.field160.add G.field160) fun _ => rel_le_rel_add4 ..
  field158 := integrableOn_eq_gt_rel _ (le_shift2 F G) F.field158 fun r =>
    rel_le_rel3 _ ((ShiftLattice.shift r).monotone le_sup_left)

@[simp] theorem aux_eq6 (F G : PosPath L) : (F.aux41 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem aux_eq5 (F G : PosPath L) : (F.aux20 G).pt = F.pt ⊔ G.pt := rfl

theorem dist_aux_pow_add (H A B : PosPath L) :
    dist H (A.aux20 B) ^ 2 + dist H (A.aux41 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : PosPath L, IntegrableOn (fun r => fn87 H C r + fn87 C H r) (Ioi 0) :=
    fun C => (integrableOn_ioi_zero3 H C).add (integrableOn_ioi_zero3 C H)
  simp only [dist_pow_eq_integral_pow, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := add_le_add9 H.pt (ShiftLattice.shift r A.pt) (ShiftLattice.shift r B.pt)
  have h₂ := add_le_add9 (ShiftLattice.shift r H.pt) A.pt B.pt
  have h₃ := modular A.pt B.pt
  simp only [inf_comm (ShiftLattice.shift r H.pt)] at h₂
  simp only [fn87, rel, aux_eq5, aux_eq6, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem rel_shift_le_abs (F : PosPath L) (s t : ℝ) :
    rel (ShiftLattice.shift s F.pt) (ShiftLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [rel2 (F.monotone_eq_gt_shift2 h)]; exact mul_nonneg (abs_nonneg _) zero_le56
  · rw [rel, inf_eq_right.2 (F.monotone_eq_gt_shift2 h), shiftEqAdd, shiftEqAdd, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem dist_shift_aux_shift (F G : PosPath L) (s t : ℝ) :
    dist ((F.shift s).aux41 G) ((F.shift t).aux41 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).aux41 G).pt ≤ ShiftLattice.shift |s - t| ((F.shift t).aux41 G).pt := fun s t => by
    simp only [aux_eq6, shift_eq2, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.monotone_eq_gt_shift2 (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact dist_le_mul_sqrt_rank (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem continuous_eq_gt_shift (F G : PosPath L) : Continuous fun s => (F.shift s).aux41 G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact dist_shift_aux_shift F G s t).continuous

theorem tendsto_eq_gt_shift (F G : PosPath L) : Tendsto (fun s => (F.shift s).aux41 G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).aux41 G) G ^ 2 = 2 * ∫ r in Ioi s, fn87 G F r := fun s => by
    have e : EqOn (fun r => fn87 ((F.shift s).aux41 G) G r + fn87 G ((F.shift s).aux41 G) r) (fun r => fn87 G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [fn87, aux_eq6, shift_eq2, OrderIso.map_inf, ← shift_add]
      rw [rel2 (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (fn87 G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [dist_pow_eq_integral_pow, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := fn87 G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end PosPath
end CoreLib
