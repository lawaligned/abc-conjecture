module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx
public import Arithmetic.CoreLib.NSAlongEqGt.ContinuousIntegralMax
import Arithmetic.CoreLib.GaussianRealRealIciEq

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace CoreLib.NSAlongEqGt
open MetricCone Convexity
set_option warn.classDefReducibility false

section Struct13
variable {N : Type} [Alphabet N] {Q : VarPath N → Prop} {f : ImpImpImpStructure N} {x x' : VarPath N}

theorem paired_andAnd (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (ImpImp4.paired x x' ϑ).AndAnd Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩

theorem paired_eq_add_paired (h : Struct52 Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (ImpImp4.paired x x' ϑ) = ϑ + f (ImpImp4.paired x' x (-ϑ)) := by
  have le : ∀ {x x' : VarPath N}, Q x → Q x' → ∀ ϑ, f (ImpImp4.paired x x' ϑ) ≤ ϑ + f (ImpImp4.paired x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have fn94 := paired_andAnd hx' hx (-ϑ)
      have raise := h.raise _ ϑ fn94
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨fn94.1, fn94.2⟩ (paired_andAnd hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [ImpImp4.paired, ImpImp4.defRescaleByImpImp]
      · rintro (_ | _) (_ | _) <;> simp [ImpImp4.paired, ImpImp4.defRescaleByImpImp]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def field32 (ϑ : ℝ) : ℝ := (f (ImpImp4.paired x x' ϑ) - ϑ) + (f (ImpImp4.paired x' x ϑ) - ϑ)

theorem field_eq_field4 : field32 f x x' = field32 f x' x := funext fun _ => add_comm _ _

theorem field_move_eq_field (h : Struct52 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (Sample N)} (hg : IsRenaming g) :
    field32 f (x.move g) (x'.move g) = field32 f x x' := by
  have e : ∀ {x x' : VarPath N}, Q x → Q x' → ∀ ϑ, f (ImpImp4.paired (x.move g) (x'.move g) ϑ) = f (ImpImp4.paired x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (paired_andAnd hx hx' ϑ) hg]
      simp only [ImpImp4.paired, ImpImp4.eqGtDefDefRescaleImpImp, apply_ite (VarPath.move g)]
  funext ϑ
  rw [field32, e hx hx', e hx' hx, field32]

theorem field_add_eq_field (h : Struct52 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.Tame I) (hI' : x'.Tame I)
    {w : VarPath N} (hw : Q w) (hw' : w.Tame I') (hd : Disjoint I I') : field32 f (x.add w) (x'.add w) = field32 f x x' := by
  have e : ∀ {x x' : VarPath N}, Q x → Q x' → x.Tame I → x'.Tame I → ∀ ϑ,
      f (ImpImp4.paired (x.add w) (x'.add w) ϑ) = f (ImpImp4.paired x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (paired_andAnd hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [ImpImp4.paired, ImpImp4.eqGtDefDefRescaleImpImp, apply_ite fun y : VarPath N => y.add w]
  funext ϑ
  rw [field32, e hx hx' hI hI', e hx' hx hI' hI, field32]

variable [DecidableEq N]

theorem eq_sub (R : Closed2VarPathImp Q f) (h : Struct52 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : PosPath.fn87 n n' ϑ = f (ImpImp4.paired x x' ϑ) - ϑ := by
  have shift : (ShiftLattice.shift ϑ n'.pt).1 = R.T.powerOf (-ϑ) n'.pt.1 := by
    rw [R.T.fintypePowerOfOne, neg_neg]
    rfl
  have idx := Closed2.eq_sub4 n.pt.2 (n.pt ⊓ ShiftLattice.shift ϑ n'.pt).2
  rw [Closed2.fn248, Sublattice.coe_inf, R.T.fintypeSubRelEqRel, R.T.rel2 inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.rel_eq_eq hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem field_eq_gt_add (R : Closed2VarPathImp Q f) (h : Struct52 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : field32 f x x' = fun ϑ => PosPath.fn87 n n' ϑ + PosPath.fn87 n' n ϑ :=
  funext fun ϑ => by rw [eq_sub R h hx hx' hn hn', eq_sub R h hx' hx hn' hn, field32]
end Struct13

section ZeroLtZero
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G : PosPath L)
theorem zero_le63 (r : ℝ) : 0 ≤ PosPath.fn87 F G r := ModularVal.zero_le_rel _ _
theorem antitone8 : Antitone (PosPath.fn87 F G) := fun _ _ h => ModularVal.rel_le_rel3 _ (G.monotone_eq_gt_shift2 h)
theorem dist_pow_eq_mul2 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (PosPath.fn87 F G r + PosPath.fn87 G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (zero_le63 F G r) (zero_le63 G F r)))
end ZeroLtZero

section Cube
variable {q : ℕ} {I : Finset CoordIdx} {x : Bool → VarPath CoordIdx}

variable (x) in
def eqGt23 (A : Finset (Fin q)) (s : Fin q → Bool) : VarPath CoordIdx := VarPath.aux16 A fun i => (x (s i)).fn175 i

variable (I) in
def fn211 (A : Finset (Fin q)) : Finset CoordIdx := A.biUnion fun i => I.image (CoordIdx.eqEq i)

private theorem disjoint_image_eqEq_image_eqEq {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (CoordIdx.eqEq i)) (I.image (CoordIdx.eqEq j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (CoordIdx.eq_and_eq6 e).1).symm

theorem disjoint_image_eqEq {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (CoordIdx.eqEq i)) (fn211 I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjoint_image_eqEq_image_eqEq fun e => h (e ▸ hj)

theorem eqGt_insert_eq_add (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    eqGt23 x (insert i A) s = ((x (s i)).fn175 i).add (eqGt23 x A s) := VarPath.aux_insert_eq_add A i _

theorem eqGt_update_eq_eqGt {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    eqGt23 x A (Function.update s i b) = eqGt23 x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).fn175 j t = (x (s j)).fn175 j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [eqGt23, VarPath.aux16, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).Tame I)
include hx

theorem eqGt_tame (A : Finset (Fin q)) (s : Fin q → Bool) : (eqGt23 x A s).Tame (fn211 I A) :=
  VarPath.aux_tame_biUnion A _ _ (fun _ _ => (hx _).fn175 _) fun _ _ _ _ => disjoint_image_eqEq_image_eqEq

variable {f : ImpImpImpStructure CoordIdx} (h : Struct52 VarPath.IsTame f)
include h

theorem field_eq_field_true (c : ℕ) (b : Bool) : field32 f ((x b).fn175 c) ((x !b).fn175 c) = field32 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := eq_move_one c I
  rw [hg _ (hx _), hg _ (hx _), field_move_eq_field h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [field_eq_field4, rfl]

theorem field_eqGt_univ_eqGt (s : Fin q → Bool) (i : Fin q) :
    field32 f (eqGt23 x Finset.univ s) (eqGt23 x Finset.univ (Function.update s i !s i)) = field32 f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), eqGt_insert_eq_add, eqGt_insert_eq_add, eqGt_update_eq_eqGt out, Function.update_self,
    field_add_eq_field h ⟨_, (hx _).fn175 _⟩ ⟨_, (hx _).fn175 _⟩ ((hx _).fn175 _) ((hx _).fn175 _) ⟨_, eqGt_tame hx _ s⟩
      (eqGt_tame hx _ s) (disjoint_image_eqEq out), field_eq_field_true hx h]
end Cube

section Zero
variable (Z : Full) {x x' : VarPath CoordIdx}

theorem paired_eq_add_integralMax (hx : x.IsTame) (hx' : x'.IsTame) (ϑ : ℝ) :
    Z.J (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : RFiltration.joint (Z.F x) (Z.F x') = gaussianRealZeroOneProdGaussianReal p q r :=
    RFiltration.joint_eq _ _ fun a b => (gaussianReal_real_ici_eq p q r a b).trans (h a b).symm
  rw [Z.rep.paired_eq_paired3 plusImp_isTame_varPath_imp Z.model hx hx', law, integral_max_one_sub_zero_gaussianReal_eq]
  rw [RFiltration.dist_pow_eq_integral_pow, law, integral_one_sub_pow]

theorem field_eq_gt_mul_integralMax_dist (hx : x.IsTame) (hx' : x'.IsTame) :
    field32 Z.J x x' = fun ϑ => 2 * integralMaxMul (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [field32, paired_eq_add_integralMax Z hx hx', paired_eq_add_integralMax Z hx' hx, dist_comm (Z.F x')]
  ring

theorem dist_add_pow_eq_dist_pow_add {I I' : Finset CoordIdx} {y y' : VarPath CoordIdx} (hx : x.Tame I) (hx' : x'.Tame I) (hy : y.Tame I')
    (hy' : y'.Tame I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset CoordIdx} {z : VarPath CoordIdx}, z.Tame A → ∀ a,
      LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact FinSystem.Indep.dist_pow_eq_dist_pow_add_dist (Z.prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.average_eq2 plusImp_isTame_varPath_imp Z.model ⟨I, hx⟩).1.trans
      (Z.rep.average_eq2 plusImp_isTame_varPath_imp Z.model ⟨I, hx'⟩).1.symm)

theorem integrableOn_field_ioi_zero (hx : x.IsTame) (hx' : x'.IsTame) : IntegrableOn (field32 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, field32 Z.J x x' ϑ := Z.rep.dist_pow_eq_pow_add plusImp_isTame_varPath_imp Z.model hx hx'

theorem dist_eqGt_eq_gt {q : ℕ} {I : Finset CoordIdx} {x : Bool → VarPath CoordIdx} (hx : ∀ b, (x b).Tame I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (eqGt23 x A s)) (Z.F (eqGt23 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [eqGt23, VarPath.aux_empty_eq_trivObj]
  | insert i A hi ih =>
    rw [eqGt_insert_eq_add, eqGt_insert_eq_add, dist_add_pow_eq_dist_pow_add Z ((hx _).fn175 _) ((hx _).fn175 _) (eqGt_tame hx _ _) (eqGt_tame hx _ _)
      (disjoint_image_eqEq hi), ih, (integrableOn_field_ioi_zero Z ⟨_, (hx _).fn175 _⟩ ⟨_, (hx _).fn175 _⟩).2,
      field_eq_field_true hx Z.model.field133, ← (integrableOn_field_ioi_zero Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : VarPath CoordIdx}
include hℓ

theorem log_mul_sub_le {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : ImpImp4 CoordIdx ρ κ}
    (hs : s.AndAnd VarPath.IsTame) {C : ℝ} (hC : ∀ sh w, NonnegZeroLe2 s.v sh w → sumMulLog s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.struct4.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem field_sub_le_field (hx : x.IsTame) (hx' : x'.IsTame) (ϑ : ℝ) : field32 Z.J x x' ϑ - 2 ≤ field32 (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : VarPath CoordIdx}, x.IsTame → x'.IsTame → Z.J (ImpImp4.paired x x' ϑ) - Z.Δ ℓ (ImpImp4.paired x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_mul_sub_le Z hℓ (paired_andAnd hx hx' ϑ) fun _ _ => sumMul_unit_bool_eq).trans (Real.log_le_log two_pos two)
  rw [field32, field32]
  linarith [one hx hx', one hx' hx]

variable (R : Closed2VarPathImp VarPath.IsTame (Z.Δ ℓ))
include R

theorem integrableOn_field_one_ioi : ∃ n : {x : VarPath CoordIdx // x.IsTame} → R.T.X, ∀ x x', IntegrableOn (field32 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (field32 (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ field32 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, field32 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.fintypeDecidable47 hℓ
  choose n hn _ using fun x : {x : VarPath CoordIdx // x.IsTame} => R.eq_and_eq_zero plusImp_isTame_varPath_imp Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [field_eq_gt_add R hf.field133 x.2 x'.2 (hn x) (hn x')]
  exact ⟨(PosPath.integrableOn_ioi_zero3 _ _).add (PosPath.integrableOn_ioi_zero3 _ _), (antitone8 _ _).add (antitone8 _ _),
    fun _ => add_nonneg (zero_le63 _ _ _) (zero_le63 _ _ _), dist_pow_eq_mul2 _ _⟩

theorem integral_ioi_zero_field {I : Finset CoordIdx} {x : Bool → VarPath CoordIdx} (hx : ∀ b, (x b).Tame I) :
    ∫ ϑ in Ioi 0, field32 Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, field32 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := integrableOn_field_one_ioi Z hℓ R
  have plus : ∀ b, (x b).IsTame := fun b => ⟨I, hx b⟩
  refine integral_ioi_zero_le (integrableOn_field_ioi_zero Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : VarPath CoordIdx // x.IsTame} :=
    fun s => ⟨eqGt23 x Finset.univ s, _, eqGt_tame hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, field32 Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eqGt_eq_gt Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (pow_mul_integral_zero ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact field_eq_gt_mul_integralMax_dist Z (plus _) (plus _) ▸ (continuous_integralMax _).const_mul 2
    · refine le_of_eq_of_le ?_ (field_sub_le_field Z hℓ (y s).2 (y _).2 _)
      simp only [field_eq_gt_mul_integralMax_dist Z (plus _) (plus _), field_eq_gt_mul_integralMax_dist Z (y _).2 (y _).2, dist, integralMax_mul_eq_mul_integralMax pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, field32 (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, field_eqGt_univ_eqGt hx (Z.model.struct4.field133 ℓ hℓ)]
  have eqGt23 := (Finset.sum_le_sum fun s _ => diag s).trans (sum_dist_eq_gt (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at eqGt23
  linarith [le_of_mul_le_mul_left eqGt23 (Nat.cast_pos.2 Fintype.card_pos)]

theorem paired_eq_paired2 (hx : x.IsTame) (hx' : x'.IsTame) {ϑ : ℝ} (h6 : 0 ≤ ϑ) :
    Z.Δ ℓ (ImpImp4.paired x x' ϑ) = Z.J (ImpImp4.paired x x' ϑ) := by
  have le : ∀ {x x' : VarPath CoordIdx}, x.IsTame → x'.IsTame → ∀ ϑ, Z.Δ ℓ (ImpImp4.paired x x' ϑ) ≤ Z.J (ImpImp4.paired x x' ϑ) :=
    fun hx hx' ϑ => Z.model.struct4.le ℓ hℓ _ (paired_andAnd hx hx' ϑ)
  obtain ⟨I, hI⟩ := VarPath.and10 (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := integrableOn_field_one_ioi Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := eq84 int (integrableOn_field_ioi_zero Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (integral_ioi_zero_field Z hℓ R hI) anti (field_eq_gt_mul_integralMax_dist Z hx hx' ▸ (continuous_integralMax _).const_mul 2) h6
  rw [field32, field32] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end CoreLib.NSAlongEqGt
