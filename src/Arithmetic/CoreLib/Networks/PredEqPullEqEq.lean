module

public import Arithmetic.CoreLib.Networks.EqTrivObjOrExistsAnd

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace CoreLib.Networks.NSAux4
open LatticeSystem.Sub

variable {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} {I I' : Finset BitIdx} (w : MulFintypeImp r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem fintypeImp33 : FintypeImpTag2 w.A.r w.B.r w.r := w.mul

theorem field169 {u : w.A.C} (hu : EqTrivObjOr2 w.A u) (u' : w.B.C) : w.r.FintypeImpTag3 (u, u') (w.A.pc VarPath.trivObj, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [fintypeImp20 _, w.field169 x b u' hx hσ]

theorem field170 (u : w.A.C) {u' : w.B.C} (hu : EqTrivObjOr2 w.B u') : w.r.FintypeImpTag3 (u, u') (u, w.B.pc VarPath.trivObj) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [fintypeImp20 _, w.field170 x b u hx hσ]

theorem fintypeImp6 {τ : w.A.R} (hτ : EqTrivObjOrExistsAnd w.A τ) (τ' : w.B.R) : w.r.FintypeImpTag4 (τ, τ') (w.A.pr VarPath.trivObj, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [fintypeImp13 _, w.fintypeImp6 x b τ' hx hσ]

theorem fintypeImp7 (τ : w.A.R) {τ' : w.B.R} (hτ : EqTrivObjOrExistsAnd w.B τ') : w.r.FintypeImpTag4 (τ, τ') (τ, w.B.pr VarPath.trivObj) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [fintypeImp13 _, w.fintypeImp7 x b τ hx hσ]

theorem zero_eq_gt_trivObj {I : Finset BitIdx} (F : VarPathBitIdxImp r₀ I) :
    F.r.N (fn162 0 fun _ => F.pr VarPath.trivObj) (fn162 0 fun _ => F.pc VarPath.trivObj) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using aux260 F Unit)

theorem fintypeImp_eq_gt_trivObj_eq_gt_trivObj : FintypeImpTag w.A w.r (fun u => (u, w.B.pc VarPath.trivObj)) fun τ => (τ, w.B.pr VarPath.trivObj) where
  struct := w.struct
  fintypeImpTag2 {ι κ} _ _ b a m := by
    have h := w.mul b a m (fn162 0 fun _ : Unit => w.B.pr VarPath.trivObj) (fn162 0 fun _ : Unit => w.B.pc VarPath.trivObj) 1
    rw [zero_eq_gt_trivObj, mul_one,
      ← w.r.aux2 _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, fn162]
    · funext i; simp [Tag.map, Tag.mul, fn162]
    · ext k i; simp
  fintypeImpTrivObj _ hu := field169 w hu _
  fintypeImp5 _ hτ := fintypeImp6 w hτ _

theorem fintypeImp_eq_gt_trivObj : FintypeImpTag w.B w.r (fun u => (w.A.pc VarPath.trivObj, u)) fun τ => (w.A.pr VarPath.trivObj, τ) where
  struct := w.struct
  fintypeImpTag2 {ι κ} _ _ b a m := by
    have h := w.mul (fn162 0 fun _ : Unit => w.A.pr VarPath.trivObj) (fn162 0 fun _ : Unit => w.A.pc VarPath.trivObj) 1 b a m
    rw [zero_eq_gt_trivObj, one_mul,
      ← w.r.aux2 _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, fn162]
    · funext i; simp [Tag.map, Tag.mul, fn162]
    · ext k i; simp
  fintypeImpTrivObj _ hu := field170 w _ hu
  fintypeImp5 _ hτ := fintypeImp7 w _ hτ

variable {w} {ρ : ZeroImpSubUnitImp w.r}
  (W : zero2 ρ (w.A.pc VarPath.trivObj, w.B.pc VarPath.trivObj) (w.A.pr VarPath.trivObj, w.B.pr VarPath.trivObj))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, EqTrivObjOr2 w.A (a i)) (ha' : ∀ i, EqTrivObjOr2 w.B (a' i)) (hb : ∀ k, EqTrivObjOrExistsAnd w.A (b k)) (hb' : ∀ k, EqTrivObjOrExistsAnd w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem dimOf_eq_gt_aux_trivObj_eqGt_eq : FinSystem.dimOf (M := W.N) ((fn86 q fun i => aux23 W (a i, w.B.pc VarPath.trivObj)).fn169
      (eqGt15 p' fun k => botEq W (w.A.pr VarPath.trivObj, b' k))) =
    FinSystem.dimOf (M := W.N) (fn86 q fun i => aux23 W (a i, w.B.pc VarPath.trivObj)) *
      FinSystem.dimOf (M := W.N) (eqGt15 p' fun k => botEq W (w.A.pr VarPath.trivObj, b' k)) := by
  classical
  rw [(fintypeImp_eq_gt_trivObj_eq_gt_trivObj w).dimOf_eq_gt_aux_eq_zero_eq W ha, (fintypeImp_eq_gt_trivObj w).dimOf_eq_eqGt_eq_gt_botEq_eq W hb', eq_left_right, left_eq_tensor_one, right_eqGt_eq_eqGt,
    dimOf_eq_gt_aux (a := fun i : ι × μ' => (a i.1, w.B.pc VarPath.trivObj))
      (b := fun k : μ × κ' => (w.A.pr VarPath.trivObj, b' k.2)) (fun i => field169 w (ha i.1) _)
      (fun k => fintypeImp7 w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    FintypeImpTag2.fn162 (fintypeImp33 w) (fun _ => w.A.pr VarPath.trivObj) a q (fun _ => w.B.pr VarPath.trivObj) (fun _ => w.B.pc VarPath.trivObj) 1,
    FintypeImpTag2.fn162 (fintypeImp33 w) (fun _ => w.A.pr VarPath.trivObj) a q b' (fun _ => w.B.pc VarPath.trivObj) p', aux260, mul_sub]

include hb ha' in
theorem dimOf_eq_eqGt_eq_gt_botEq_trivObj : FinSystem.dimOf (M := W.N) ((eqGt15 p fun k => botEq W (b k, w.B.pr VarPath.trivObj)).fn169
      (fn86 q' fun i => aux23 W (w.A.pc VarPath.trivObj, a' i))) =
    FinSystem.dimOf (M := W.N) (eqGt15 p fun k => botEq W (b k, w.B.pr VarPath.trivObj)) *
      FinSystem.dimOf (M := W.N) (fn86 q' fun i => aux23 W (w.A.pc VarPath.trivObj, a' i)) := by
  classical
  rw [(fintypeImp_eq_gt_trivObj_eq_gt_trivObj w).dimOf_eq_eqGt_eq_gt_botEq_eq W hb, (fintypeImp_eq_gt_trivObj w).dimOf_eq_gt_aux_eq_zero_eq W ha', eq_left_right, left_eqGt_eq_eqGt, right_eq_one_matrix, inf_comm,
    dimOf_eq_gt_aux (a := fun i : μ × ι' => (w.A.pc VarPath.trivObj, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr VarPath.trivObj)) (fun i => field170 w _ (ha' i.2))
      (fun k => fintypeImp6 w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    FintypeImpTag2.fn162 (fintypeImp33 w) (fun _ => w.A.pr VarPath.trivObj) (fun _ => w.A.pc VarPath.trivObj) 1
      (fun _ => w.B.pr VarPath.trivObj) a' q',
    FintypeImpTag2.fn162 (fintypeImp33 w) b (fun _ => w.A.pc VarPath.trivObj) p (fun _ => w.B.pr VarPath.trivObj) a' q', aux260, sub_mul]

include ha ha' in
theorem dimOf_eq_gt_aux_trivObj_eq_gt : FinSystem.dimOf (M := W.N) ((fn86 q fun i => aux23 W (a i, w.B.pc VarPath.trivObj)).fn169
      (fn86 q' fun i => aux23 W (w.A.pc VarPath.trivObj, a' i))) =
    FinSystem.dimOf (M := W.N) (fn86 q fun i => aux23 W (a i, w.B.pc VarPath.trivObj)) *
      FinSystem.dimOf (M := W.N) (fn86 q' fun i => aux23 W (w.A.pc VarPath.trivObj, a' i)) := by
  classical
  rw [(fintypeImp_eq_gt_trivObj_eq_gt_trivObj w).dimOf_eq_gt_aux_eq_zero_eq W ha, (fintypeImp_eq_gt_trivObj w).dimOf_eq_gt_aux_eq_zero_eq W ha', eq_left_right, left_eq_tensor_one, right_eq_one_matrix]
  have h := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (M := W.N)
    (fn86 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => aux23 W (a i.1, w.B.pc VarPath.trivObj))
    (fn86 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => aux23 W (w.A.pc VarPath.trivObj, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => aux23 W (a i.1, w.B.pc VarPath.trivObj))
      fun i : μ × ι' => aux23 W (w.A.pc VarPath.trivObj, a' i.2)) =
      fun i => aux23 W (elimEqGt11 (w.A.pc VarPath.trivObj) (w.B.pc VarPath.trivObj) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← fromCols_elim_eq, e, dimOf_eq_gt_aux_eq_zero_eq (by rintro (i | i); exacts [field169 w (ha i.1) _, field170 w _ (ha' i.2)]),
    zero_eq_gt_r₀' w.struct (fintypeImp33 w) (aux52 _ ha q) (aux52 _ ha' q') (aux260 _ μ) (aux260 _ μ')
      (fun i => field169 w (ha i)) fun u j => field170 w u (ha' j),
    dimOf_eq_gt_aux_eq_zero_eq (a := fun i : ι × μ' => (a i.1, w.B.pc VarPath.trivObj)) fun i => field169 w (ha i.1) _,
    dimOf_eq_gt_aux_eq_zero_eq (a := fun i : μ × ι' => (w.A.pc VarPath.trivObj, a' i.2)) fun i => field170 w _ (ha' i.2),
    FintypeImpTag2.fn162 (fintypeImp33 w) (fun _ => w.A.pr VarPath.trivObj) a q (fun _ => w.B.pr VarPath.trivObj) (fun _ => w.B.pc VarPath.trivObj) 1,
    FintypeImpTag2.fn162 (fintypeImp33 w) (fun _ => w.A.pr VarPath.trivObj) (fun _ => w.A.pc VarPath.trivObj) 1
      (fun _ => w.B.pr VarPath.trivObj) a' q',
    aux260, aux260] at h
  linarith

include hb hb' in
theorem dimOf_eq_eqGt_eq : FinSystem.dimOf (M := W.N) ((eqGt15 p fun k => botEq W (b k, w.B.pr VarPath.trivObj)).fn169
      (eqGt15 p' fun k => botEq W (w.A.pr VarPath.trivObj, b' k))) =
    FinSystem.dimOf (M := W.N) (eqGt15 p fun k => botEq W (b k, w.B.pr VarPath.trivObj)) *
      FinSystem.dimOf (M := W.N) (eqGt15 p' fun k => botEq W (w.A.pr VarPath.trivObj, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => botEq W (b k.1, w.B.pr VarPath.trivObj))
      fun k : μ × κ' => botEq W (w.A.pr VarPath.trivObj, b' k.2)) =
      fun k => botEq W (elimEqGt11 (w.A.pr VarPath.trivObj) (w.B.pr VarPath.trivObj) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(fintypeImp_eq_gt_trivObj_eq_gt_trivObj w).dimOf_eq_eqGt_eq_gt_botEq_eq W hb, (fintypeImp_eq_gt_trivObj w).dimOf_eq_eqGt_eq_gt_botEq_eq W hb', eq_left_right, left_eqGt_eq_eqGt, right_eqGt_eq_eqGt, ← eqGt_fromRows_elim_eq_eqGt, e,
    dimOf_eq_eqGt_eq_gt_botEq_eq (by rintro (k | k); exacts [fintypeImp6 w (hb k.1) _, fintypeImp7 w _ (hb' k.2)]),
    zero_elimEq_zero_eq w.struct (fintypeImp33 w) (field59 _ hb p) (field59 _ hb' p') (aux260 _ μ) (aux260 _ μ')
      (fun k => fintypeImp6 w (hb k)) fun τ k => fintypeImp7 w τ (hb' k), ← Matrix.one_kronecker_one,
    FintypeImpTag2.fn162 (fintypeImp33 w) (fun _ => w.A.pr VarPath.trivObj) (fun _ => w.A.pc VarPath.trivObj) 1 (fun _ => w.B.pr VarPath.trivObj)
      (fun _ => w.B.pc VarPath.trivObj) 1, aux260, aux260]
  ring

theorem dimOf_eq_mul_dimOf2 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, EqBotOr (F := w.A) (fun u => (u, w.B.pc VarPath.trivObj)) (fun τ => (τ, w.B.pr VarPath.trivObj)) W (U i))
    (hU' : ∀ i, EqBotOr (F := w.B) (fun u => (w.A.pc VarPath.trivObj, u)) (fun τ => (w.A.pr VarPath.trivObj, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = fn86 q U) ∨ ∃ p, S = eqGt15 p U)
    (hT : (∃ q, T = fn86 q U') ∨ ∃ p, T = eqGt15 p U') : FinSystem.dimOf (M := W.N) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := eqTriv_and_eq_gt hU q
    obtain ⟨a', q', ha', e'⟩ := eqTriv_and_eq_gt hU' q'
    rw [e, e']; exact dimOf_eq_gt_aux_trivObj_eq_gt W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := eqTriv_and_eq_gt hU q
    obtain ⟨b', p', hb', e'⟩ := eqTriv_and_eqGt_eq_eqGt_eq_gt hU' p'
    rw [e, e']; exact dimOf_eq_gt_aux_trivObj_eqGt_eq W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := eqTriv_and_eqGt_eq_eqGt_eq_gt hU p
    obtain ⟨a', q', ha', e'⟩ := eqTriv_and_eq_gt hU' q'
    rw [e, e']; exact dimOf_eq_eqGt_eq_gt_botEq_trivObj W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := eqTriv_and_eqGt_eq_eqGt_eq_gt hU p
    obtain ⟨b', p', hb', e'⟩ := eqTriv_and_eqGt_eq_eqGt_eq_gt hU' p'
    rw [e, e']; exact dimOf_eq_eqGt_eq W hb hb' p p'

def eqMapEqCongrArg {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def Struct13 (I I' : Finset BitIdx) : Type := {p : VarPath BitIdx × VarPath BitIdx // field45 I p.1 ∧ field45 I' p.2}

def pullEqMapStruct (I I' : Finset BitIdx) (ρ₀ : ZeroImpSubUnitImp r₀) :=
  ρ₀.pull (eqMapEqCongrArg fun p : Struct13 I I' => p.1.1.add p.1.2) (eqMapEqCongrArg fun p : Struct13 I I' => p.1.1.add p.1.2)

def pullStructEq (ρ : ZeroImpSubUnitImp w.r) :=
  ρ.pull (eqMapEqCongrArg fun p : Struct13 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (eqMapEqCongrArg fun p : Struct13 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def Struct13.trivObj (I I' : Finset BitIdx) : Struct13 I I' := ⟨(VarPath.trivObj, VarPath.trivObj), field_trivObj2 I, field_trivObj2 I'⟩

theorem eqEqEq (ρ₀ : ZeroImpSubUnitImp r₀) (ρ : ZeroImpSubUnitImp w.r) :
    EqEq (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) ⟨Struct13.trivObj I I', 0⟩ ⟨Struct13.trivObj I I', 0⟩
      (ρ₀.U ⟨VarPath.trivObj, 0⟩ ⊔ ρ₀.K ⟨VarPath.trivObj, 0⟩) (ρ₀.K ⟨VarPath.trivObj, 0⟩)
      (ρ.U ⟨(w.A.pc VarPath.trivObj, w.B.pc VarPath.trivObj), 0⟩ ⊔ ρ.K ⟨(w.A.pr VarPath.trivObj, w.B.pr VarPath.trivObj), 0⟩)
      (ρ.K ⟨(w.A.pr VarPath.trivObj, w.B.pr VarPath.trivObj), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (add_trivObj_eq VarPath.trivObj).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (add_trivObj_eq VarPath.trivObj).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : ZeroImpSubUnitImp r₀} (m : ZeroTrivObjZero ρ₀)

theorem pred_eq_pullEq_eq_pullStruct_trivObj_zero {x : VarPath BitIdx} (hx : x.PosPath) (γ : ℝ → Struct13 I I') (h₀ : γ 0 = Struct13.trivObj I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = aux48 x y) (b : ℝ) :
    Pred26 (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) ⟨Struct13.trivObj I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.zero3 ⟨(w.A.pr VarPath.trivObj, w.B.pr VarPath.trivObj), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := eqEqEq ρ₀ ρ
  rw [← h₀] at L
  have e : (pullEqMapStruct I I' ρ₀).zero3 ⟨γ 0, 0⟩ γ 0 b = zeroTrivObjZero ρ₀ x 0 b := by
    rw [zeroTrivObjZero, ← funext hγ, ← (add_trivObj_eq VarPath.trivObj).1, h₀]
    rfl
  have h := EqEq.zero3 (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem pred_eq_pullEq_eq2 (h : MoveFintypeImp r₀) {S : m.W.N.Sub μ} (hS : AbsSumFintype (absExistsAnd VarPath.PosPath m.F I) μ S) :
    ∃ S' : W.N.Sub μ, Pred26 (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) ⟨Struct13.trivObj I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, EqBotOr (F := w.A) (fun u => (u, w.B.pc VarPath.trivObj)) (fun τ => (τ, w.B.pr VarPath.trivObj)) W (U k)) ∧
        ((∃ q, S' = fn86 q U) ∨ ∃ p, S' = eqGt15 p U) := by
  refine EqEq.fn112 (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) (eqEqEq ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : field45 I x := ⟨hx, hI⟩
  exact ⟨_, pred_eq_pullEq_eq_pullStruct_trivObj_zero W m hx (fun y => ⟨(aux48 x y, VarPath.trivObj), hx'.aux48 y, field_trivObj2 I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (add_trivObj_eq _).1) b, (fintypeImp_eq_gt_trivObj_eq_gt_trivObj w).eqBot_read_unit_zero W h hx' b⟩

theorem pred_eq_pullEq_eq (h : MoveFintypeImp r₀) {T : m.W.N.Sub μ} (hT : AbsSumFintype (absExistsAnd VarPath.PosPath m.F I') μ T) :
    ∃ T' : W.N.Sub μ, Pred26 (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) ⟨Struct13.trivObj I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, EqBotOr (F := w.B) (fun u => (w.A.pc VarPath.trivObj, u)) (fun τ => (w.A.pr VarPath.trivObj, τ)) W (U k)) ∧
        ((∃ q, T' = fn86 q U) ∨ ∃ p, T' = eqGt15 p U) := by
  refine EqEq.fn112 (ρ := pullEqMapStruct I I' ρ₀) (ρ' := pullStructEq ρ) (eqEqEq ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : field45 I' x := ⟨hx, hI⟩
  exact ⟨_, pred_eq_pullEq_eq_pullStruct_trivObj_zero W m hx (fun y => ⟨(VarPath.trivObj, aux48 x y), field_trivObj2 I, hx'.aux48 y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (add_trivObj_eq _).2) b, (fintypeImp_eq_gt_trivObj w).eqBot_read_unit_zero W h hx' b⟩

end CoreLib.Networks.NSAux4
