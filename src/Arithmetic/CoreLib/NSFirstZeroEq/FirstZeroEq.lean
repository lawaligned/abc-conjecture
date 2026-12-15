module

public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
public import Arithmetic.CoreLib.NSFirstZeroEq.TheoremCommRingFintype
public import Arithmetic.CoreLib.NSFirstZeroEq.SumInrMulLog

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSFirstZeroEq
open GlobalSystem

section Sec78
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def eqSomeOne : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def symmElimOne (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def eqNoneOne : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem symmElim_none_eq_one (v : ι' → ℤ) : symmElimOne e v (e none) = 1 := by simp [symmElimOne]
theorem symmElim_some_eq (v : ι' → ℤ) (j : ι') : symmElimOne e v (e (some j)) = v j := by simp [symmElimOne]

variable [Fintype ι']
theorem eqSome_mulVec_none_eq (u : ι' → ℤ) : (eqSomeOne e).mulVec u (e none) = 0 := by
  simp [eqSomeOne, Matrix.mulVec, dotProduct]
theorem eqSome_mulVec_some_eq (u : ι' → ℤ) (j : ι') : (eqSomeOne e).mulVec u (e (some j)) = u j := by
  classical
  simp [eqSomeOne, Matrix.mulVec, dotProduct]

def consSymmElimEq {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (symmElimOne e v k) fun i => (eqSomeOne e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem consSymm_zero_eq_symmElim (k : ι) : consSymmElimEq e v w k 0 = symmElimOne e v k := rfl
theorem consSymm_succ_eq_eqSome (k : ι) (i : Fin n) :
    consSymmElimEq e v w k i.succ = (eqSomeOne e).mulVec (fun j => w j i) k := rfl

theorem consSymm_none_eq_one : fn58 (consSymmElimEq e v w) (e none) = 1 := by
  simp [fn58, Fin.sum_univ_succ, consSymm_zero_eq_symmElim, consSymm_succ_eq_eqSome, symmElim_none_eq_one, eqSome_mulVec_none_eq]
theorem consSymm_some_eq_zero (j : ι') :
    fn58 (consSymmElimEq e v w) (e (some j)) = (if v j = 0 then 0 else 1) + fn58 w j := by
  simp [fn58, Fin.sum_univ_succ, consSymm_zero_eq_symmElim, consSymm_succ_eq_eqSome, symmElim_some_eq, eqSome_mulVec_some_eq]

theorem sum_eq_none_add [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end Sec78

variable {A : GlobalSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.inclOf ℓ S') (A.inclOf ℓ S ⊔ LatticeSystem.Sub.along v (A.pl ℓ).T.o)

theorem inclOf_le (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.inclOf ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.fintypeSubMemAnd ℓ S).1.2.1

theorem field68 (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.inclOf ℓ (T.pullback (castMat ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.inclOf ℓ T).pullback s := by
  have := A.field68 ℓ s ⊤ T
  rwa [top_inf_eq, inclOf_top_eq] at this

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : Struct42 s r c d)
include h

theorem Struct42.index_aux_pullback_castMat (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((aux23 s S).pullback (castMat ℚ s)) S c = A.relInclOfMap ℓ s S := by
  rw [index, field68, ← h.map_pullback_eq2 _ (inclOf_le ℓ S)]
  exact h.rel_pow_pullback_pow _ _ (inclOf_le ℓ _) _

theorem Struct42.index_pullback_castMat_pullback (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.pullback (castMat ℚ s)) (T.pullback (castMat ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, field68, field68, ← h.pow_along_pullback_eq]
  exact h.rel_pow_pullback_pow _ _ (inclOf_le ℓ _) _

theorem Struct42.aux_pullback_castMat_eq (S : A.M.Sub ι) :
    (aux23 s S).pullback (castMat ℚ s) = S ⊔ LatticeSystem.Sub.along (fun k => (c k : ℚ)) ⊤ := by
  have := (h.struct_map_eq_gt (Int.castRingHom ℚ)).map_pullback_eq2 ⊤ (Z := S) (le_top.trans top_sub_unit_pow.ge)
  rwa [top_sub_unit_pow, top_inf_eq] at this

theorem Struct42.along_eq_gt_top_pullback_castMat_eq (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ LatticeSystem.Sub.along (fun j => (u j : ℚ)) ⊤).pullback (castMat ℚ s) =
      T.pullback (castMat ℚ s) ⊔ LatticeSystem.Sub.along (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.struct_map_eq_gt (Int.castRingHom ℚ)).pow_along_pullback_eq ⊤ T fun j => (u j : ℚ)
  rw [top_sub_unit_pow, top_inf_eq, top_inf_eq] at this
  have hcast : (fun k => (r.mulVec u k : ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j : ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this

theorem Struct42.dimOf_eq_pullback_castMat (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    FinSystem.dimOf (M := A.M) (T.pullback (castMat ℚ s)) = FinSystem.dimOf T + 1 := by
  rw [← A.mass]
  exact (h.struct_map_eq_gt (Int.castRingHom ℚ)).dimOf_eq_dimOf2 A.M hc T

end Step

structure FirstZeroEq (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ LatticeSystem.Sub.along (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  field18 : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (FinSystem.dimOf (T (i + 1)) - FinSystem.dimOf (T i)) -
    ∑ j, Real.log (c j + fn58 v j : ℕ)

omit [Fintype ι] in
theorem eq234 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  eq182 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem FirstZeroEq.fn283 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    FirstZeroEq S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := eq234 _ _
  field18 _ i := i.elim0
  ind := by simp
  score := by simp

theorem FirstZeroEq.add13 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : Struct42 s (eqSomeOne e) (symmElimOne e u) (eqNoneOne e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : FirstZeroEq (aux23 s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    FirstZeroEq S a c (A.sumPrimesOfReal s S + X) (y + a (e none) * (FinSystem.dimOf S - FinSystem.dimOf (aux23 s S)) - Real.log (1 + c (e none)))
      (consSymmElimEq e u v) (fun i => i.rec S fun i _ => (T i).pullback (castMat ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).pullback (castMat ℚ s) = _
      rw [h.first]
      exact hs.aux_pullback_castMat_eq S
    · change (T (i + 1)).pullback (castMat ℚ s) = _
      rw [h.next i]
      exact hs.along_eq_gt_top_pullback_castMat_eq _ _
  · change (T n).pullback (castMat ℚ s) = ⊤
    rw [h.last]
    exact top_sub_pullback_eq_top _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [consSymm_zero_eq_symmElim, consSymm_succ_eq_eqSome, symmElim_none_eq_one, eqSome_mulVec_none_eq]
    | some j =>
      simp only [consSymm_zero_eq_symmElim, consSymm_succ_eq_eqSome, symmElim_some_eq, eqSome_mulVec_some_eq, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.field18 j i
  · rw [h.ind, sumPrimesOfReal, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.index_aux_pullback_castMat ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.index_pullback_castMat_pullback ℓ _ _ _).symm
  · rw [h.score, sum_eq_none_add e, sum_eq_none_add e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.dimOf_eq_pullback_castMat hcard, h.first,
      consSymm_none_eq_one, consSymm_some_eq_zero, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none) : ℝ)]
    ring

theorem FirstZeroEq.le_add9 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.fn143) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : FirstZeroEq (ProjLine.boxProd U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * FinSystem.dimOf (U j) + Real.binEntropy (FinSystem.dimOf (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.fintypeDecidableEqImp n U v T hU h.first h.next h.last
  have hX : X ≤ ENNReal.ofReal (sumMulLog (Matrix.fromCols (1 : Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (zero_le_sumMul hw) hX
  have h2 := sumMul_le hw h.field18 c
  rw [h.score]
  linarith

end NSFirstZeroEq
end CoreLib
