module

public import Arithmetic.CoreLib.NSZeroEqOne.ElimEqGt
public import Arithmetic.CoreLib.Full.NonemptyLocal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSZeroEqOne
open LatticeSystem LatticeSystem.Sub

section Closed
variable {T : Closed2} {ρ : Type} [Fintype ρ]

theorem along_mem (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.along v ∈ T.C ρ := T.fintypeMatrixMemMapMem _ U h

theorem mem54 : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := Closed2.mem54
  rwa [pow_unit_eq2] at h

theorem powerOf_along_eq_powerOf_along (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.powerOf t (U.along v) = (T.powerOf t U).along v := Closed2.powerOf_map_eq_powerOf_map t _ h

theorem rel_window_eq_rel {P P' V : T.Sub ρ} (hP : T.MemAndLe P) (hP' : T.MemAndLe P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (h6 : 0 ≤ ϑ) : T.rel P' (T.window ϑ (P ⊔ V)) =
      T.rel (T.powerOf φ P') (P ⊔ (T.powerOf φ V ⊔ T.powerOf (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed2.mem54
  have x2 := T.fintypeMemPowerOf ϑ _ ho
  have h8 : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.powerOf φ V ⊔ T.powerOf (φ + ϑ) (T.o.pow ρ) ≤ T.powerOf φ (T.o.pow ρ) :=
    sup_le ((Closed2.powerOf_le_powerOf_iff φ hV ho).2 hVo) (Closed2.powerOf_le_powerOf2 (by linarith) ho)
  have e : (P ⊔ (T.powerOf φ V ⊔ T.powerOf (φ + ϑ) (T.o.pow ρ))) ⊓ T.powerOf φ (T.o.pow ρ) = T.powerOf φ (T.window ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, Closed2.window, Closed2.powerOf_eq_powerOf φ h8 x2,
      Closed2.powerOf_eq_powerOf φ hP.1 hV, Closed2.powerOf_add_powerOf φ ϑ ho]
    ac_rfl
  have hle : T.powerOf φ P' ≤ T.powerOf φ (T.o.pow ρ) := (Closed2.powerOf_le_powerOf_iff φ hP'.1 ho).2 hP'.2.1
  have h9 : T.window ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem h8 x2
  rw [← Closed2.rel_powerOf_eq φ hP'.1 h9, ← e]
  refine T.toLatticeSystemRelFintypeSubImp.rel_eq_rel9 ?_
  rw [inf_comm _ (T.powerOf φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.powerOf (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.powerOf (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_fin_rel_add {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.MemAndLe (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (h8 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (h6 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.powerOf (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.window ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed2.mem54
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (h8 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.powerOf (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.powerOf (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.powerOf (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have field35 : ∀ m : ℕ, (i : ℕ) < m → T.powerOf (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.powerOf (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => Closed2.powerOf_le_powerOf2 (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (field35 n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.zeroLeImpFintypeMem _ (by positivity) _ (hV k)).trans ((h8 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((Closed2.powerOf_le_powerOf_iff _ (hV k) ho).2 (hVo k)).trans (field35 k h)))
    · exact (T.zeroLeImpFintypeMem _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.window ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [rel_window_eq_rel (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) h6]
    refine (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ (up i)).trans (T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.powerOf (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), sum_mem_range_rel T.toLatticeSystemRelFintypeSubImp hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ le_sup_left).trans <| T.toLatticeSystemRelFintypeSubImp.rel_le_rel7
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toLatticeSystemRelFintypeSubImp.rel_eq_rel11 B N

theorem inclOf_along_le_inclOf {M : FinSystem.{0} ℚ} (b : InclOfFintypeSub M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.inclOf U).along v ≤ b.inclOf (U.along fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem eq_gt10 {s : ImpImp4 CoordIdx ρ κ} (hs : s.AndAnd VarPath.IsTame) : Z.J s = fn254 s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (finiteEq_eq_gt Z.F s)

include hℓ in
theorem eq_gt8 {s : ImpImp4 CoordIdx ρ κ} (hs : s.AndAnd VarPath.IsTame) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.powerOf (-a) (D.inclOf2.inclOf (eqGtSub2 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (fn46 s.v fun i => D.R.T.powerOf (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have fn94 : ExistsEqOne s.v := hs.2
  have hrk : (fun a => D.R.T.fn262 (D.inclOf2.inclOf (eqGtSub2 s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = dimOfEqGt s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [dimOf_eq_sub_lt, (D.inclOf2.pure _).2]
  obtain ⟨B, x2, hB, hvol⟩ := Closed2.memAnd_range_eq_gt_powerOf_sub_and
    (A := fun a => D.inclOf2.inclOf (eqGtSub2 s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.inclOf2.pure _).1)
    (fun _ _ h => D.inclOf2.inclOf.monotone (antitone_eqGt2 s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_dimOf2 Z.rep.mass fn94 _ _)
  have x3 := fun a => hB.2.1 _ ⟨a, rfl⟩
  have h8 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.mem63 (hs.1 i)
  have hn := D.R.T.toSubUnitFintype.mem10 (existsEq fn94) fun i => Closed2.powerOf_mem (-s.β i) (h8 i)
  have hle : (fn46 s.v fun i => D.R.T.powerOf (-s.β i) (D.R.U (s.x i))) ≤ B := le150 fun i => by
    have hU := D.R.T.fintypeLe _ (h8 i)
    have hsup := D.R.memAnd_range_eq_gt plusImp_isTame_varPath_imp (Z.model.fintypeDecidable47 hℓ).field133 (Z.finsetVar_isTame hℓ D.R) (hs.1 i)
    have hB' := D.R.T.fintypeMemPowerOf (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.powerOf (s.β i) B).pullback (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.field52 _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (map_le_iff_le_pullback.1 ?_)
      have hb := (D.inclOf2.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.inclOf2.pure (eqGtSub2 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.inclOf2.inclOf ((Z.F (s.x i)).step a)).along (fun j => s.v j i) ≤
          D.inclOf2.inclOf (eqGtSub2 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (inclOf_along_le_inclOf D.inclOf2 _ _).trans (D.inclOf2.inclOf.monotone ?_)
        simpa only [add_sub_cancel_right] using step_sub_along_eq s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc along (fun j => s.v j i) (D.R.T.powerOf (-a) (D.R.fn201 (s.x i) a))
          = D.R.T.powerOf (-a) ((D.inclOf2.inclOf ((Z.F (s.x i)).step a)).along fun j => s.v j i) := by
            rw [powerOf_along_eq_powerOf_along _ _ hb, D.isTameImpInclOf _ _ (hs.1 i)]
        _ ≤ D.R.T.powerOf (-a) (D.inclOf2.inclOf (eqGtSub2 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (Closed2.powerOf_le_powerOf_iff _ (along_mem _ hb) hS).2 h₂
        _ = D.R.T.powerOf (s.β i) (D.R.T.powerOf (-(a + s.β i)) _) := by
            rw [← Closed2.powerOf_add_powerOf _ _ hS]
            congr 1
            ring
        _ ≤ _ := (Closed2.powerOf_le_powerOf_iff _ (D.R.T.fintypeMemPowerOf _ _ hS) hB.1).2 (x3 _)
    have h₃ : (D.R.U (s.x i)).along (fun j => s.v j i) ≤ D.R.T.powerOf (s.β i) B := map_le_iff_le_pullback.2 (h₁.trans inf_le_right)
    rw [← powerOf_along_eq_powerOf_along _ _ hU]
    refine ((Closed2.powerOf_le_powerOf_iff _ (along_mem _ hU) hB').2 h₃).trans_eq ?_
    rw [← Closed2.powerOf_add_powerOf _ _ hB.1, neg_add_cancel, Closed2.powerOf_zero_eq2 hB.1]
  refine ⟨B, x3, ?_⟩
  have hidx := Closed2.eq_sub4 x2 hn
  rw [Closed2.fn248, D.R.T.rel2 hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← fn254,
    ← eq_gt10 hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B x2).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toLatticeSystemRelFintypeSubImp.rel_le_rel_add_rel _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end NSZeroEqOne
end CoreLib
