module

public import Arithmetic.CoreLib.JetTheory.SingleOneTorInv
public import Arithmetic.CoreLib.JetTheory.InvFunSmulBasisVec
import Arithmetic.CoreLib.JetTheory.StructEqGtSpan

@[expose] public section

open Filter
noncomputable section
namespace CoreLib.JetTheory.NSExistsStructFbar
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : Struct50 p m} {s q : ZMod (p ^ (m + 1))}

theorem eqMap_tor_smul_eq {n : Struct66 Ω} {y : Ω.F} (h : n.Pred64 y) (D : ℕ) (t : (Fbar p)ˣ) : eqMapEndOne (n.tor p D t) • y = y :=
  eqMap_smul_eq fun a => Struct66.stab_aux2 (h a) _

theorem eqMap_tor_inv_smul {n : Struct66 Ω} {y : Ω.F} (h : n.Pred64 y) (D : ℕ) (t : (Fbar p)ˣ) : eqMapEndOne (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, eqMap_tor_smul_eq h]

theorem smul_eqMap_tor_inv (g : fn85 p m) (n : Struct66 Ω) (D : ℕ) (t : (Fbar p)ˣ) (y : Ω.F) :
    X.a g • eqMapEndOne (n.tor p D t)⁻¹ • y = eqMapEndOne ((X.theorem4 g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.mul_eqMap_tor_eq_eqMap_theorem_tor, mul_smul]

theorem smul_eqMap_toLp_tor {g : fn85 p m} (h : EqEqSupportedAbsEq g k k) (D : ℕ) (t : (Fbar p)ˣ) (y : Ω.F) :
    X.a g • eqMapEndOne ((X.toLpDefSingleOne k).tor p D t)⁻¹ • y = eqMapEndOne ((X.toLpDefSingleOne k).tor p D t)⁻¹ • X.a g • y := by
  rw [smul_eqMap_tor_inv, X.theorem_toLp_eq_toLp h]

theorem eqEq_mul {g g' : fn85 p m} (h : EqEqSupportedAbsEq g k k) (h' : EqEqSupportedAbsEq g' k k) : EqEqSupportedAbsEq (g * g') k k := fun w => by
  rw [eqEq_mul_eq_eqEq, h' w, h w]

abbrev one_one2 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem eqEq_invFun_oneOne (h : Struct44 a b c d) : EqEqSupportedAbsEq (invFunSmulBasisVec q a b c d) (one_one2 a c) (one_one2 a c) :=
  eqEq_mul (eqEq_invFun (by simp [h.ac, h.ac.symm]) q)
    (eqEq_invFun (by simp [h.field15.symm, h.field31, h.ad.symm, h.cd.symm]) q)

theorem existsAt_single_one_field2 (h : a ≠ b) (hs : IsUnit s) : X.ExistsAtToLpUnit (Finsupp.single a 1) (field27 i a b s) := by
  obtain ⟨c, d, h⟩ := struct24 h
  have f₀ : X.ExistsAtToLpUnit (one_one2 a c) (field27 0 c d s) := .add
    (.existsAt5 (.inl (field175 _ _ _ _)) (pred_single_one (field_le_one h.ac h.ad))) (X.existsAt_single_one_field h.cd hs)
  have f₁ := f₀.map (eqEq_invFun_oneOne (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (field175 _ _ _ _))
  have fg := (eqEq_iff (g := invFunSmulBasisVec ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (field175 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((one_one2 a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [eqEq_invFun_zMod_pow_add_one_pow h, e] at f₂

def oneOneTorInv (a c : ℕ) (N : Struct50 p m) (D : ℕ) (t : (Fbar p)ˣ) : Ω.F := eqMapEndOne ((X.toLpDefSingleOne (one_one2 a c)).tor p D t)⁻¹ • X.ζ N

theorem existsAt_eq_gt_oneOne (h : Struct44 a b c d) (hs : IsUnit s) (t : ι → (Fbar p)ˣ) :
    ExistsAtTopDiv p (fun D x => oneOneTorInv X a c (field27 i a b s) D (t x)) fun D x => X.singleOneTorInv i a b s D (t x) := by
  have k : (X.toLpDefSingleOne (Finsupp.single c 1)).Pred64 (X.ζ (field27 i a b s)) :=
    X.toLp_pred (.inl (field175 _ _ _ _)) (pred_single_one (field_le_one h.ac.symm h.field31.symm))
  have := ActSysActionStruct.existsAt_eq_gt_eqMap_toLp_add_tor ((existsAt_single_one_field2 X (i := i) h.field15 hs).eq37 ι) (ExistsAtTopNamespace.aux313 fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, eqMap_tor_smul_eq k] at this
  simp only [map_inv (Struct66.tor _ _ _)] at this
  exact this

theorem invFun_basisVec_mul_invFun (h : Struct44 a b c d) (t : (Fbar p)ˣ) :
    X.a (invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d)) • X.singleOneTorInv i a b s D t = X.a (invFunEqSub a (basisVec b)) • X.singleOneTorInv i a b s D t := by
  have g : EqEqSupportedAbsEq (invFunEqSub c (basisVec d : VecPow p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using eqEq_invFun (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, ActSysActionStruct.singleOneTorInv, ActSysActionStruct.singleOneTheoremImpEq, smul_eqMap_toLp_tor X g, X.smul_eq_eqEq _ (.inl (field175 _ _ _ _)),
    eqEq_invFun_eq2 _ (field_le_one h.ac.symm h.field31.symm)]

abbrev Struct13 (p : ℕ) [Fact p.Prime] : Type := {q : (Fbar p)ˣ × (Fbar p)ˣ // (q.1 : Fbar p) + q.2 = 1}

theorem existsAt_eq_struct_eq_gt_invFun_basisVec (h : Struct44 a b c d) : ExistsAtTopDiv p (ι := Struct13 p)
    (fun D x => X.a (invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d)) • oneOneTorInv X a c (eqEq9 (invFunSmulBasisVec q a b c d) (field27 0 c d (-1))) D x.1.1)
    fun D x => oneOneTorInv X a c (eqEq9 (invFunSmulBasisVec q a b c d) (field27 0 c d 1)) D x.1.2 := by
  have comm : invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d) = invFunEqSub c (basisVec d) * invFunEqSub a (basisVec b : VecPow p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [mul_one_eq_one3, invFun_one_eq_add, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.field31.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : ExistsAtTopDiv p (ι := Struct13 p)
      (fun D x => X.a (invFunEqSub c (basisVec d) * invFunEqSub a (basisVec b)) • oneOneTorInv X c a (field27 0 c d (-1)) D x.1.1)
      fun D x => oneOneTorInv X c a (field27 0 c d 1) D x.1.2 := by
    refine ((existsAt_eq_gt_oneOne X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [invFun_basisVec_mul_invFun X h.symm]
    exact (X.existsAt_zero h.cd).trans (existsAt_eq_gt_oneOne X h.symm isUnit_one _).symm
  have move : ∀ s D t, oneOneTorInv X a c (eqEq9 (invFunSmulBasisVec q a b c d) (field27 0 c d s)) D t =
      X.a (invFunSmulBasisVec q a b c d) • oneOneTorInv X c a (field27 0 c d s) D t := fun s D t => by
    rw [oneOneTorInv, oneOneTorInv, show one_one2 c a = one_one2 a c from add_comm _ _, smul_eqMap_toLp_tor X (eqEq_invFun_oneOne h),
      X.smul_eq_eqEq _ (.inl (field175 _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, invFun_basisVec_mul_invFun_basisVec_mul_invFun h]
  simp only [map_mul X.a (invFunSmulBasisVec q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (invFunSmulBasisVec q a b c d)

theorem oneOne_eqEq_invFun_zMod (h : Struct44 a b c d) (hi : i ≤ m) (t : (Fbar p)ˣ) :
    oneOneTorInv X a c (eqEq9 (invFunSmulBasisVec ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (field27 0 c d s)) D t ⊞₂ X.ζ (smulSmulTheorem 1 c d) =
      oneOneTorInv X a c (field27 i a b s) D t ⊞₂ X.ζ (smulSmulTheorem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (smulSmulTheorem 1 c d) := by
  have fix : ∀ q, eqMapEndOne ((X.toLpDefSingleOne (one_one2 a c)).tor p D t)⁻¹ • X.ζ (smulSmulTheorem q c d) = X.ζ (smulSmulTheorem q c d) := fun q =>
    eqMap_tor_inv_smul (X.toLp_pred (.inl smulSmul) (pred_smulSmul _)) D t
  have d4 : Disjoint (field27 i a b s) (smulSmulTheorem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (isCompl_smulSmul_one_struct h.cd).disjoint.symm.mono
      (le_inf (field_le_one h.ac.symm h.field31.symm) (field_le_one h.ad.symm h.field34.symm)) smulSmul_le_smulSmul_one
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), oneOneTorInv, oneOneTorInv, ← carrierEqAbs.smul_eq_smul, ← carrierEqAbs.smul_eq_smul, ← carrierEqAbs.smul_eq_smul,
    ← X.eq471 (.inl (field175 _ _ _ _)) (.inl smulSmul) d4,
    X.field133.mod _ _ (.inl (eqEq_iff.2 (field175 _ _ _ _))) (.inl smulSmul),
    X.field133.mod (_ ⊔ _) _ (.inl ((field175 _ _ _ _).sup smulSmul)) (.inl smulSmul), eqEq_invFun_zMod_pow2 h, eqEq_invFun_zMod_pow h hi, field_smulSmul_one_eq h,
    sup_assoc, sup_eq_right.2 smulSmul_le_smulSmul_one]

theorem invFun_basisVec_mul_invFun_basisVec_smul (h : Struct44 a b c d) : X.a (invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d)) • X.ζ (smulSmulTheorem q c d) = X.ζ (smulSmulTheorem q c d) := by
  rw [X.smul_eq_eqEq _ (.inl smulSmul), eqEq_mul_eq_eqEq, eqEq_invFun_basisVec_smulSmul h.cd, eqEq_invFun_eq2 _ (smulSmul_le_one h.ac h.ad)]

theorem existsAt_eq_struct_eq (h : Struct44 a b c d) (hi : i ≤ m) : ExistsAtTopDiv p (ι := Struct13 p)
    (fun D x => X.a (invFunEqSub a (basisVec b)) • X.singleOneTorInv i a b (-1) D x.1.1 ⊞₂ X.ζ (smulSmulTheorem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (smulSmulTheorem 1 c d))
    fun D x => X.singleOneTorInv i a b 1 D x.1.2 ⊞₂ X.ζ (smulSmulTheorem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (smulSmulTheorem 1 c d) := by
  have r := (existsAt_eq_struct_eq_gt_invFun_basisVec X (q := p ^ i) h).box (ExistsAtTopDiv.aux37 fun _ _ => X.ζ (smulSmulTheorem 1 c d))
  conv at r => enter [2, D, x]; rw [← invFun_basisVec_mul_invFun_basisVec_smul X h, ← carrierEqAbs.smul_eq_smul]
  simp only [oneOne_eqEq_invFun_zMod X h hi, carrierEqAbs.smul_eq_smul, invFun_basisVec_mul_invFun_basisVec_smul X h] at r
  have l := (existsAt_eq_gt_oneOne X (i := i) h isUnit_one.neg fun x : Struct13 p => x.1.1).smul
    fun _ _ => X.a (invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d))
  simp only [invFun_basisVec_mul_invFun X h] at l
  exact ((l.symm.box (.aux37 _)).box (.aux37 _)).trans
    (r.trans (((existsAt_eq_gt_oneOne X h isUnit_one _).box (.aux37 _)).box (.aux37 _)))

def ExistsStructFbar (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : Struct50 p m) (n : Struct66 Ω) (D : ℕ) (t : (Fbar p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.field98 = X.ζ (hyp 1 a) ∧
    x = eqMapEndOne (n.tor p D t)⁻¹ • X.ζ B

theorem existsStruct_singleOne (h : Struct44 a b c d) (t : (Fbar p)ˣ) : ExistsStructFbar X a c d (X.singleOneTorInv i a b s D t) :=
  ⟨_, _, X.singleOneTheoremImpEq a, D, t, ⟨aux366 _, le_inf (le178 (by simp [h.ac.symm])) (le178 (by simp [h.ad.symm]))⟩,
    ⟨field175 _ _ _ _, le_inf (field_le_one h.ac.symm h.field31.symm) (field_le_one h.ad.symm h.field34.symm)⟩,
    X.singleOne_eq_basisVec a, X.singleOne_field_eq_one a, rfl⟩

theorem existsStruct_invFun_basisVec_smul (h : Struct44 a b c d) (t : (Fbar p)ˣ) : ExistsStructFbar X a c d (X.a (invFunEqSub a (basisVec b)) • X.singleOneTorInv i a b s D t) := by
  refine ⟨eqEq9 (invFunEqSub a (basisVec b)) (fn287 (basisVec a)), field27 i a b (s + 1), X.theorem4 (invFunEqSub a (basisVec b)) (X.singleOneTheoremImpEq a), D, t,
    ⟨eqEq_iff.2 (aux366 _), ?_⟩,
    ⟨field175 _ _ _ _, le_inf (field_le_one h.ac.symm h.field31.symm) (field_le_one h.ad.symm h.field34.symm)⟩, ?_, ?_, ?_⟩
  · rw [eqEq_eq_one, invFun_one_eq_add]
    exact le_inf (le178 (by simp [h.ac.symm, h.field31.symm]))
      (le178 (by simp [h.ad.symm, h.field34.symm]))
  · rw [← X.smul_eq_eqEq _ (.inl (aux366 _)), ← X.singleOne_eq_basisVec]; rfl
  · rw [← eqEq_invFun_eq2 (basisVec b) (le_refl (hyp 1 a)), ← X.smul_eq_eqEq _ (.inr (atTop4 _ _)), ← X.singleOne_field_eq_one]; rfl
  · rw [ActSysActionStruct.singleOneTorInv, smul_eqMap_tor_inv, X.smul_eq_eqEq _ (.inl (field175 _ _ _ _)), ← eqEq_invFun_smul_basisVec h.field15, one_smul]

variable {X} {x : Ω.F}

theorem atTop_one_struct : AtTopBasisVecMem (hyp 1 c ⊓ hyp 1 d : Struct50 p m) := (atTop4 _ _).aux41 (atTop4 _ _)

theorem ExistsStructFbar.pred5 (h : Struct44 a b c d) (hx : ExistsStructFbar X a c d x) :
    (X.aux34 smulSmul atTop_one_struct (isCompl_smulSmul_one_struct h.cd)).Pred64 x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, field98, rfl⟩ := hx
  have le := fun {N} => X.field133.toMassTotalOfEq.pred18 (N := N) smulSmul atTop_one_struct (isCompl_smulSmul_one_struct h.cd)
  refine Struct66.CommuteAuxDef.pred5 (Struct66.CommuteAuxDef.inv2 (Struct66.commuteAux_aux ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact field98 ▸ X.field133.toMassTotalOfEq.pred11 smulSmul atTop_one_struct (isCompl_smulSmul_one_struct h.cd) (.inr (atTop4 _ _))
      (.inl (smulSmul_le_one h.ac h.ad))

theorem ExistsStructFbar.over (h : Struct44 a b c d) (hx : ExistsStructFbar X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | AndLeOr 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, field98, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : Struct50 p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .twistBy (.inv2 (.aux43 ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact field98 ▸ .zeta (.inr ⟨atTop4 _ _, mem_one_iff_eq_zero.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem existsAt6 (h : Struct44 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, ExistsStructFbar X a c d (x D l))
    (hy : ∀ D l, ExistsStructFbar X a c d (y D l))
    (r : ExistsAtTopDiv p (fun D l => x D l ⊞₂ X.ζ (smulSmulTheorem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (smulSmulTheorem 1 c d))
      fun D l => y D l ⊞₂ X.ζ (smulSmulTheorem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (smulSmulTheorem 1 c d)) : ExistsAtTopDiv p x y := by
  let n := X.aux34 smulSmul atTop_one_struct (isCompl_smulSmul_one_struct h.cd)
  have z : n.Pred64 (X.ζ (smulSmulTheorem (p ^ (m + 1 - i)) c d)) :=
    X.field133.toMassTotalOfEq.pred18 smulSmul atTop_one_struct (isCompl_smulSmul_one_struct h.cd) (.inl smulSmul) (.inl smulSmul_le_smulSmul_one)
  obtain ⟨e, he⟩ := ExistsAtTopDiv.aux340 n.opposite2 (fun D l => n.opposite2.pred83 ((hx D l).pred5 h) z)
    (fun D l => n.opposite2.pred83 ((hy D l).pred5 h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine ActSysActionStruct.aux145 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact smulSmul_zMod_pow_add (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem existsAt4 (hi : i ≤ m) (h : a ≠ b) : X.ExistsAtEqFbar i a b := by
  obtain ⟨c, d, h⟩ := struct24 h
  exact existsAt6 h hi (fun _ _ => existsStruct_invFun_basisVec_smul X h _) (fun _ _ => existsStruct_singleOne X h _) (existsAt_eq_struct_eq X h hi)

end CoreLib.JetTheory.NSExistsStructFbar
