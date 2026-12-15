module

public import Arithmetic.CoreLib.JetTheory.SingleOneTheoremImpEq
public import Arithmetic.CoreLib.JetTheory.AtTop

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory.NSExistsStructFbar
open CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : Struct50 p m} {u v : VecPow p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mul_one_eq_one3 (g g' : fn85 p m) (v : VecPow p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem eqEq_eq_one (g : fn85 p m) (v : VecPow p m) : eqEq9 g (fn287 v) = fn287 (g.1 v) := by
  rw [fn287, eqEq_span_eq_span, Set.image_singleton]

theorem invFun_one_eq3 (u : VecPow p m) (h : v a = 0) : (invFunEqSub a u).1 v = v := by rw [invFun_one_eq_add, h, zero_smul, add_zero]

theorem eqEq_invFun_eq2 (u : VecPow p m) (h : N ≤ hyp 1 a) : eqEq9 (invFunEqSub a u) N = N := by
  ext v
  refine ⟨?_, fun fn94 => ⟨v, fn94, invFun_one_eq3 u (mem_one_iff_eq_zero.1 (h fn94))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (invFun_one_eq3 u (mem_one_iff_eq_zero.1 (h hw))).symm ▸ hw

theorem invFun_sub_eq_invFun (a : ℕ) (u : VecPow p m) : invFunEqSub a (-u) = (invFunEqSub a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← invFun_add_eq_invFun, neg_add_cancel, invFun_zero_vecPow_eq])

theorem eqEq_invFun_eq (h : ∀ v ∈ N, v a • u.erase a ∈ N) : eqEq9 (invFunEqSub a u) N = N := by
  refine le_antisymm ?_ fun v fn94 => ⟨(invFunEqSub a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [invFun_one_eq_add, Finsupp.erase_neg, smul_neg]
    exact N.add_mem fn94 (N.neg_mem (h v fn94))
  · change (invFunEqSub a u * invFunEqSub a (-u)).1 v = v
    rw [invFun_sub_eq_invFun, mul_inv_cancel]; rfl

theorem eq_zero_of_mem_supportedAbs {w : ℤ} : v ∈ supportedAbsEq p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem eqEq_invFun (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    EqEqSupportedAbsEq (invFunEqSub a (q • basisVec b : VecPow p m)) k k := fun w => by
  refine eqEq_invFun_eq fun v fn94 => eq_zero_of_mem_supportedAbs.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [eq_zero_of_mem_supportedAbs.1 fn94 a ha]

theorem pred46 {w : ℤ} (h : N ≤ supportedAbsEq p m k w) : Pred35 k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem pred7 (h : Pred35 k N) (h' : Pred35 k N') : Pred35 k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem pred_single_one (h : N ≤ hyp 1 a) : Pred35 (Finsupp.single a 1) N := by
  refine pred46 (w := 0) fun v fn94 => eq_zero_of_mem_supportedAbs.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact mem_one_iff_eq_zero.1 (h fn94)

theorem pred50 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : Pred35 k (fn287 (q • basisVec a : VecPow p m)) := by
  refine pred46 (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (eq_zero_of_mem_supportedAbs.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem field_eq_zMod_pow (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : field27 i a b s =
    fn287 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVec a + s • basisVec b)) ⊔ fn287 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVec b) := by
  simp only [field27, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem aux366 (v : VecPow p m) : (fn287 v).FG := Submodule.fg_span_singleton v
theorem field175 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (field27 i a b s).FG := (aux366 _).sup (aux366 _)
theorem le178 (h : v c = 0) : fn287 v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (mem_one_iff_eq_zero.2 h)
theorem field_le_one (ha : c ≠ a) (hb : c ≠ b) : field27 i a b s ≤ hyp 1 c :=
  sup_le (le178 (by simp [ha, hb])) (le178 (by simp [hb]))

theorem pred_field_zero_zMod (k : ℕ →₀ ℤ) : Pred35 k (field27 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [field_eq_zMod_pow, zero_smul, add_zero]
  exact pred7 (pred50 _ _ _) (pred50 _ _ _)

theorem eqEq_invFun_smul_basisVec (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    eqEq9 (invFunEqSub a (q • basisVec b)) (field27 i a b s) = field27 i a b (s + q) := by
  have e : (basisVec a + s • basisVec b : VecPow p m) a = 1 := by simp [h]
  rw [field_eq_zMod_pow, field_eq_zMod_pow, eqEq_eq_eqEq4, eqEq_eq_one, eqEq_eq_one, map_smul, map_smul, invFun_one_eq3 (v := basisVec b) _ (by simp [h]), invFun_one_eq_add, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def smulSmulTheorem (q : ZMod (p ^ (m + 1))) (c d : ℕ) : Struct50 p m := fn287 (q • basisVec c) ⊔ fn287 (q • basisVec d)

theorem smulSmul : (smulSmulTheorem q c d).FG := (aux366 _).sup (aux366 _)
theorem pred_smulSmul (k : ℕ →₀ ℤ) : Pred35 k (smulSmulTheorem q c d) := pred7 (pred50 _ _ _) (pred50 _ _ _)
theorem smulSmul_le_one (hc : a ≠ c) (hd : a ≠ d) : smulSmulTheorem q c d ≤ hyp 1 a :=
  sup_le (le178 (by simp [hc])) (le178 (by simp [hd]))
theorem mem_iff_exists_zMod {w : VecPow p m} : w ∈ fn287 u ⊔ fn287 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem smulSmul_le_smulSmul_one : smulSmulTheorem q c d ≤ smulSmulTheorem 1 c d := by
  simp only [smulSmulTheorem, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_smulSmul_one_iff (h : c ≠ d) : v ∈ smulSmulTheorem 1 c d ↔ v c • basisVec c + v d • basisVec d = v := by
  simp only [smulSmulTheorem, one_smul, mem_iff_exists_zMod]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem isCompl_smulSmul_one_struct (h : c ≠ d) : IsCompl (smulSmulTheorem 1 c d : Struct50 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v fn94 hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (mem_smulSmul_one_iff h).1 fn94, mem_one_iff_eq_zero.1 hv'.1, mem_one_iff_eq_zero.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • basisVec c + v d • basisVec d, ?_, v - (v c • basisVec c + v d • basisVec d), ⟨?_, ?_⟩, by abel⟩
    · exact (mem_smulSmul_one_iff h).2 (by simp [h, h.symm])
    · exact mem_one_iff_eq_zero.2 (by simp [h])
    · exact mem_one_iff_eq_zero.2 (by simp [h.symm])

theorem smulSmul_zMod_pow_add (c d i : ℕ) : (smulSmulTheorem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : Struct50 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), addMul (ModP.absEqGt 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem eqEq_invFun_basisVec_smulSmul (h : c ≠ d) : eqEq9 (invFunEqSub c (basisVec d)) (smulSmulTheorem q c d) = smulSmulTheorem q c d := by
  refine eqEq_invFun_eq fun v fn94 => ?_
  obtain ⟨x, y, rfl⟩ := mem_iff_exists_zMod.1 fn94
  exact mem_iff_exists_zMod.2 ⟨0, x, by simp [h]⟩

structure Struct44 (a b c d : ℕ) : Prop where
  field15 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  field31 : b ≠ c
  field34 : b ≠ d
  cd : c ≠ d

theorem Struct44.symm (h : Struct44 a b c d) : Struct44 c d a b := ⟨h.cd, h.ac.symm, h.field31.symm, h.ad.symm, h.field34.symm, h.field15⟩
theorem struct24 (h : a ≠ b) : ∃ c d, Struct44 a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def invFunSmulBasisVec (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : fn85 p m := invFunEqSub c (q • basisVec a) * invFunEqSub d (q • basisVec b)

theorem invFun_one_eq_add_mul_smul_basisVec (h : Struct44 a b c d) (v : VecPow p m) :
    (invFunSmulBasisVec q a b c d).1 v = v + (v c * q) • basisVec a + (v d * q) • basisVec b := by
  obtain ⟨field15, ac, ad, field31, field34, cd⟩ := h
  rw [invFunSmulBasisVec, mul_one_eq_one3, invFun_one_eq_add, invFun_one_eq_add, Finsupp.erase_of_notMem_support (by simp [field34.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • basisVec b : VecPow p m) c = v c := by simp [field31.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem invFun_basisVec_mul_invFun_basisVec_mul_invFun (h : Struct44 a b c d) :
    invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d) * invFunSmulBasisVec q a b c d = invFunSmulBasisVec q a b c d * (invFunEqSub a (basisVec b) * invFunEqSub c (basisVec d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_one_eq_one3, invFun_one_eq_add_mul_smul_basisVec h, invFun_one_eq_add]
  obtain ⟨field15, ac, ad, field31, field34, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := basisVec b) (by simp [field15]),
    Finsupp.erase_of_notMem_support (f := basisVec d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, field31, field34, field15.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem eqEq_invFun_zMod_pow3 (h : Struct44 a b c d) : eqEq9 (invFunSmulBasisVec ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (field27 0 c d s) =
    fn287 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVec a + s • basisVec b) + (basisVec c + s • basisVec d)) ⊔
      fn287 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVec b + (p : ZMod (p ^ (m + 1))) • basisVec d) := by
  rw [field_eq_zMod_pow, eqEq_eq_eqEq4, eqEq_eq_one, eqEq_eq_one, invFun_one_eq_add_mul_smul_basisVec h, invFun_one_eq_add_mul_smul_basisVec h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem eqEq_invFun_zMod_pow_add_one_pow (h : Struct44 a b c d) :
    ((eqEq9 (invFunSmulBasisVec ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (field27 0 c d s)).map (subLsingleComp c)).map (subLsingleComp d) = field27 i a b s := by
  rw [eqEq_invFun_zMod_pow3 h, field_eq_zMod_pow]
  simp only [Submodule.map_sup, fn287, Submodule.map_span, Set.image_singleton]
  obtain ⟨field15, ac, ad, field31, field34, cd⟩ := h
  congr 3 <;> simp [subLsingleComp, ac.symm, ad.symm, field31.symm, field34.symm, cd, cd.symm]
  abel

theorem add_eq3 (h : v ∈ N) : fn287 (u + v) ⊔ N = fn287 u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem eqEq_invFun_zMod_pow2 (h : Struct44 a b c d) :
    eqEq9 (invFunSmulBasisVec ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (field27 0 c d s) ⊔ smulSmulTheorem 1 c d = field27 i a b s ⊔ smulSmulTheorem 1 c d := by
  rw [eqEq_invFun_zMod_pow3 h, field_eq_zMod_pow, sup_sup_distrib_right, sup_sup_distrib_right (c := smulSmulTheorem 1 c d), add_eq3, add_eq3]
  · exact mem_iff_exists_zMod.2 ⟨0, p, by simp⟩
  · exact mem_iff_exists_zMod.2 ⟨1, s, by simp⟩

theorem zMod_pow_add_one_pow_add_one (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem zMod_pow_add_one5 (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem eqEq_invFun_zMod_pow (h : Struct44 a b c d) (hi : i ≤ m) :
    eqEq9 (invFunSmulBasisVec ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (field27 0 c d s) ⊓ smulSmulTheorem 1 c d =
      smulSmulTheorem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := zMod_pow_add_one5 (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [eqEq_invFun_zMod_pow3 h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) smulSmul_le_smulSmul_one)
  · rintro v ⟨fn94, hC⟩
    obtain ⟨x, y, rfl⟩ := mem_iff_exists_zMod.1 fn94
    have ha := mem_one_iff_eq_zero.1 (smulSmul_le_one h.ac h.ad hC)
    have hb := mem_one_iff_eq_zero.1 (smulSmul_le_one h.field31 h.field34 hC)
    obtain ⟨field15, ac, ad, field31, field34, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, field15, field15.symm, ac.symm,
      ad.symm, field31.symm, field34.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := zMod_pow_add_one_pow_add_one (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := zMod_pow_add_one_pow_add_one (hi.trans m.le_succ) hb'
    refine mem_iff_exists_zMod.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • basisVec c - hy • basisVec d - ha' • basisVec a - hb' • basisVec b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_iff_exists_zMod.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • basisVec a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_iff_exists_zMod.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • basisVec b

theorem field_smulSmul_one_eq (h : Struct44 a b c d) : (field27 i a b s ⊔ smulSmulTheorem q c d) ⊓ smulSmulTheorem 1 c d = smulSmulTheorem q c d := by
  have e : field27 i a b s ⊓ smulSmulTheorem 1 c d = ⊥ := ((isCompl_smulSmul_one_struct h.cd).disjoint.symm.mono_left
    (le_inf (field_le_one h.ac.symm h.field31.symm) (field_le_one h.ad.symm h.field34.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ smulSmul_le_smulSmul_one, e, sup_bot_eq]

end CoreLib.JetTheory.NSExistsStructFbar
