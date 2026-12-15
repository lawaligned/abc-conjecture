module

public import Arithmetic.CoreLib.ModP.UpperEndToNNRealDefToNNGe
public import Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq
import Arithmetic.CoreLib.ModP.IndepPaired

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.EqEq
open MetricCone NSPred10
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n : ℕ}

def IsUniformPairedImpEqGt (x y : OmegaImpZMod W n) : Prop :=
  ∀ L L', IsUniform (paired L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem isUniform_paired_addMul {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂)) (s : ℤ) : IsUniform (paired (addMul E₁ E₂ s) E₂) := by
  obtain ⟨u₁, powMulAddPowAdd, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  obtain ⟨v, h6⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact isUniform_paired_iff_isUniform.2 ⟨v, powMulAddPowAdd, h6⟩

variable {x y z : OmegaImpZMod W n}
theorem IsUniformPairedImpEqGt.smul (h : IsUniformPairedImpEqGt x y) (c : ℝ≥0) : IsUniformPairedImpEqGt (OmegaImpZMod.mul c x) (OmegaImpZMod.mul c y) := fun L L' hL => by
  rw [← smul_eq_smul, ← smul_eq_smul, h L L' hL]

theorem IsUniformPairedImpEqGt.addMul_eq_addMul (h : IsUniformPairedImpEqGt x y) {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (addMul E₁ E₂ s) ⊞₂ y E₂ = x (addMul E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (addMul E₁ E₂ (t + p)) ⊞₂ y E₂ = x (addMul E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (isUniform_paired_addMul hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [addMul]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev fn144 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem IsUniformPairedImpEqGt.eq_addMul2 (h : IsUniformPairedImpEqGt x y) {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂)) (s : ℤ) :
    fn225 x y E₁ E₂ (fn144 p s) = x (addMul E₁ E₂ s) ⊞₂ y E₂ := by
  have line : absInftyEq E₁ E₂ (fn144 p s) = addMul E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [addMul, absInftyEq, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.addMul_eq_addMul hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem IsUniformPairedImpEqGt.trans [W.IsDense] (h : IsUniformPairedImpEqGt x y) (hx : Eqv x) (hy : EqvIsUniformImp y) (hz : Eqv z) (h' : Le y z) :
    IsUniformPairedImpEqGt x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 hL
  have x2 := fun A : Omega → ZMod (p ^ n) => (hz.dependsOnRV u').mono (factorsThru_paired A L')
  have h6 : ∀ {A D}, Pred9 A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.inPolar D t.isUniform3
    have h8 := hy.eqv.dependsOnRV t.isUniform3
    rw [(dist_eq_dist_and_eq t.indep_paired2 n h8 ((hx.dependsOnRV t.isUniform2).mono (factorsThru_paired3 A L')) (x2 A)).2,
      (dist_eq_dist_and_eq t'.indep_paired2 n h8 ((hx.dependsOnRV t'.isUniform2).mono (factorsThru_paired3 _ L')) (x2 _)).2, eq70 (y D),
      eq70 (y D), h A D t.isUniform]
  have move₂ : ∀ {A D}, Pred9 A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.dependsOnRV t.isUniform2).mono (factorsThru_paired3 A L')
    rw [eq70 (x A), (dist_eq_dist_and_eq t.indep_paired2 (hy.inPolar D t.isUniform3) (hy.eqv.dependsOnRV t.isUniform3) (x2 A) fx).2,
      (dist_eq_dist_and_eq t'.indep_paired2 (hy.inPolar _ t'.isUniform3) (hy.eqv.dependsOnRV t'.isUniform3) (x2 A) fx).2,
      h' D L' (isUniform_paired_iff_isUniform.2 ⟨t.isUniform3, u', t.indep2⟩)]
  obtain ⟨D, t⟩ := pred62 u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← h6 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, h6 (t.right fun c => c), move₂ t]
  have f₁ : DependsOnRV (paired L L') (x fun ω => L ω + p * L' ω) :=
    (hx.dependsOnRV t₁.isUniform2).mono (factorsThru (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (paired L L'))
  rw [← dist_eq_zero, ← (dist_eq_dist_and_eq t.indep_paired2 (hy.inPolar D t.isUniform3) (hy.eqv.dependsOnRV t.isUniform3)
    ((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ (x2 L)) ((zeroZero_abs_dependsOnRV_and _).1.box _ ((hx.dependsOnRV u).mono (factorsThru_paired3 L L')) _ (x2 L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def fn6 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => fn144 p (c i)

theorem injective_eq (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => fn144 p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem card_onePoint_zMod_eq_add_one (hc : Function.Injective fun i => (c i : ZMod p)) : (fn6 p c).card = k := by
  classical
  rw [fn6, Finset.card_image_of_injective _ (injective_eq hc), Finset.card_univ, Fintype.card_fin]

theorem ptEmb_eq_fbar_eq (s : ℤ) : ptEmb (K := Fbar p) p (fn144 p s) = ((s : Fbar p) : OnePoint (Fbar p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (Fbar p)) s)

theorem eqGt_eq_eqGt11 {M : FinSystem.{0} (Fbar p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (fn144 p (c i)) = z i) (s : ℤ) : eqGt5 p c z s = eqGtEq5 p (fn6 p c) w (fn144 p s) := by
  classical
  have image : (fn6 p c).map (ptEmb (K := Fbar p) p) =
      Finset.univ.image fun i => ((c i : Fbar p) : OnePoint (Fbar p)) := by
    ext v
    simp [fn6, ptEmb_eq_fbar_eq]
  rw [eqGt5, eqGtEq5, ptEmb_eq_fbar_eq]
  refine (frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_).trans (congrArg (frobLimit p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : Fbar p) : OnePoint (Fbar p)) = v := by simpa using fn94
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← ptEmb_eq_fbar_eq, Function.leftInverse_invFun (ptEmb p).injective]

theorem injective_eq_gt_zeroDef (hp : 7 ≤ p) : Function.Injective fun v => (((zeroDefGe v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, zeroDefGe v < p := fun v => by fin_cases v <;> simp [zeroDefGe] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [zeroDefGe]

theorem eq_gt_zeroDef_eq : fn6 p (fun v => (zeroDefGe v : ℤ)) = zeroFinsetZMod p := by
  ext v
  simp [fn6, zeroFinsetZMod, zeroDefGe, Fin.exists_fin_succ, fn144]

end CoreLib.ModP.EqEq
