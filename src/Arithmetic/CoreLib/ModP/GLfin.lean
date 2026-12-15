module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.ModP.DualEqOneZero
import Arithmetic.CoreLib.ModP.RepEqZeroIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable (p : ℕ) [Fact p.Prime]
abbrev Vec := ℕ →₀ ZMod p
abbrev Covec := Module.Dual (ZMod p) (Vec p)
def e (n : ℕ) : Vec p := Finsupp.single n 1
def coordFn (n : ℕ) : Covec p := Finsupp.lapply n
theorem mul_eq7 {g h : Vec p ≃ₗ[ZMod p] Vec p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem inv_eq3 {g : Vec p ≃ₗ[ZMod p] Vec p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def GLfin : Subgroup (Vec p ≃ₗ[ZMod p] Vec p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := mul_eq7 p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := inv_eq3 p
def IsFinCovec (φ : Covec p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev aux49 (g : GLfin p) (φ : Covec p) : Covec p := φ ∘ₗ g.1.symm.toLinearMap
def absInftyEqGtOne : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def absInftyEqGtCoordFn : OnePoint (ZMod p) → Covec p
  | OnePoint.infty => coordFn p 0
  | (s : ZMod p) => s • coordFn p 0 - coordFn p 1

private theorem eq187 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : Vec p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem GLfin.eq187 {g h : GLfin p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (CoreLib.ModP.eq187 H))

private theorem coordFn_eq (n : ℕ) (v : Vec p) : coordFn p n v = v n := rfl

private theorem aux_eq_one_symm (g : GLfin p) (φ : Covec p) (v : Vec p) : aux49 g φ v = φ (g.1.symm v) := rfl

private theorem aux_eq_iff_one {g : GLfin p} {φ ψ : Covec p} : aux49 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [aux_eq_one_symm, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [aux_eq_one_symm, ← h, LinearEquiv.apply_symm_apply]

private theorem aux_eq7 {g : GLfin p} {φ ψ : Covec p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    aux49 g φ = ψ :=
  aux_eq_iff_one.2 (LinearMap.congr_fun (eq187 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem aux_mul_eq_aux (g h : GLfin p) (φ : Covec p) : aux49 (g * h) φ = aux49 g (aux49 h φ) := rfl

private theorem eq_zero23 (v : Vec p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem ne_zero12 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem coordFn_eq_one_zero (i j : ℕ) : coordFn p i (e p j) = if i = j then 1 else 0 := by
  simp [coordFn, e, Finsupp.single_apply, eq_comm]
theorem isFinCovec_coordFn (n : ℕ) : IsFinCovec p (coordFn p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem IsFinCovec.aux49 {φ : Covec p} (h : IsFinCovec p φ) (g : GLfin p) : IsFinCovec p (aux49 g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (aux_eq_iff_one.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, inv_eq3 p g.2] with n h₁ h₂
  rw [aux_eq_one_symm, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem IsFinCovec.smul {φ : Covec p} (h : IsFinCovec p φ) {c : ZMod p} (hc : c ≠ 0) : IsFinCovec p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def projOneSmulRight : (Fin 2 → ZMod p) →ₗ[ZMod p] Vec p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def coordFnOneCoordFn : Vec p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordFn p 1, coordFn p 0]

private theorem projOne_eq_one_smul (x : Fin 2 → ZMod p) : projOneSmulRight x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem coordFn_projOne_eq (x : Fin 2 → ZMod p) : coordFnOneCoordFn (projOneSmulRight x) = x := by
  ext i
  fin_cases i <;> simp [coordFnOneCoordFn, projOne_eq_one_smul]

private theorem coordFn_eq_zero {n : ℕ} (hn : 2 ≤ n) : coordFnOneCoordFn (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [coordFnOneCoordFn] <;> omega

private theorem coordFn_projOne_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : coordFn p n (projOneSmulRight x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [projOne_eq_one_smul, h₀, h₁]

private theorem absInfty_eq (s : OnePoint (ZMod p)) : absInftyEqGtOne s = projOneSmulRight (GenImpFin.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [projOne_eq_one_smul]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [projOne_eq_one_smul]

private theorem absInfty_eq_rep_coordFn (s : OnePoint (ZMod p)) (v : Vec p) :
    absInftyEqGtCoordFn s v = GenImpFin.fn44 (GenImpFin.rep s) (coordFnOneCoordFn v) := by
  induction s using OnePoint.rec
  · change coordFn p 0 v = _
    simp [coordFnOneCoordFn, GenImpFin.fn44]
  · rename_i s
    change (s • coordFn p 0 - coordFn p 1) v = _
    simp [coordFnOneCoordFn, GenImpFin.fn44]

private theorem absInfty_eq_zero_iff {s t : OnePoint (ZMod p)} : absInftyEqGtCoordFn s (absInftyEqGtOne t) = 0 ↔ s = t := by
  rw [absInfty_eq_rep_coordFn, absInfty_eq, coordFn_projOne_eq, GenImpFin.rep_eq_zero_iff]

private theorem ne10 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem absInfty_ne_zero2 (s : OnePoint (ZMod p)) : absInftyEqGtOne s ≠ 0 := by
  obtain ⟨t, ht⟩ := ne10 s
  exact fun h => ht (absInfty_eq_zero_iff.1 (by rw [h, map_zero]))
theorem isFinCovec_absInfty (s : OnePoint (ZMod p)) : IsFinCovec p (absInftyEqGtCoordFn s) := by
  obtain ⟨t, ht⟩ := ne10 s
  refine ⟨fun h => ht (absInfty_eq_zero_iff.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [absInfty_eq_rep_coordFn, coordFn_eq_zero hn, GenImpFin.fn44]
theorem absInfty_eq_zero_iff_eq {s t : OnePoint (ZMod p)} : absInftyEqGtCoordFn s (absInftyEqGtOne t) = 0 ↔ s = t := absInfty_eq_zero_iff
theorem GLfin.aux_coordFn_eq_coordFn (g : GLfin p) : ∀ᶠ n in atTop, aux49 g (coordFn p n) = coordFn p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => eq_zero23 _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn h6
  refine aux_eq7 fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [coordFn_eq, hn i (Finset.mem_range.2 hi), coordFn_eq_one_zero, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem GLfin.eq89 {n : ℕ} (v w : Fin n → Vec p) (φ ψ : Fin n → Covec p)
    (hφ : ∀ i, IsFinCovec p (φ i)) (hψ : ∀ i, IsFinCovec p (ψ i))
    (h8 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h9 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h10 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : GLfin p, ∀ i, g.1 (v i) = w i ∧ CoreLib.ModP.aux49 g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := GenImpFin.eq89 v w φ ψ h8 h9 hφw h10
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem GLfin.eq339 {n : ℕ} (v : Fin n → Vec p) (φ : Fin n → Covec p) (hφ : ∀ i, IsFinCovec p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : GLfin p, ∀ i : Fin n, g.1 (e p i) = v i ∧ aux49 g (coordFn p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => eq_zero23 (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have h8 : ∀ i j : Fin n, coordFn p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := GLfin.eq89 (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => coordFn p i) (fun i => coordFn p (N + i)) (fun i => isFinCovec_coordFn _) (fun i => isFinCovec_coordFn _)
    (fun i j => by simp [Fin.ext_iff]) h8
    (fun i j => by rw [coordFn_eq_one_zero, ite_eq_right (by omega)]) (fun i j => by rw [coordFn_eq_one_zero, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := GLfin.eq89 (fun i : Fin n => e p (N + i)) v (fun i => coordFn p (N + i)) φ
    (fun i => isFinCovec_coordFn _) hφ h8 h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [aux_mul_eq_aux, (hg₁ i).2, (hg₂ i).2]

private theorem eq506 (φ : Covec p) (N : ℕ) : ∃ ψ : Covec p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : Vec p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v fn94 => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := eq187 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (fn94 n h)), ← hφ]

theorem covec_isFinCovec_and_eq {n : ℕ} (v : Fin n → Vec p) (fn94 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → Covec p, (∀ i, IsFinCovec p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := GenImpFin.dual_eq_one_zero v fn94
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eq_zero23 (v i))
  choose ψ hfin hψ using fun i => eq506 (φ i) N
  have h8 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using h8 i i, hfin i⟩, h8⟩
theorem vec_eq_one_zero {n : ℕ} (φ : Fin n → Covec p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → Vec p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := GenImpFin.eq_one_zero_of_exists φ hφ
theorem GLfin.eq_and_eq_and_eq_and_eq {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : GLfin p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ aux49 g (coordFn p n) = coordFn p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (absInftyEqGtOne c) = r • absInftyEqGtOne (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ aux49 g (absInftyEqGtCoordFn c) = r • absInftyEqGtCoordFn (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := GenImpFin.smul_eq_and_smul h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := GenImpFin.mul_equiv_eq_add (coordFn_projOne_eq (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + projOneSmulRight (γ.val.mulVec (coordFnOneCoordFn v) - coordFnOneCoordFn v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, coordFn_eq_zero hn]
  have hpr : ∀ v, coordFnOneCoordFn (ρ A v) = γ.val.mulVec (coordFnOneCoordFn v) := fun v => by
    rw [hA, map_add, coordFn_projOne_eq, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, aux_eq_iff_one.2 fun v => ?_⟩, fun c => ?_⟩
  · change coordFn p n (ρ A v) = _
    rw [hA, map_add, coordFn_projOne_eq_zero hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := GenImpFin.ne_zero_and_mul γ c
  have h8 : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr h8, aux_eq_iff_one.2 fun v => ?_⟩
  · change ρ A (absInftyEqGtOne c) = r • absInftyEqGtOne (γ • c)
    rw [hA, absInfty_eq, absInfty_eq, coordFn_projOne_eq, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * absInftyEqGtCoordFn (γ • c) (ρ A v) = _
    have := GenImpFin.mul_eq_mul11 γ.val (GenImpFin.rep c) (coordFnOneCoordFn v)
    rw [hγ, GenImpFin.smul_eq_mul5] at this
    rw [absInfty_eq_rep_coordFn, absInfty_eq_rep_coordFn, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ h8]

theorem domLCongr_eq_zMod_eq (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ GLfin p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def theoremAtTopSwap (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : GLfin p := ⟨_, domLCongr_eq_zMod_eq σ h⟩
theorem swap_eq (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def theoremAtSwapTheorem (p : ℕ) [Fact p.Prime] (i j : ℕ) : GLfin p := theoremAtTopSwap (Equiv.swap i j) (swap_eq i j)
@[simp] theorem theoremAt_eq_one_eq (σ h n) : (theoremAtTopSwap (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [theoremAtTopSwap, e]
@[simp] theorem aux_theoremAt_eq_coordFn (σ h n) : aux49 (theoremAtTopSwap (p := p) σ h) (coordFn p n) = coordFn p (σ n) :=
  aux_eq7 fun m => by simp

def lmapDomainDefCovec (ι : ℕ ↪ ℕ) : Vec p →ₗ[ZMod p] Vec p := Finsupp.lmapDomain _ _ ι
def fn174 (ι : ℕ ↪ ℕ) (φ : Covec p) : Covec p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def succSucc_injectiveTheorem : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem succSucc_eq_add_one (n : ℕ) : succSucc_injectiveTheorem n = n + 1 := rfl
private def lcomapDomainInjectiveTheorem (ι : ℕ ↪ ℕ) : Vec p →ₗ[ZMod p] Vec p := Finsupp.lcomapDomain ι ι.injective

private theorem lcomapDomain_eq (ι : ℕ ↪ ℕ) (v : Vec p) (n : ℕ) : lcomapDomainInjectiveTheorem ι v n = v (ι n) := rfl

private theorem lcomapDomain_lmapDomain_eq (ι : ℕ ↪ ℕ) (v : Vec p) : lcomapDomainInjectiveTheorem ι (lmapDomainDefCovec ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem lcomapDomain_eq_zero (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : lcomapDomainInjectiveTheorem ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem eq_lcomapDomain (ι : ℕ ↪ ℕ) (φ : Covec p) (v : Vec p) : fn174 ι φ v = φ (lcomapDomainInjectiveTheorem ι v) := rfl

private theorem eq_zero88 (ι : ℕ ↪ ℕ) (φ : Covec p) {n : ℕ} (h : n ∉ Set.range ι) : fn174 ι φ (e p n) = 0 := by
  rw [eq_lcomapDomain, lcomapDomain_eq_zero ι h, map_zero]

private theorem coordFn_lmapDomain_eq_zero (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : Vec p) : coordFn p n (lmapDomainDefCovec ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem aux98 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem lmapDomain_eq (ι : ℕ ↪ ℕ) (n) : lmapDomainDefCovec ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem coordFn_eq_coordFn (ι : ℕ ↪ ℕ) (n) : fn174 ι (coordFn p n) = coordFn p (ι n) :=
  LinearMap.ext fun v => lcomapDomain_eq ι v n
@[simp] theorem lmapDomain_eq2 (ι : ℕ ↪ ℕ) (φ : Covec p) (v) : fn174 ι φ (lmapDomainDefCovec ι v) = φ v := by
  rw [eq_lcomapDomain, lcomapDomain_lmapDomain_eq]
theorem injective4 (ι : ℕ ↪ ℕ) : Function.Injective (lmapDomainDefCovec (p := p) ι) :=
  Function.LeftInverse.injective (lcomapDomain_lmapDomain_eq ι)
theorem IsFinCovec.fn174 {φ : Covec p} (h : IsFinCovec p φ) (ι : ℕ ↪ ℕ) : IsFinCovec p (fn174 ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), aux98 ι ?_ fun n hn => eq_zero88 ι φ hn⟩
  · rw [← lmapDomain_eq2 ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← lmapDomain_eq, lmapDomain_eq2, hn]
theorem mul_gLfin_one_lmapDomain (ι : ℕ ↪ ℕ) : ∃ ρ : GLfin p →* GLfin p, ∀ g,
    (∀ v, (ρ g).1 (lmapDomainDefCovec ι v) = lmapDomainDefCovec ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := GenImpFin.mul_equiv_eq_add (lcomapDomain_lmapDomain_eq (p := p) ι)
  have h8 : ∀ g v, ρ g (lmapDomainDefCovec ι v) = lmapDomainDefCovec ι (g v) := fun g v => by
    rw [hρ, lcomapDomain_lmapDomain_eq, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, lcomapDomain_eq_zero ι hn]
  have hmem : ∀ g : GLfin p, ρ g.1 ∈ GLfin p := fun g => by
    refine aux98 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← lmapDomain_eq, h8, hn]
  exact ⟨(ρ.comp (GLfin p).subtype).codRestrict _ hmem, fun g => ⟨h8 g.1, hout g.1⟩⟩
def theoremGLfinOne (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : GLfin p →* GLfin p := (mul_gLfin_one_lmapDomain ι).choose
theorem theoremG_one_lmapDomain_eq (ι : ℕ ↪ ℕ) (g : GLfin p) (v) : (theoremGLfinOne p ι g).1 (lmapDomainDefCovec ι v) = lmapDomainDefCovec ι (g.1 v) :=
  ((mul_gLfin_one_lmapDomain ι).choose_spec g).1 v
theorem theoremG_one_eq (ι : ℕ ↪ ℕ) (g : GLfin p) {n} (h : n ∉ Set.range ι) : (theoremGLfinOne p ι g).1 (e p n) = e p n :=
  ((mul_gLfin_one_lmapDomain ι).choose_spec g).2 n h
theorem aux_theoremG_eq_aux (ι : ℕ ↪ ℕ) (g : GLfin p) (φ) : aux49 (theoremGLfinOne p ι g) (fn174 ι φ) = fn174 ι (aux49 g φ) := by
  refine aux_eq7 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← lmapDomain_eq, theoremG_one_lmapDomain_eq, lmapDomain_eq2, lmapDomain_eq2, aux_eq_one_symm, LinearEquiv.symm_apply_apply]
  · rw [theoremG_one_eq ι g h, eq_zero88 ι _ h, eq_zero88 ι _ h]
theorem aux_theoremG_coordFn_eq (ι : ℕ ↪ ℕ) (g : GLfin p) {n} (h : n ∉ Set.range ι) :
    aux49 (theoremGLfinOne p ι g) (coordFn p n) = coordFn p n := by
  refine aux_eq7 fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← lmapDomain_eq, theoremG_one_lmapDomain_eq, coordFn_lmapDomain_eq_zero ι h, coordFn_lmapDomain_eq_zero ι h]
  · rw [theoremG_one_eq ι g hm]
private theorem theoremG_eq {ι : ℕ ↪ ℕ} {g h : GLfin p} (h₁ : ∀ n, h.1 (e p (ι n)) = lmapDomainDefCovec ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : theoremGLfinOne p ι g = h := by
  refine GLfin.eq187 fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← lmapDomain_eq, theoremG_one_lmapDomain_eq]
  · rw [h₂ n hn, theoremG_one_eq ι g hn]
theorem theoremG_theoremAt_eq_theoremAt (ι : ℕ ↪ ℕ) (i j) : theoremGLfinOne p ι (theoremAtSwapTheorem p i j) = theoremAtSwapTheorem p (ι i) (ι j) := by
  refine theoremG_eq (fun n => ?_) fun n hn => ?_
  · rw [theoremAtSwapTheorem, theoremAtSwapTheorem, theoremAt_eq_one_eq, theoremAt_eq_one_eq, lmapDomain_eq, ι.injective.swap_apply]
  · rw [theoremAtSwapTheorem, theoremAt_eq_one_eq, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem not_mem_range_succSucc_iff {n : ℕ} : n ∉ Set.range succSucc_injectiveTheorem ↔ n = 0 := by
  cases n <;> simp

private theorem lmapDomain_succSucc_lcomapDomain_succSucc {v : Vec p} (h : coordFn p 0 v = 0) : lmapDomainDefCovec succSucc_injectiveTheorem (lcomapDomainInjectiveTheorem succSucc_injectiveTheorem v) = v := by
  ext n
  cases n with
  | zero => exact (coordFn_lmapDomain_eq_zero succSucc_injectiveTheorem (not_mem_range_succSucc_iff.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (lcomapDomain_lmapDomain_eq succSucc_injectiveTheorem (lcomapDomainInjectiveTheorem succSucc_injectiveTheorem v)) n

theorem theoremG_succSucc_eq (g : GLfin p) (h : g.1 (e p 0) = e p 0) (h' : aux49 g (coordFn p 0) = coordFn p 0) :
    ∃ g', theoremGLfinOne p succSucc_injectiveTheorem g' = g := by
  have h0 : ∀ v, coordFn p 0 (lmapDomainDefCovec succSucc_injectiveTheorem v) = 0 := coordFn_lmapDomain_eq_zero succSucc_injectiveTheorem (not_mem_range_succSucc_iff.2 rfl)
  have hg : ∀ v, lmapDomainDefCovec succSucc_injectiveTheorem (lcomapDomainInjectiveTheorem succSucc_injectiveTheorem (g.1 (lmapDomainDefCovec succSucc_injectiveTheorem v))) = g.1 (lmapDomainDefCovec succSucc_injectiveTheorem v) := fun v =>
    lmapDomain_succSucc_lcomapDomain_succSucc ((aux_eq_iff_one.1 h' _).trans (h0 v))
  have hg' : ∀ v, lmapDomainDefCovec succSucc_injectiveTheorem (lcomapDomainInjectiveTheorem succSucc_injectiveTheorem (g.1.symm (lmapDomainDefCovec succSucc_injectiveTheorem v))) = g.1.symm (lmapDomainDefCovec succSucc_injectiveTheorem v) := fun v =>
    lmapDomain_succSucc_lcomapDomain_succSucc ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : Vec p ≃ₗ[ZMod p] Vec p := LinearEquiv.ofLinearMap (lcomapDomainInjectiveTheorem succSucc_injectiveTheorem ∘ₗ g.1.toLinearMap ∘ₗ lmapDomainDefCovec succSucc_injectiveTheorem)
    (lcomapDomainInjectiveTheorem succSucc_injectiveTheorem ∘ₗ g.1.symm.toLinearMap ∘ₗ lmapDomainDefCovec succSucc_injectiveTheorem)
    (LinearMap.ext fun v => by simp [hg', lcomapDomain_lmapDomain_eq]) (LinearMap.ext fun v => by simp [hg, lcomapDomain_lmapDomain_eq])
  have hA : ∀ v, lmapDomainDefCovec succSucc_injectiveTheorem (A v) = g.1 (lmapDomainDefCovec succSucc_injectiveTheorem v) := hg
  refine ⟨⟨A, ?_⟩, theoremG_eq (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact injective4 succSucc_injectiveTheorem (by rw [hA, lmapDomain_eq, succSucc_eq_add_one, hn])
  · rw [← lmapDomain_eq, ← hA]
  · rw [not_mem_range_succSucc_iff.1 hn, h]

private theorem aux93 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, swap_eq (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem not_mem_range_or_exists {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem theoremAt_one_eq_lmapDomain {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : Vec p}
    (fn94 : ∀ m ≥ n, v m = 0) : (theoremAtTopSwap σ hfin).1 v = lmapDomainDefCovec ι v := by
  have h : (theoremAtTopSwap (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    eq187 fun m => (theoremAt_eq_one_eq σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (fn94 m hnm)

theorem and4 (ι : ℕ ↪ ℕ) : ∃ c : ℕ → GLfin p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = lmapDomainDefCovec ι v) ∧
    (∀ φ, IsFinCovec p φ → ∀ᶠ n in atTop, aux49 (c n) φ = fn174 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = theoremGLfinOne p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ aux49 (c n) (coordFn p (f n)) = coordFn p m := by
  choose σ hfin hσ using aux93 ι
  refine ⟨fun n => theoremAtTopSwap (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (eq_zero23 v)] with n hn
    exact theoremAt_one_eq_lmapDomain (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine aux_eq7 fun k => ?_
    rw [theoremAt_eq_one_eq]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← lmapDomain_eq, lmapDomain_eq2]
    rcases not_mem_range_or_exists (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [eq_zero88 ι φ h, hn k hk]
    · rw [h, ← lmapDomain_eq, lmapDomain_eq2, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (eq_zero23 _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn h6
    rw [mul_inv_eq_iff_eq_mul]
    refine GLfin.eq187 fun k => ?_
    change (theoremAtTopSwap (σ n) (hfin n)).1 (g.1 (e p k)) = (theoremGLfinOne p ι g).1 ((theoremAtTopSwap (σ n) (hfin n)).1 (e p k))
    rw [theoremAt_eq_one_eq]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← lmapDomain_eq, theoremG_one_lmapDomain_eq]
      rcases lt_or_ge k N with h8 | h8
      · exact theoremAt_one_eq_lmapDomain (hfin n) (hσ n) (hn k (Finset.mem_range.2 h8))
      · rw [hN k h8, theoremAt_eq_one_eq, lmapDomain_eq, hσ n k hk]
    rw [hN k (h6.trans hk), theoremAt_eq_one_eq]
    rcases not_mem_range_or_exists (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [theoremG_one_eq ι g h]
    · rw [h, ← lmapDomain_eq, theoremG_one_lmapDomain_eq, hN j (h6.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def linearCombinationZModTheorem (u : Vec p) : Covec p := Finsupp.linearCombination (ZMod p) u

private theorem linearCombination_eq2 (u : Vec p) (n : ℕ) : linearCombinationZModTheorem u (e p n) = u n := by simp [linearCombinationZModTheorem, e]

private theorem injective_linearCombination_eq : Function.Injective (linearCombinationZModTheorem (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← linearCombination_eq2, h, linearCombination_eq2]

private theorem linearCombination_zero_vec_eq : linearCombinationZModTheorem (0 : Vec p) = 0 := eq187 fun n => linearCombination_eq2 0 n

private theorem linearCombination_eq {φ : Covec p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, linearCombinationZModTheorem u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, eq187 fun n => linearCombination_eq2 _ n⟩

theorem linearCombination_eq_of_exists_vec (φ : Covec p) : ∃ u : Vec p, IsFinCovec p φ → linearCombinationZModTheorem u = φ := by
  by_cases h : IsFinCovec p φ
  · exact (linearCombination_eq h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def theoremCovecIsFinCovec (φ : Covec p) : Vec p := (linearCombination_eq_of_exists_vec φ).choose
theorem linearCombination_theoremCovec_eq {φ : Covec p} (h : IsFinCovec p φ) : linearCombinationZModTheorem (theoremCovecIsFinCovec φ) = φ := (linearCombination_eq_of_exists_vec φ).choose_spec h
theorem isFinCovec_linearCombination {u : Vec p} (h : u ≠ 0) : IsFinCovec p (linearCombinationZModTheorem u) :=
  ⟨fun h₀ => h (injective_linearCombination_eq (h₀.trans linearCombination_zero_vec_eq.symm)),
    (eq_zero23 u).mono fun n hn => (linearCombination_eq2 u n).trans hn⟩
theorem theoremCovec_linearCombination_eq {u : Vec p} (h : u ≠ 0) : theoremCovecIsFinCovec (linearCombinationZModTheorem u) = u :=
  injective_linearCombination_eq (linearCombination_theoremCovec_eq (isFinCovec_linearCombination h))
theorem theoremCovec_ne_zero {φ : Covec p} (h : IsFinCovec p φ) : theoremCovecIsFinCovec φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← linearCombination_theoremCovec_eq h, h₀, linearCombination_zero_vec_eq])
theorem linearCombination_add_eq_linearCombination (u v : Vec p) : linearCombinationZModTheorem (u + v) = linearCombinationZModTheorem u + linearCombinationZModTheorem v :=
  eq187 fun n => by simp [linearCombination_eq2]
theorem linearCombination_smul_eq_smul (c : ZMod p) (u : Vec p) : linearCombinationZModTheorem (c • u) = c • linearCombinationZModTheorem u :=
  eq187 fun n => by simp [linearCombination_eq2]
@[simp] theorem linearCombination_eq_coordFn (n) : linearCombinationZModTheorem (e p n) = coordFn p n :=
  eq187 fun m => by rw [linearCombination_eq2, ← coordFn_eq, coordFn_eq_one_zero, coordFn_eq_one_zero, if_congr eq_comm rfl rfl]

private def eqLinearCombinationMap_add' : Vec p →ₗ[ZMod p] Covec p where
  toFun := linearCombinationZModTheorem
  map_add' := linearCombination_add_eq_linearCombination
  map_smul' := linearCombination_smul_eq_smul

theorem linearCombination_eq_linearCombination (u v : Vec p) : linearCombinationZModTheorem u v = linearCombinationZModTheorem v u := by
  have h : eqLinearCombinationMap_add'.flip v = linearCombinationZModTheorem v := eq187 fun n => by
    change linearCombinationZModTheorem (e p n) v = _
    rw [linearCombination_eq_coordFn, linearCombination_eq2, coordFn_eq]
  exact LinearMap.congr_fun h u
@[simp] theorem theoremCovec_coordFn_eq (n) : theoremCovecIsFinCovec (coordFn p n) = e p n := by
  rw [← linearCombination_eq_coordFn, theoremCovec_linearCombination_eq (ne_zero12 n)]
theorem linearCombination_lmapDomain_eq (ι : ℕ ↪ ℕ) (u : Vec p) : linearCombinationZModTheorem (lmapDomainDefCovec ι u) = fn174 ι (linearCombinationZModTheorem u) := by
  refine eq187 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [linearCombination_eq2, ← lcomapDomain_eq, lcomapDomain_lmapDomain_eq, ← lmapDomain_eq, lmapDomain_eq2, linearCombination_eq2]
  · rw [linearCombination_eq2, eq_zero88 ι _ h, ← coordFn_eq, coordFn_lmapDomain_eq_zero ι h]

private theorem zMod_vec_linearCombination_eq (g : GLfin p) :
    ∃ T : Vec p →ₗ[ZMod p] Vec p, ∀ v, linearCombinationZModTheorem (T v) = aux49 g (linearCombinationZModTheorem v) := by
  choose t ht using fun n => linearCombination_eq ((isFinCovec_coordFn (p := p) n).aux49 g).2
  have h : eqLinearCombinationMap_add' ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ eqLinearCombinationMap_add' :=
    eq187 fun n => by
      change linearCombinationZModTheorem (Finsupp.linearCombination (ZMod p) t (e p n)) = aux49 g (linearCombinationZModTheorem (e p n))
      rw [linearCombination_eq_coordFn, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem of_exists6 : ∃ τ : GLfin p →* GLfin p, ∀ g u, aux49 (τ g) (linearCombinationZModTheorem u) = linearCombinationZModTheorem (g.1 u) := by
  choose T hT using zMod_vec_linearCombination_eq (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    injective_linearCombination_eq (by rw [hT, hT, hT, aux_mul_eq_aux])
  have h8 : ∀ v, T 1 v = v := fun v => injective_linearCombination_eq (hT 1 v)
  let E : GLfin p → (Vec p ≃ₗ[ZMod p] Vec p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact h8 v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact h8 v))
  have hmem : ∀ g, E g ∈ GLfin p := fun g => by
    filter_upwards [GLfin.aux_coordFn_eq_coordFn g] with n hn
    exact injective_linearCombination_eq ((hT g _).trans (by rw [linearCombination_eq_coordFn, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => aux_eq_iff_one.2 fun v => ?_⟩
  change linearCombinationZModTheorem (g.1 u) (T g v) = linearCombinationZModTheorem u v
  rw [linearCombination_eq_linearCombination, hT, aux_eq_one_symm, LinearEquiv.symm_apply_apply, linearCombination_eq_linearCombination]
def fn119 (p : ℕ) [Fact p.Prime] : GLfin p →* GLfin p := of_exists6.choose
theorem aux_linearCombination_eq_linearCombination (g : GLfin p) (u) : aux49 (fn119 p g) (linearCombinationZModTheorem u) = linearCombinationZModTheorem (g.1 u) := of_exists6.choose_spec g u

private theorem linearCombination_one_eq_aux (g : GLfin p) (v : Vec p) : linearCombinationZModTheorem ((fn119 p g).1 v) = aux49 g (linearCombinationZModTheorem v) := by
  refine (aux_eq_iff_one.2 fun u => ?_).symm
  rw [linearCombination_eq_linearCombination, aux_eq_iff_one.1 (aux_linearCombination_eq_linearCombination g u), linearCombination_eq_linearCombination]

private theorem eq369 {g h : GLfin p} (H : ∀ n, aux49 g (coordFn p n) = linearCombinationZModTheorem (h.1 (e p n))) : fn119 p g = h :=
  GLfin.eq187 fun n => injective_linearCombination_eq (by rw [linearCombination_one_eq_aux, linearCombination_eq_coordFn, H])

theorem eq557 (g : GLfin p) : fn119 p (fn119 p g) = g := eq369 fun n => by rw [← linearCombination_eq_coordFn, aux_linearCombination_eq_linearCombination]
theorem one_theoremCovec_eq_theoremCovec (g : GLfin p) {φ} (h : IsFinCovec p φ) : (fn119 p g).1 (theoremCovecIsFinCovec φ) = theoremCovecIsFinCovec (aux49 g φ) :=
  injective_linearCombination_eq (by rw [linearCombination_one_eq_aux, linearCombination_theoremCovec_eq h, linearCombination_theoremCovec_eq (h.aux49 g)])
theorem theoremG_eq_theoremG (ι : ℕ ↪ ℕ) (g : GLfin p) : fn119 p (theoremGLfinOne p ι g) = theoremGLfinOne p ι (fn119 p g) := by
  refine eq369 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← lmapDomain_eq, theoremG_one_lmapDomain_eq, linearCombination_lmapDomain_eq, linearCombination_one_eq_aux, linearCombination_eq_coordFn, ← aux_theoremG_eq_aux, coordFn_eq_coordFn]
  · rw [aux_theoremG_coordFn_eq ι g h, theoremG_one_eq ι _ h, linearCombination_eq_coordFn]

end CoreLib.ModP
