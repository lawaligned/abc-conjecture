module

public import Arithmetic.CoreLib.JetTheory.EqvOneOne

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory.NSAux3
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem dependsOnRV_eqGt2 {Z : Omega → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, DependsOnRV Z (y v)) (s) : DependsOnRV Z (eqGtEq5 p C y s) := fun g hg => by
  rw [smul_eqGt_eq_eqGt_eq_gt_smul]
  exact NSEq16.eqGt_eq_eqGt8 C (fun v fn94 => hy v fn94 g hg) s

def aux38 (x y : OmegaImpZMod W n) (s : OnePoint (ZMod p)) (E : Omega → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  fn225 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem eq80 (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : OmegaImpZMod W n, aux38 x y s = fun E => one_one2 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : OmegaImpZMod W n}
theorem eqv_aux (hx : Eqv x) (hy : Eqv y) (s) : Eqv (aux38 x y s) := by
  obtain ⟨e, he⟩ := eq80 (W := W) n s
  rw [he]
  exact (eqv_oneOne hx hy).comp (cardDiv e.toEquiv)

variable [W.IsDense]
theorem inPolar_aux (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (s) {E} (hE : IsUniform E) : InPolar (aux38 x y s E) := by
  obtain ⟨e, he⟩ := eq80 (W := W) n s
  rw [he]
  exact (eqvIs_oneOne hx hy).inPolar _ (hE.comp (cardDiv e.toEquiv))
theorem aux428 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (aux38 x y s) (aux38 x' y' s) := by
  obtain ⟨e, he⟩ := eq80 (W := W) n s
  rw [he, he]
  exact eq_gt_comp_eq e (oneOne3 hx hy hx' hy' h₁ h₂)
theorem aux222 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hx' : Eqv x') (hy' : EqvIsUniformImp y') {s}
    (h : Le (aux38 x y s) (aux38 x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := eq80 (W := W) n s
  rw [he, he] at h
  exact aux370 hx hy hx' hy' (aux305 e h)

theorem le_zero12 [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (Omega → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsUniform (paired E E') →
      eqGtEq5 p C (fun v => X v E ⊞₂ Y v E') s = eqGtEq5 p C (fun v => X v E) s ⊞₂ eqGtEq5 p C (fun v => Y v E') s)
    {Φ Ψ : (Omega → Γ) → W.M.F} (h6 : ∀ E, IsUniform E → InPolar (Φ E)) (h8 : ∀ E, IsUniform E → InPolar (Ψ E))
    (h9 : ∀ E, IsUniform E → InPolar (eqGtEq5 p C (fun v => X v E) s) ∧ zero3 W θ (eqGtEq5 p C (fun v => X v E) s) = Φ E)
    (h10 : ∀ E, IsUniform E → zero3 W θ (eqGtEq5 p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', IsUniform (paired E E') →
      zero3 W θ (eqGtEq5 p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨inPolar, h11⟩ := h9 E hE.aux165
    have imp2 := dist_zero_powMul_zero hE.aux165 hE.aux451 (dependsOnRV_eqGt2 (fun v _ => (hX v).dependsOnRV hE.aux165) s)
      (dependsOnRV_eqGt2 (C := C) (fun v _ => (hY v).dependsOnRV hE.snd) s) θ inPolar (h11 ▸ h6 E hE.aux165)
    rw [h11, h10 E' hE.snd, (inPolar_iff_projAbs_eq _).1 (h8 E' hE.snd), nrm_zero_eq_zero, mul_zero, ← add E E' hE] at imp2
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm imp2 (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.isUniform_paired_eq_gt2 fun c => c)]
  exact congrArg (fun z => zero3 W θ (eqGtEq5 p C z s)) (funext fun v => le v E E' hE)

end CoreLib.JetTheory.NSAux3
