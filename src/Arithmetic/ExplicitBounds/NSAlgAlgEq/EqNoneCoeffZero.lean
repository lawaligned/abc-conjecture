import Arithmetic.ExplicitBounds.NSAlgAlgEq.IsUnitFieldAnd

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

private theorem eq_none_coeff_zero {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : NSEq.AlgEqGt K n ζ} {R' : NSEq.AlgEqGt K n (Option ζ)}
    (h6 : ∀ (S : Type) [Field S] [Algebra K S] (x : WittPt p (Option ζ) S) (y : WittPt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : WittPt p (Option ζ) A) (y : WittPt p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((WittPt.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [eq_map_ringHom, h6, hc, map_mul, map_pow, map_pow, eq_map_ringHom]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [WittPt.map, hx, map_mul]

theorem fn121 (factPrime120 : NSEq.FactPrimeField) : FactPrimeField28 := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', x2, -, h6⟩ := (factPrime120 p K n).2.2.2.2 k R hn hR
  refine ⟨R', x2, fun S _ _ x y => ?_⟩
  let u : WittPt p (Option ζ) (NSEq.AlgEqGt K n (Option ζ)) := genPt p (fun _ => n) K
  let v : WittPt p ζ (NSEq.AlgEqGt K n (Option ζ)) := fun w => u (some w)
  let u' : WittPt p (Option ζ) (NSEq.AlgEqGt K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : VarT fun _ : Option ζ => n) := by
    simp [u, genPt, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    eq_none_coeff_zero h6 u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : WittPt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    truncate_dep_map_dep (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [eq_map_ringHom]
    refine congrArg
        (fun f : NSEq.AlgEqGt K n (Option ζ) →ₐ[K] S => f R') (eq152 fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (WittPt.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : NSEq.AlgEqGt K n ζ →ₐ[K] S => f R) (eq152 fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact eq_one_coeff_one z _
  rw [hx, key, map_mul, map_pow, map_pow, eq_map_ringHom, hy, hψ]

end ExplicitBounds2.NSAlgAlgEq
