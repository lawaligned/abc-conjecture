module

public import Arithmetic.CoreLib.MetricCone.Lemmas
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {n n' x y z : X} {𝒦 : Set X}

theorem Struct39.smul_eq_add_smul8 (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hy : Struct39 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [Struct39.eq368 (smul_zero2 h a) (smul_zero2 h b) (hx.smul8 a) (hy.smul8 a) (hx.smul8 b)
    (hy.smul8 b) (((struct50 h).smul a).smul8 b), smul_eq_add_smul5]

theorem Struct39.inner__smul_eq_inner_2 (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hz : Struct39 n n' z) (a : ℝ≥0) :
    inner_ z (x ⊞₂ a • n) = inner_ z x + a * inner_ z n := by
  rw [Struct39.inner__add_inner__inner_ (smul_zero2 h a) (hx.smul8 a) (hz.smul8 a), inner__smul_eq_mul_inner_2]

theorem ZeroMemSmulGeZero.shift (flat : ZeroMemSmulGeZero 𝒦) (h : n ⊞₂ n' = 0) (aux25 : ∀ x ∈ 𝒦, Struct39 n n' x) :
    ZeroMemSmulGeZero {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_eq_smul, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, Struct39.smul_eq_add_smul8 h (aux25 x hx) (aux25 y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have s3 : Struct39 n n' (z ⊞₂ c • n) := Struct39.box h (aux25 z hz) ((struct50 h).smul c)
    have inner : ∀ u ∈ 𝒦, inner_ (z ⊞₂ c • n) u = inner_ z u + c * inner_ n u := fun u hu => by
      rw [inner__eq_inner_, Struct39.inner__smul_eq_inner_2 h (aux25 z hz) (aux25 u hu), inner__eq_inner_ u, inner__eq_inner_ u]
    rw [Struct39.smul_eq_add_smul8 h (aux25 x hx) (aux25 y hy), Struct39.inner__smul_eq_inner_2 h (aux25 _ hxy) s3, Struct39.inner__smul_eq_inner_2 h (aux25 x hx) s3,
      Struct39.inner__smul_eq_inner_2 h (aux25 y hy) s3, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      Struct39.inner__eq_inner__add_inner_2 h (aux25 x hx) (aux25 y hy), NNReal.coe_add]
    ring

end CoreLib.MetricCone
