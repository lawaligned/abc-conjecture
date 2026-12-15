module

public import Arithmetic.CoreLib.ModP.GenPtNeZero

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace CoreLib.ModP.NSAlg
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tensor_mem_spanAbs {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ Alg s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ spanAbsExists s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem mem23 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ Alg s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ spanAbsExists s S) : f w ∈ N := by
  have : spanAbsExists s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem smul_mem_spanAbs {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ Alg s) {w}
    (hw : w ∈ spanAbsExists s S) : r • w ∈ spanAbsExists s S :=
  mem23 (r • LinearMap.id) _ (fun _ hr' _ hx => tensor_mem_spanAbs (mul_mem hr hr') hx) hw

theorem baseChange_ratFunc_mem_spanAbs {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ spanAbsExists s S) : f.baseChange (RatFunc K) w ∈ spanAbsExists s S' :=
  mem23 _ _ (fun _ hr x hx => tensor_mem_spanAbs hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem tensor_eq_smul2 (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem aux261 {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ spanAbsExists s S) :
    co φ w ∈ Alg s :=
  mem23 (co φ) (Subalgebra.toSubmodule (Alg s))
    (fun r hr x _ => tensor_eq_smul2 φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem sum_tensor_eq_sum {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, fn30 (f j) ⊗ₜ x j) = fn30 (∑ j, φ (x j) • f j) := by
  simp only [map_sum, tensor_eq_smul2, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem existsMem_zero_ratFunc_tensor (c : K) : ExistsMemSpanAbs c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem existsMem_add (h : ExistsMemSpanAbs c w x) (h' : ExistsMemSpanAbs c w' x') : ExistsMemSpanAbs c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem existsMem_sum_mem_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, ExistsMemSpanAbs c (w j) (x j)) : ExistsMemSpanAbs c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using existsMem_zero_ratFunc_tensor c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact existsMem_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem mem_spanAbs_onePoint_top (h : ExistsMemSpanAbs c w x) : w ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tensor_mem_spanAbs (one_mem _) trivial) (smul_mem_spanAbs (genPt_mem_alg_onePoint c c) hu)
theorem existsMem_smul_eval_smul (p : K[X]) (h : ExistsMemSpanAbs c w x) : ExistsMemSpanAbs c (fn30 p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : fn30 p = RatFunc.C (p.eval c) + genPt c * fn30 q := by
    rw [← sub_eq_genPt, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := mem_spanAbs_onePoint_top h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + fn30 q • w, add_mem (Submodule.smul_mem _ _ hu) (smul_mem_spanAbs (mem_alg_onePoint c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (genPt c) (p.eval c), ← smul_add, ← e]
theorem existsMem_tensor_eval_smul (c : K) (p : K[X]) (x : W) : ExistsMemSpanAbs c (fn30 p ⊗ₜ[K] x) (p.eval c • x) := by
  have := existsMem_smul_eval_smul p (⟨0, zero_mem _, by simp⟩ : ExistsMemSpanAbs c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem existsMem_genPt_smul_zero (hw : w ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K W)) : ExistsMemSpanAbs c (genPt c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem existsMem_baseChange_ratFunc (f : Module.End K W) (h : ExistsMemSpanAbs c w x) : ExistsMemSpanAbs c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, baseChange_ratFunc_mem_spanAbs (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def fn83 (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ Alg (c : OnePoint K), ∃ x ∈ z a, w = genPt c ^ (-a) • r ⊗ₜ x}

section fn83
variable {c : K} {z z' : ℤ → Submodule K W}
theorem genPt_pow_sub_smul_tensor_mem (a : ℤ) {r : RatFunc K} (hr : r ∈ Alg (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    genPt c ^ (-a) • r ⊗ₜ x ∈ fn83 c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem genPt_pow_sub_smul (a : ℤ) {u} (hu : u ∈ spanAbsExists (c : OnePoint K) (z a)) : genPt c ^ (-a) • u ∈ fn83 c z :=
  mem23 (genPt c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => genPt_pow_sub_smul_tensor_mem a hr hx) hu
theorem mem25 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ Alg (c : OnePoint K), ∀ x ∈ z a, genPt c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ fn83 c z) :
    f w ∈ N := by
  have : fn83 c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem baseChange_ratFunc_mem (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ fn83 c z) :
    f.baseChange (RatFunc K) w ∈ fn83 c z' :=
  mem25 _ _ (fun a _ hr x hx => genPt_pow_sub_smul_tensor_mem a hr (hf a x hx)) hw
theorem genPt_pow_smul_mem {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ fn83 c z) :
    genPt c ^ R • w ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K W) := by
  refine mem25 (genPt c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (genPt_ne_zero c)]
    exact smul_mem_spanAbs (genPt_pow_mem_alg c (by omega)) (tensor_mem_spanAbs hr trivial)
theorem genPt_pow_sub_one (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ fn83 c z) : genPt c ^ (a - 1) * co φ w ∈ Alg (c : OnePoint K) := by
  refine mem25 (genPt c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (Alg c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (genPt_ne_zero c), tensor_eq_smul2]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (Alg _).mul_mem (genPt_pow_mem_alg c (by omega)) ((Alg _).smul_mem hr _)
end fn83

structure Struct38 {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ fn83 (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ spanAbsExists (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ spanAbsExists OnePoint.infty (⊤ : Submodule K W)

namespace Struct38
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem aux139 (h : Struct38 b z c w) (hc : c' ≤ c) : Struct38 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := smul_mem_spanAbs (pow_mem_alg_infty (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem struct_baseChange_ratFunc (h : Struct38 b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    Struct38 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => baseChange_ratFunc_mem f (hf v) (h.node v),
    fun s hs => baseChange_ratFunc_mem_spanAbs (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact baseChange_ratFunc_mem_spanAbs (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end Struct38
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | Struct38 b z c w}

end CoreLib.ModP.NSAlg
