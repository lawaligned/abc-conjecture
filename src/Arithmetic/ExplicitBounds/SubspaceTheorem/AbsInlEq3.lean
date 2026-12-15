import Arithmetic.ExplicitBounds.SubspaceTheorem.AddKappa10Add
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open _root_.NumberField MvPolynomial NSSumMemAdd

section Field
variable {F : Type} [Field F] [NumberField F]

def invFunDefInfinitePlaceImpFin {d q : ℕ} (num : InfinitePlace F → Fin d) (f3 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  f3 (Function.invFun num ρ)

open Classical in
def memRangeInvFun {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem invFun_eq2 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (f3 : InfinitePlace F → Fin q) (w : InfinitePlace F) : invFunDefInfinitePlaceImpFin num f3 (num w) = f3 w := by
  unfold invFunDefInfinitePlaceImpFin
  rw [Function.leftInverse_invFun hnum w]

theorem memRange_eq {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : memRangeInvFun num c (num
        w) i = c w i := by
  unfold memRangeInvFun
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem memRange_eq_zero {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : memRangeInvFun num c ρ i = 0 := by
  unfold memRangeInvFun
  rw [if_neg hρ]

theorem sub_mul_le_memRange_and_memRange_le {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (h6 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ memRangeInvFun num c ρ i ∧ memRangeInvFun num c ρ i ≤ 1 := by
  unfold memRangeInvFun
  split_ifs
  · exact ⟨h6 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def absInlEq5 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (arg47 : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eq62 : FinImpFinAddOne N q (kappa5 N t) → 𝓞 F)
    (y' : FinImpFinAddOne N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : FinImpFinAddOne N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : FinSubOne3 N q d (kappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (arg47 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => eq62 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_subOne_eq_gt2 {N q d r₁ : ℕ} (z : FinSubOne3 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (subOnePow4 (𝓞 F) j) = fn28 (fun b i => z (FinSubOne3.y b i)) j := by
  unfold subOnePow4 fn28
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end ExplicitBounds2.SubspaceTheorem2
