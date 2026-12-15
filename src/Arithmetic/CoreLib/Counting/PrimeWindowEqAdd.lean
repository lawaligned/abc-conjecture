module

public import Arithmetic.CoreLib.Counting.StructureMulEqZero

@[expose] public section

namespace CoreLib.Counting
open Log2

private theorem aux112 (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @mul_add_pow_le_pow Val.fn283 c 1
  have := hb (b₀ + 10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀ + 10000, Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩

private def addMulAddDefMulAdd (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def mulAddMul7 (a : ℕ) : ℕ := a * addMulAddDefMulAdd a + 1021 * (a * addMulAddDefMulAdd a + addMulAddDefMulAdd a) + 1

private def eqAddOneEqPow (k : Zero5) (g : StructureMulEqZero) (I₁ I₂ l l₂ T₂ T' : ℕ) : Lam :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    field70 := 2 ^ g.R, field99 := 2 ^ g.R, field65 := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), field92 := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, field145 := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    field46 := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), field83 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    field85 := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    field95 := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, zeroLt10 := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    field88 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), field81 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    field110 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), field89 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    field54 := 2 ^ g.field100, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), field13 := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), field112 := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    field171 := 2 ^ (74 * g.ζ), w := 3 * T, field90 := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem primeWindow_eqAdd (k : Zero5) {g : StructureMulEqZero} (hμ : LePowDef g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    PrimeWindow (eqAddOneEqPow k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl

theorem of_exists5 (k : Zero5) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ field103 : StructureLamC₀', field103.e' = e' →
    ∃ P g, Choice k field103 P g := by
  refine ⟨2 * mulAddMul7 k.a + 8, Nat.le_add_left .., fun field103 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + field103.x + field103.C + field103.C₂ + field103.C₃ + field103.n₀ + field103.β + field103.K :=
    ⟨_, rfl⟩
  obtain ⟨ν, x2, hν⟩ := aux112 ((10400 + 20 * field103.C₂ + 2 * field103.C₃) * mulAddMul7 k.a * (10000 + field103.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + field103.C₃) * ν := ⟨_, rfl⟩
  have h6 : 10000 * ν + field103.C₃ * ν = ζ := by rw [hζ, add_mul]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (464 * ζ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = 464 * ζ + 2 * (12 * A₁ + 11 * ζ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + field103.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 * l + (S + field103.C₃ * (2 * τ)) := ⟨_, rfl⟩
  have a1 : 464 * ζ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have h8 : τ = mulAddMul7 k.a * ζ := by rw [hτ, hl₂, ← hA₂, hI₂, ← hA₁, mulAddMul7, addMulAddDefMulAdd]; ring
  have μν : LePowDef μ ν := by
    refine le_trans ?_ hν
    calc μ = (10400 + 20 * field103.C₂ + 2 * field103.C₃) * mulAddMul7 k.a * (10000 + field103.C₃) * ν + S := by rw [hμ, hl, h8, hζ]; ring
      _ ≤ _ := by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by                omega)) _
  have kt : 100 * μ ≤ 2 ^ (74 * ζ) := le110 ((LePowDef.lePow_ofNat _ : LePowDef 100 100).mul μν) (.pow7 _) (by omega)
  have field13 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ := le110 ((LePowDef.lePow_ofNat _ : LePowDef 100 100).mul (.pow7 _)) (.pow7 _) (by omega)
  obtain ⟨field100, hwb⟩ : ∃ field100, field100 + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1) = 10 * 2 ^ τ :=
    ⟨10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)), by omega⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ + τ + 2 * 2 ^ τ = 10 * 2 ^ τ + 4 * ζ := ⟨8 * 2 ^ τ + 4 * ζ - τ, by omega⟩
  let p := field100 + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁
  let T' := p + (l + 1) + 464 * ζ + A₁ + ζ
  let g : StructureMulEqZero :=
    { ν, ζ, μ, τ, A₁, A₂, p, field100, w₃, Γ := 464 * ζ, Ω := p + (l + 1), α₀ := 12 * A₁ + 11 * ζ, w₀ := field100 + A₂ + I₂
      R := field100 + A₂ + I₂ + (A₁ + (463 * ζ + 2 * (12 * A₁ + 11 * ζ)) + A₂ + (l + 1)) + l₂ + A₁
      s₁ := 464 * ζ + p + (p + (l + 1) + 464 * ζ + ζ + (l + 1))
      s₂ := field100 + 2 * A₁ + I₂ + 2 * (l + 1) + (T' + (l + 1)) + 464 * ζ }
  refine ⟨eqAddOneEqPow k g (464 * ζ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) T', g, ?_, ?_, primeWindow_eqAdd k μν .., rfl, h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨x2, (Nat.le_add_right ..).trans h6.le, a1, a2, (Nat.le_add_right ..).trans hμ.ge, hwb⟩, ⟨kt, field13⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge, (Nat.le_add_left ..).trans h6.le, ?_,
      hw₃.trans (congrArg (· + 4 * ζ) hwb.symm)⟩
    change 2 * τ ≤ field103.e' * ζ
    rw [he, h8, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end CoreLib.Counting
