module

public import Arithmetic.CoreLib.Counting.StructureLamC
public import Arithmetic.CoreLib.Counting.EqPowVariable

@[expose] public section

namespace CoreLib.Counting
open Log2

structure StructureMulEqZero where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ field100 w₃ s₁ s₂ : ℕ)

structure MulEqMul (k : Zero5) (field103 : StructureLamC₀') (P : Lam) (g : StructureMulEqZero) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + field103.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.field100 + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.field100 + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  field145 : P.field145 = g.ζ
  field95 : P.field95 = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  field171 : P.field171 = P.kt

structure OrderLeAnd (k : Zero5) (field103 : StructureLamC₀') (P : Lam) (g : StructureMulEqZero) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.field13
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.field13
  add4 : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + field103.x + field103.C + field103.C₂ + field103.C₃ + field103.n₀ + field103.β + field103.K +
    field103.C₃ * (2 * g.τ) ≤ g.μ
  ζ : field103.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ field103.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.field13 = g.Ω + 4 * g.ζ

structure PrimeWindow (P : Lam) (g : StructureMulEqZero) : Prop where
  μ : LePowDef g.μ g.ν
  z : EqPowVariable P.z g.ζ
  lam : EqPowVariable P.lam g.ζ
  field13 : EqPowVariable P.field13 g.τ
  H : EqPowVariable (P.H + 1) P.b
  π : EqPowVariable P.π g.p
  q : EqPowVariable P.q (22 * g.ζ)
  field70 : EqPowVariable P.field70 g.R
  field99 : EqPowVariable P.field99 g.R
  field65 : EqPowVariable P.field65 g.R
  field112 : EqPowVariable P.field112 (g.p + 1032 * g.τ)
  y : EqPowVariable P.y (g.Γ + g.Ω)
  γ₁ : EqPowVariable P.γ₁ g.Γ
  k₀ : EqPowVariable P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : EqPowVariable P.σ₁ g.s₁
  Co : EqPowVariable P.Co (2 * g.A₁ + 2 * g.ζ)
  field92 : EqPowVariable P.field92 (4 * g.A₁ + 3 * g.ζ)
  no : EqPowVariable P.no (12 * g.A₁ + 10 * g.ζ)
  field88 : EqPowVariable P.field88 (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : EqPowVariable P.γ₂ P.I₂
  W₀ : EqPowVariable P.W₀ g.w₀
  field54 : EqPowVariable P.field54 g.field100
  W₃ : EqPowVariable P.W₃ g.w₃
  σ₂ : EqPowVariable P.σ₂ g.s₂
  σ₃ : EqPowVariable P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  field46 : EqPowVariable P.field46 (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  field83 : EqPowVariable P.field83 (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  field85 : EqPowVariable P.field85 (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  field81 : EqPowVariable P.field81 (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  field110 : EqPowVariable P.field110 (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  field89 : EqPowVariable P.field89 (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : EqPowVariable P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : EqPowVariable P.D₁ (25 * (g.A₂ + P.I₂))
  D : EqPowVariable P.D P.d
  v₀ : EqPowVariable P.v₀ g.Ω
  v : EqPowVariable P.v (g.Ω + 5 * g.ζ)
  C₀ : EqPowVariable P.C₀ (23 * g.ζ)
  C₀' : EqPowVariable P.C₀' (24 * g.ζ)
  n : EqPowVariable P.n (73 * g.ζ)
  kt : EqPowVariable P.kt (74 * g.ζ)
  Δ : EqPowVariable P.Δ (g.Ω + P.T)
  m₃ : EqPowVariable P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : EqPowVariable P.g (g.Ω + P.T + 11 * g.ζ)
  s : EqPowVariable P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : EqPowVariable P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : EqPowVariable P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : EqPowVariable P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : EqPowVariable P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : EqPowVariable P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  field90 : EqPowVariable P.field90 (g.Ω + 167 * g.ζ)

structure Choice (k : Zero5) (field103 : StructureLamC₀') (P : Lam) (g : StructureMulEqZero) : Prop where
  lin : MulEqMul k field103 P g
  sc : OrderLeAnd k field103 P g
  powerOf : PrimeWindow P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : Lam) (g : StructureMulEqZero) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.field100 + g.A₂ + P.I₂
  p : g.p = g.field100 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.field100 + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.field100 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.field100 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.field100 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.field100 + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.field100 + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  field145 : P.field145 = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  field171 : P.field171 = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.field13 ∧
    g.field100 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.field13

theorem Choice.flat {k : Zero5} {field103 : StructureLamC₀'} {P : Lam} {g : StructureMulEqZero} (h : Choice k field103 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.field100 + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.field100 + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨oneLe10, zeroAddLePow, oneLe, mulLeField, mulAddFieldPowLe, dvdPowAddOne⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.field145, l.q₁, ?_, l.field171, oneLe10, zeroAddLePow, I₁ ▸ oneLe, I₂, mulLeField,
    ?_, l.l ▸ Nat.le_add_right .., mulAddFieldPowLe, by omega, Ω ▸ dvdPowAddOne⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [Lam.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, Lam.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "aux476 " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.field145, fl.q₁, fl.d, fl.field171] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "tac3 " h:ident : tactic => `(tactic|
  ((with_reducible first | apply le110 | apply lt7); (· tac_with_reducible); (· tac_with_reducible2); (· clear * - $h; aux476 $h)))
macro "tac_apply_w " h:ident : tactic => `(tactic| (apply LePowDef.mono; (· tac_with_reducible); (· clear * - $h; aux476 $h)))
macro "tac_apply_w2 " h:ident : tactic => `(tactic| (apply Pred53.mono; (· tac_with_reducible2); (· clear * - $h; aux476 $h)))

end CoreLib.Counting
