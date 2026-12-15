module

public import Arithmetic.CoreLib.NSSmulMul.FinFintypeSub

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSSmulMul
open GlobalSystem

variable {A : GlobalSystem}

def ExistsFintypeImp4 (u : Eq2 A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.fn143),
    eqEq6 (ProjLine.boxProd U) (struct_boxProd2 fun j => struct56 (hU j)) = u ∧ ∑ j, Real.binEntropy (FinSystem.dimOf (U j)) = h

theorem ExistsFintypeImp4.trivObj : ExistsFintypeImp4 (0 : Eq2 A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, eqEq_eq_zero4 _, by simp⟩

theorem ExistsFintypeImp4.aux29 {U : A.M.Sub Unit} (hU : U ∈ A.fn143) :
    ExistsFintypeImp4 (eqEq6 U (struct56 hU)) (Real.binEntropy (FinSystem.dimOf U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, eq405 (boxProd_unit_eq_gt_eq U) _ _, by simp⟩

theorem ExistsFintypeImp4.add {u u' : Eq2 A} {h h' : ℝ} (hu : ExistsFintypeImp4 u h) (hu' : ExistsFintypeImp4 u' h') : ExistsFintypeImp4 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', eq405 (boxProd_elim_eq_aux_boxProd U U') _ _,
    Fintype.sum_sum_type _⟩

theorem ExistsFintypeImp4.smul_mul2 {u : Eq2 A} {h : ℝ} (hu : ExistsFintypeImp4 u h) (n : ℕ) : ExistsFintypeImp4 (n • u) (n * h) := by
  induction n with
  | zero => simpa using ExistsFintypeImp4.trivObj
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem ExistsFinFintypeEq.le154 {a b u t : Eq2 A} {v h : ℝ} (h6 : ExistsFinFintypeEq a b v) (hu : ExistsFintypeImp4 u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, fn94⟩ := h6
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using Eq2.indic with | _ θ T hT
  obtain ⟨f, hf⟩ := eqEq_eq_eqEq_iff.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := SubWordMatrix.mul_le_zero ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem smul_add_eq_smul {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem ExistsFinFintypeEq.le214 {a b u t c : Eq2 A} {v h : ℝ} (h6 : ExistsFinFintypeEq a b v) (hu : ExistsFintypeImp4 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := ExistsFinFintypeEq.aux37 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((h6.smul_mul2 n).add hw).le154 (t := n • t) (hu.smul_mul2 n) ?_
    have h₁ := smul_add_eq_smul e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev ImpEq (A : GlobalSystem) : Type 1 := Algebra.GrothendieckAddGroup (Eq2 A)
abbrev eq53 : Eq2 A →+ ImpEq A := Algebra.GrothendieckAddGroup.of

theorem eq_iff_exists_add_eq_add {a b : Eq2 A} : eq53 a = eq53 b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Eq2 A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def ExistsExistsFinAnd (x : ImpEq A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, ExistsFinFintypeEq a b v ∧ ExistsFintypeImp4 u h ∧ x = eq53 b + eq53 u - (eq53 a + eq53 t) ∧ γ ≤ v - h

theorem ExistsExistsFinAnd.trivObj : ExistsExistsFinAnd (0 : ImpEq A) 0 := ⟨0, 0, 0, 0, 0, 0, .trivObj, .trivObj, by simp, by simp⟩

theorem ExistsExistsFinAnd.add {x y : ImpEq A} {γ δ : ℝ} (hx : ExistsExistsFinAnd x γ) (hy : ExistsExistsFinAnd y δ) : ExistsExistsFinAnd (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem ExistsExistsFinAnd.smul_mul2 {x : ImpEq A} {γ : ℝ} (hx : ExistsExistsFinAnd x γ) (n : ℕ) : ExistsExistsFinAnd (n • x) (n * γ) := by
  induction n with
  | zero => simpa using ExistsExistsFinAnd.trivObj
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem ExistsExistsFinAnd.fn76 {a b : Eq2 A} {v : ℝ} (h : ExistsFinFintypeEq a b v) : ExistsExistsFinAnd (eq53 b - eq53 a) v :=
  ⟨a, b, 0, 0, v, 0, h, .trivObj, by simp, by simp⟩

theorem ExistsExistsFinAnd.aux55 {u : Eq2 A} {h : ℝ} (hu : ExistsFintypeImp4 u h) : ExistsExistsFinAnd (eq53 u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .trivObj, hu, by simp, by simp⟩

theorem ExistsExistsFinAnd.sub6 (t : Eq2 A) : ExistsExistsFinAnd (-eq53 t) 0 := ⟨0, 0, 0, t, 0, 0, .trivObj, .trivObj, by simp, by simp⟩

theorem ExistsExistsFinAnd.le_zero10 {γ : ℝ} (h : ExistsExistsFinAnd (0 : ImpEq A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, eq_iff_exists_add_eq_add] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.le214 h₂ e]

end CoreLib.NSSmulMul
