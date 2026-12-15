import Arithmetic.ExplicitBounds.NSAux.AbsInrLe
import Arithmetic.ExplicitBounds.Lemmas
import Arithmetic.CoreLib.JetTheory.OneVariableImp

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open scoped NNReal BigOperators
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (Alg K dep)}
theorem aux401 (h : x ≤ y) : wtLE p dep K ω x ≤ wtLE p dep K ω y :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

theorem wtLE_dep_mul_wtLE : wtLE p dep K ω x * wtLE p dep K ω y ≤ wtLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_wtLE_dep_add h h'

theorem pow_le_wtLE_dep (h : S ≤ wtLE p dep K ω x) (b : ℕ) : S ^ b ≤ wtLE p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_wtLE_dep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans wtLE_dep_mul_wtLE

theorem pow_le_wtGE_dep (h : S ≤ wtGE p dep K ω x) (b : ℕ) : S ^ b ≤ wtGE p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_wtGE_dep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_wtGE_dep h h')

theorem mul_wtLE_dep_pow (e f : ℕ) : (S * wtLE p dep K ω x) ^ e * wtLE p dep K ω y ^ f ≤
    S ^ e * wtLE p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (pow_le_wtLE_dep le_rfl e) (pow_le_wtLE_dep le_rfl f)).trans wtLE_dep_mul_wtLE)

theorem s''_mul_wtLE_dep {E b c : ℕ} (h : S ≤ wtLE p dep K ω y) (h' : S' ≤ wtLE p dep K ω y)
    (h'' : S'' ≤ wtLE p dep K ω y)
    (z₁ : S ^ E * wtLE p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * wtLE p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * wtLE p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * wtLE p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (Alg K dep)}, T ≤ wtLE p dep K ω y →
      T * wtLE p dep K ω x ≤ wtLE p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans wtLE_dep_mul_wtLE
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (pow_add_le_pow (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((mul_wtLE_dep_pow _ _).trans z₃))
  refine (mul_le_mul' (pow_add_le_pow (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((mul_wtLE_dep_pow _ _).trans z₁) ((mul_wtLE_dep_pow _ _).trans z₂)

end Degree
section Sec19
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : WittPt p κ (Alg (ModP.Fbar p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → Alg (ModP.Fbar p) fun _ : ι => n}
theorem null_add_one_eq (j : ℕ) :
    Arithmetic2.null p _ n k r τ γ U (j + 1) = Arithmetic2.null p _ n k r τ γ U j ⊔
    wtLEOneWtLE p n k r τ γ U j :=
  rfl

theorem wtLE_le_wtLE_one (j : ℕ) : wtLEOneWtLE p n k r τ γ U j ≤ wtLE p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem null_le_wtLE_one (j : ℕ) : Arithmetic2.null p _ n k r τ γ U j ≤ wtLE p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (null_add_one_eq j).le.trans (sup_le ih (wtLE_le_wtLE_one j))

theorem null_pow_one_add (m : ℕ → ℕ)
    {Z : Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, wtLEOneWtLE p n k r τ γ U j ^ m j *
      wtLE p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    Arithmetic2.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * wtLE p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_add_one_eq]
    refine (mul_le_mul' (pow_add_le_pow (null_le_wtLE_one i) (wtLE_le_wtLE_one i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), wtLE p (fun _ : ι => n) (ModP.Fbar p) 1 k ^ e *
        wtLE p _ _ 1 z ≤ wtLE p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (pow_le_wtLE_dep le_rfl e) le_rfl).trans wtLE_dep_mul_wtLE
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (aux401 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (aux401 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end Sec19
section CMFieldProperties
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def absAtomDepMap (w : Term (Arithmetic2.Constraint L V)) : Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) dep) :=
  (Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y w).map (TruncJets p dep (ModP.Fbar p) N).subtype

variable {p dep N y}
theorem mem_absAtom_dep_iff {w : Term (Arithmetic2.Constraint L V)} {Q : Alg (ModP.Fbar p) dep} : Q ∈
    absAtomDepMap p dep N y w ↔
    ∃ h : Q ∈ TruncJets p dep (ModP.Fbar p) N, (⟨Q, h⟩ : TruncJets p dep (ModP.Fbar p) N) ∈
        Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem absAtom_dep_eq_absAtom (w w' : Term (Arithmetic2.Constraint L V)) : absAtomDepMap p dep N y (w ⊓ w') =
    absAtomDepMap p dep N y w ⊔ absAtomDepMap p dep N y w' :=
  Submodule.map_sup _ _ _

theorem mem_absAtom_dep_foldrSup {w : Term (Arithmetic2.Constraint L V)} {l : List (Term (Arithmetic2.Constraint L V))}
    {Q : Alg (ModP.Fbar p) dep}
    (h : Q ∈ absAtomDepMap p dep N y w) (hl : ∀ x ∈ l, Q ∈ absAtomDepMap p dep N y x) : Q ∈
        absAtomDepMap p dep N y (.foldrSupDef w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := mem_absAtom_dep_iff.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := mem_absAtom_dep_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_absAtom_dep_iff.2 ⟨h₁, h₂, h₃⟩

end CMFieldProperties
end ExplicitBounds2.NSAux11
