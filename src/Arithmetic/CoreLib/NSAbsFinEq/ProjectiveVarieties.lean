module

public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

export CoreLib.ModP (Omega eqGt12 Loc prOf IsUniform Indep permute)
abbrev RenamingGroup := CoreLib.RenamingGroup CoordIdx
noncomputable def iSupSetAbs {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def fn34 (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure UltrafilterFilterLeAtTopImp where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  tendstoAtTop : Tendsto J atTop atTop
  n : ℕ

noncomputable def UltrafilterFilterLeAtTopImp.P₀ (R : UltrafilterFilterLeAtTopImp) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def UltrafilterFilterLeAtTopImp.logPowAbbrev (R : UltrafilterFilterLeAtTopImp) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev impOmegaImp := ℕ → Omega → ℤ
abbrev ProjectiveVarieties := ℕ → RenamingGroup
abbrev impTheoremOmega := ℕ → ℤ

@[simp] theorem smul_eq_mul4 (u : impTheoremOmega) (Z : impOmegaImp) (i : ℕ) (ω : Omega) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction ProjectiveVarieties impOmegaImp where
  smul g Z i := permute (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev fn274 (u : ℕ → ℕ) : impTheoremOmega := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace UltrafilterFilterLeAtTopImp
variable (R : UltrafilterFilterLeAtTopImp)

noncomputable def eq25 (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def EqFilterEq (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def EqFilterEqGtRealAbs (Z Z' : impOmegaImp) : Prop := R.EqFilterEq fun i => eqGt12.real {ω | Z i ω ≠ Z' i ω}
def EqGt {σ : Type} [Fintype σ] (Z Z' : σ → impOmegaImp) : Prop :=
  R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω α => Z α i ω) (eqGt12.map fun ω α => Z' α i ω)
noncomputable def fn65 (z : ℕ → ℝ) : ℝ := R.eq25 fun i => z i / R.J i
def FilterLeAnd (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logPowAbbrev i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def LocAndFilterLe {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.FilterLeAnd (z α)) ∧
    R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω α => Z α i ω) (Measure.pi fun α => fn34 (z α i))
def Pred45 (Z : impOmegaImp) (z : ℕ → ℝ) : Prop := R.LocAndFilterLe (fun _ : Unit => Z) fun _ => z
def EqGtISupMapEq {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) (Q : σ → ℕ → ℕ) : Prop :=
  R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def Exists2 (u : impTheoremOmega) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def Pred2 (Y : impOmegaImp) (N : ℕ → ℝ) : Prop := R.EqFilterEq fun i => eqGt12.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def window (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def fn71 (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.window i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.window i).card
theorem tendsto_univ_filter_zero : Tendsto (R.fn71 Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [fn71]
theorem tendsto_filter_zero {A B : Set (ℕ × ℕ)} (h : Tendsto (R.fn71 A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.fn71 B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold fn71; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.window i).finite_toSet.subset fun P hP => hP.1)
theorem tendsto_inter_filter_zero {A B : Set (ℕ × ℕ)} (h : Tendsto (R.fn71 A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.fn71 B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.fn71 (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold fn71; positivity) (fun i => ?_) (by simpa using h.add h')
  have hsplit : ({P | P ∈ R.window i ∧ (i, P) ∉ A ∩ B} : Set ℕ) =
      {P | P ∈ R.window i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.window i ∧ (i, P) ∉ B} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    tauto
  unfold fn71
  rw [← add_div, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _
def setsEqAbs : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.fn71 A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendsto_univ_filter_zero
  sets_of_superset := R.tendsto_filter_zero
  inter_sets := R.tendsto_inter_filter_zero
def comapEqGtOneDef : Filter (ℕ × Nat.Primes) := R.setsEqAbs.comap fun p => (p.1, p.2.1)
def EqGtISup {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) : Prop :=
  (fun p : ℕ × ℕ => iSupSetAbs (eqGt12.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.setsEqAbs]
    fun p => 1 / R.J p.1

def EqFilterEqGt {τ : Type} [Fintype τ] (Z : impOmegaImp) (V : τ → impOmegaImp) : Prop :=
  R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, fun β => V β i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map fun ω β => V β i ω))
def Struct (Q : ℕ → ℕ) (Z Z' : impOmegaImp) : Prop := R.EqFilterEq fun i => eqGt12.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def ImpOneLe {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.Exists2 (fn274 (Q α))) →
    (∀ α, Q α = 1 ∨ R.fn65 (fun i => Real.log (Q α i)) < t α) → R.EqGtISupMapEq Z Q
def IsUniformEqGtAnd {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → impOmegaImp)
    (E : ∀ p : ℕ × Nat.Primes, σ → Omega → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.comapEqGtOneDef, IsUniform fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => prOf fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.comapEqGtOneDef]
      fun p => 1 / R.J p.1

def ExistsProjectiveVarietiesImp {ι : Type} (H : ι → Set ProjectiveVarieties) : Prop :=
  ∃ (g : ProjectiveVarieties) (I : ι → ℕ → Finset CoordIdx), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : RenamingGroup).1 ω m = ω m}
end UltrafilterFilterLeAtTopImp

end CoreLib.NSAbsFinEq
