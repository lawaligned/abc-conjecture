module

public import Arithmetic.CoreLib.NSEq.CauchySeqIffGtZero
public import Arithmetic.CoreLib.LatticeSystem.FintypeSurjectiveAppAndFintypeSubApp

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.NSEq23
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : LatticeSystemRelFintypeSubImp.{u} R) : M.toLatticeSystem.Struct where
  le A B := M.rel A B = 0
  of_le := M.rel2
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_le_rel_add_rel M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_le_rel2 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_le_rel4 M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_le_rel6 M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_pullback_le_rel M t _ _).trans h.le)

theorem rel_le_rel8 {M : LatticeSystemRelFintypeSubImp.{u} R} {A A' B B' : M.toLatticeSystem.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_le_rel_add_rel M A A' B).trans (add_le_add le_rfl (rel_le_rel_add_rel M A' B' B))

theorem fintypeSub3 {M : LatticeSystemRelFintypeSubImp.{u} R} {N : LatticeSystem.{u} R} (φ : M.toLatticeSystem.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : FintypeSubLe N r where
  rel2 {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.app_eq_app, hr, M.rel2 inf_le_right]
  fintypeSubRelEqRel {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.app_eq_app, hr, hr, M.fintypeSubRelEqRel]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.app_eq_app, ← φ.app_eq_app, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.fintypeMatrix2, ← φ.appEqApp2, ← φ.fintypeMatrix3, hr, hr, M.rel_map]

theorem completeVarieties {M N : LatticeSystemRelFintypeSubImp.{u} R} (hM : M.CompleteVarieties) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.CompleteVarieties :=
  completeVarieties2 fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := aux363 hM (A := A) (by simpa only [cauchySeq_iff_gt_zero, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff_tendsto_eq_gt_rel_add, ← hA, hr] using hB⟩

theorem fintype_and_fintype (M : LatticeSystemRelFintypeSubImp.{u} R) (h : M.CompleteVarieties) : ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : M.toLatticeSystem.Hom N.toLatticeSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toLatticeSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toLatticeSystem.fintype_surjective_app_and_fintype_sub_app (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toLatticeSystem.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_le_rel8 ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_le_rel8 ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : LatticeSystemRelFintypeSubImp.{u} R := .ofData N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (fintypeSub3 φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, completeVarieties (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : LatticeSystem.{u} R} {N : LatticeSystemRelFintypeSubImp.{u} R} {P : LatticeSystemStrictFintypeSubRel.{u} R} {φ : M.Hom N.toLatticeSystem} {ψ : M.Hom P.toLatticeSystem} {c : ℝ≥0}

theorem sub_tendsto_eq_gt (hφ : ∀ B : N.toLatticeSystem.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toLatticeSystem.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_eq_gt_mul2 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem tendsto_eq_gt_app (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toLatticeSystem.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toLatticeSystem.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have h6 : CauchySeq fun n => ψ.app ι (A₀ n) := cauchySeq_iff_gt_zero.2 fun ε hε => by
    have lim := tendsto_eq_gt_mul2 c (tendsto_eq_gt_rel_rel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_eq_zero2, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := aux363 P.complete h6
  refine ⟨C, fun A hA => tendsto_iff_tendsto_eq_gt_rel_add.2 ?_⟩
  have imp2 : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_eq_rel_add_rel, h, ← mul_add, rel_eq_zero2, add_zero, mul_zero] using tendsto_eq_gt_mul2 c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_eq_rel_add_rel] using imp2.add (tendsto_iff_tendsto_eq_gt_rel_add.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem aux290 (hφ : ∀ ι [Fintype ι] (B : N.toLatticeSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toLatticeSystem.Hom P.toLatticeSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => sub_tendsto_eq_gt (hφ ι)
  choose f hf using fun ι [Fintype ι] B => tendsto_eq_gt_app (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    eq107 (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toLatticeSystem.Hom P.toLatticeSystem :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine eq107 (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_eq_gt9 hA hB)) ?_
            simpa using tendsto_eq_gt9 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine eq107 (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_eq_gt5 hA hB)) ?_
            simpa using tendsto_eq_gt5 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      fintypeMatrix2 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine eq107 (hf κ _ (fun n => (A n).map t) (by simpa only [φ.fintypeMatrix2] using tendsto_eq_gt_map t hA)) ?_
        simp only [ψ.fintypeMatrix2]
        exact tendsto_eq_gt_map t (hf ι X A hA)
      fintypeMatrix3 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine eq107 (hf ι _ (fun n => (A n).pullback t)
          (by simpa only [φ.fintypeMatrix3] using tendsto_eq_gt_pullback t hA)) ?_
        simp only [ψ.fintypeMatrix3]
        exact tendsto_eq_gt_pullback t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => LatticeSystem.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_eq_gt_rel_rel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_eq_gt_mul2 c (tendsto_eq_gt_rel_rel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine eq107 ?_ (hf ι X A hA)
    simpa only [tendsto_iff_tendsto_eq_gt_rel_add, ← ext', scale, ← mul_add, mul_zero] using tendsto_eq_gt_mul2 c (tendsto_iff_tendsto_eq_gt_rel_add.1 hA)
end Extend

end CoreLib.NSEq23
